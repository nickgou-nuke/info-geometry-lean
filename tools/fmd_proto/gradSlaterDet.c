#include "gradSlaterDet.h"

#include <float.h>
#include <math.h>
#include <stdint.h>

#if defined(__AVX512F__)
#include <immintrin.h>
#define POLAR_SIMD_WIDTH 8
#elif defined(__AVX2__)
#include <immintrin.h>
#define POLAR_SIMD_WIDTH 4
#else
#define POLAR_SIMD_WIDTH 0
#endif

static double row_dot(const double *row, const double *v, size_t n) {
    size_t j = 0;
    double sum = 0.0;
#if defined(__AVX512F__)
    __m512d accum = _mm512_setzero_pd();
    for (; j + POLAR_SIMD_WIDTH <= n; j += POLAR_SIMD_WIDTH) {
        const __m512d a = _mm512_loadu_pd(row + j);
        const __m512d b = _mm512_loadu_pd(v + j);
        accum = _mm512_add_pd(accum, _mm512_mul_pd(a, b));
    }
    double lanes[POLAR_SIMD_WIDTH];
    _mm512_storeu_pd(lanes, accum);
    for (size_t lane = 0; lane < POLAR_SIMD_WIDTH; ++lane) sum += lanes[lane];
#elif defined(__AVX2__)
    __m256d accum = _mm256_setzero_pd();
    for (; j + POLAR_SIMD_WIDTH <= n; j += POLAR_SIMD_WIDTH) {
        const __m256d a = _mm256_loadu_pd(row + j);
        const __m256d b = _mm256_loadu_pd(v + j);
        accum = _mm256_add_pd(accum, _mm256_mul_pd(a, b));
    }
    double lanes[POLAR_SIMD_WIDTH];
    _mm256_storeu_pd(lanes, accum);
    for (size_t lane = 0; lane < POLAR_SIMD_WIDTH; ++lane) sum += lanes[lane];
#endif
    for (; j < n; ++j) sum += row[j] * v[j];
    return sum;
}

static void column_sums(const double *weight, const double *row_scale,
                        size_t n, double *out) {
    size_t j = 0;
#if defined(__AVX512F__)
    for (; j + POLAR_SIMD_WIDTH <= n; j += POLAR_SIMD_WIDTH) {
        __m512d accum = _mm512_setzero_pd();
        for (size_t i = 0; i < n; ++i) {
            const __m512d values = _mm512_loadu_pd(weight + i * n + j);
            const __m512d scale = _mm512_set1_pd(row_scale[i]);
            accum = _mm512_add_pd(accum, _mm512_mul_pd(values, scale));
        }
        _mm512_storeu_pd(out + j, accum);
    }
#elif defined(__AVX2__)
    for (; j + POLAR_SIMD_WIDTH <= n; j += POLAR_SIMD_WIDTH) {
        __m256d accum = _mm256_setzero_pd();
        for (size_t i = 0; i < n; ++i) {
            const __m256d values = _mm256_loadu_pd(weight + i * n + j);
            const __m256d scale = _mm256_set1_pd(row_scale[i]);
            accum = _mm256_add_pd(accum, _mm256_mul_pd(values, scale));
        }
        _mm256_storeu_pd(out + j, accum);
    }
#endif
    for (; j < n; ++j) {
        double sum = 0.0;
        for (size_t i = 0; i < n; ++i)
            sum += row_scale[i] * weight[i * n + j];
        out[j] = sum;
    }
}

static int finite_positive(double x) {
    return isfinite(x) && x > 0.0;
}

static double relative_error(double actual, double target) {
    return fabs(actual - target) / target;
}

static PolarBivectorSinkhornStatus validate_inputs(
    const PolarBivectorOverlap *overlap,
    const double *row_target,
    const double *col_target,
    size_t max_iterations,
    double tolerance,
    const double *row_scale,
    const double *col_scale,
    const double *scratch) {
    if (overlap == NULL || row_target == NULL || col_target == NULL ||
        row_scale == NULL || col_scale == NULL || scratch == NULL ||
        overlap->n == 0 || overlap->rotor_components == 0 ||
        overlap->weight == NULL || overlap->rotor == NULL ||
        max_iterations == 0 || !isfinite(tolerance) || tolerance <= 0.0)
        return POLAR_BIVECTOR_SINKHORN_INVALID_ARGUMENT;

    const size_t n = overlap->n;
    if (n > SIZE_MAX / n) return POLAR_BIVECTOR_SINKHORN_INVALID_ARGUMENT;
    const size_t entries = n * n;
    if (entries > SIZE_MAX / sizeof(double) ||
        overlap->rotor_components > SIZE_MAX / entries ||
        overlap->rotor_components * entries > SIZE_MAX / sizeof(double))
        return POLAR_BIVECTOR_SINKHORN_INVALID_ARGUMENT;
    for (size_t i = 0; i < n; ++i) {
        if (!finite_positive(row_target[i]) || !finite_positive(col_target[i]))
            return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
    }
    for (size_t k = 0; k < entries; ++k) {
        if (!finite_positive(overlap->weight[k]))
            return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
    }
    return POLAR_BIVECTOR_SINKHORN_OK;
}

PolarBivectorSinkhornStatus polar_bivector_overlap_sinkhorn(
    PolarBivectorOverlap *overlap,
    const double *row_target,
    const double *col_target,
    size_t max_iterations,
    double tolerance,
    double *row_scale,
    double *col_scale,
    double *scratch,
    size_t *iterations_used) {
    if (iterations_used != NULL) *iterations_used = 0;
    PolarBivectorSinkhornStatus status = validate_inputs(
        overlap, row_target, col_target, max_iterations, tolerance,
        row_scale, col_scale, scratch);
    if (status != POLAR_BIVECTOR_SINKHORN_OK) return status;

    const size_t n = overlap->n;
    double row_mass = 0.0;
    double col_mass = 0.0;
    for (size_t i = 0; i < n; ++i) {
        row_mass += row_target[i];
        col_mass += col_target[i];
    }
    if (!isfinite(row_mass) || !isfinite(col_mass) || row_mass <= 0.0 || col_mass <= 0.0)
        return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
    const double mass_scale = fmax(1.0, fmax(row_mass, col_mass));
    if (fabs(row_mass - col_mass) > tolerance * mass_scale)
        return POLAR_BIVECTOR_SINKHORN_INFEASIBLE_TARGETS;

    for (size_t i = 0; i < n; ++i) {
        row_scale[i] = 1.0;
        col_scale[i] = 1.0;
    }

    int converged = 0;
    size_t iteration = 0;
    for (; iteration < max_iterations; ++iteration) {
        for (size_t i = 0; i < n; ++i) {
            const double sum = row_dot(overlap->weight + i * n, col_scale, n);
            if (!finite_positive(sum)) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
            row_scale[i] = row_target[i] / sum;
            if (!finite_positive(row_scale[i])) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
        }

        column_sums(overlap->weight, row_scale, n, scratch);
        for (size_t j = 0; j < n; ++j) {
            if (!finite_positive(scratch[j])) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
            col_scale[j] = col_target[j] / scratch[j];
            if (!finite_positive(col_scale[j])) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
        }

        double max_error = 0.0;
        for (size_t i = 0; i < n; ++i) {
            const double sum = row_scale[i] *
                row_dot(overlap->weight + i * n, col_scale, n);
            if (!isfinite(sum)) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
            const double error = relative_error(sum, row_target[i]);
            if (error > max_error) max_error = error;
        }
        column_sums(overlap->weight, row_scale, n, scratch);
        for (size_t j = 0; j < n; ++j) {
            const double sum = col_scale[j] * scratch[j];
            if (!isfinite(sum)) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
            const double error = relative_error(sum, col_target[j]);
            if (error > max_error) max_error = error;
        }
        if (iterations_used != NULL) *iterations_used = iteration + 1;
        if (max_error <= tolerance) {
            converged = 1;
            break;
        }
    }
    if (!converged) return POLAR_BIVECTOR_SINKHORN_MAX_ITERATIONS;

    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            const double scaled = row_scale[i] * overlap->weight[i * n + j] * col_scale[j];
            if (!finite_positive(scaled)) return POLAR_BIVECTOR_SINKHORN_INVALID_DATA;
        }
    }

    for (size_t i = 0; i < n; ++i) {
        size_t k = i * n;
        size_t col = 0;
#if defined(__AVX512F__)
        const __m512d rowscale = _mm512_set1_pd(row_scale[i]);
        for (; col + POLAR_SIMD_WIDTH <= n; col += POLAR_SIMD_WIDTH) {
            const __m512d w = _mm512_loadu_pd(overlap->weight + k + col);
            const __m512d v = _mm512_loadu_pd(col_scale + col);
            const __m512d scaled = _mm512_mul_pd(_mm512_mul_pd(rowscale, w), v);
            _mm512_storeu_pd(overlap->weight + k + col, scaled);
        }
#elif defined(__AVX2__)
        const __m256d rowscale = _mm256_set1_pd(row_scale[i]);
        for (; col + POLAR_SIMD_WIDTH <= n; col += POLAR_SIMD_WIDTH) {
            const __m256d w = _mm256_loadu_pd(overlap->weight + k + col);
            const __m256d v = _mm256_loadu_pd(col_scale + col);
            const __m256d scaled = _mm256_mul_pd(_mm256_mul_pd(rowscale, w), v);
            _mm256_storeu_pd(overlap->weight + k + col, scaled);
        }
#endif
        for (; col < n; ++col)
            overlap->weight[k + col] = row_scale[i] * overlap->weight[k + col] * col_scale[col];
    }
    return POLAR_BIVECTOR_SINKHORN_OK;
}
