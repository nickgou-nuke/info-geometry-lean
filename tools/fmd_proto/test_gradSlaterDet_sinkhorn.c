#include "gradSlaterDet.h"

#include <math.h>
#include <stdio.h>
#include <string.h>

static int close_enough(double x, double y, double tol) {
    return fabs(x - y) <= tol;
}

static int test_sinkhorn_balances_and_preserves_rotor(void) {
    double weight[] = {1.0, 2.0, 3.0, 4.0};
    double weight_before[4];
    memcpy(weight_before, weight, sizeof(weight));
    double rotor[] = {0.25, -0.5, 0.75, 1.0, 2.0, 3.0, 4.0, 5.0};
    double rotor_before[8];
    memcpy(rotor_before, rotor, sizeof(rotor));
    PolarBivectorOverlap overlap = {2, 2, weight, rotor};
    const double target[] = {1.0, 1.0};
    double row_scale[2], col_scale[2], scratch[2];
    size_t iterations = 0;

    PolarBivectorSinkhornStatus status = polar_bivector_overlap_sinkhorn(
        &overlap, target, target, 10000, 1e-12,
        row_scale, col_scale, scratch, &iterations);
    if (status != POLAR_BIVECTOR_SINKHORN_OK || iterations == 0) {
        fprintf(stderr, "balancing failed: status=%d iterations=%zu\n", status, iterations);
        return 0;
    }
    if (!close_enough(weight[0] + weight[1], 1.0, 1e-10) ||
        !close_enough(weight[2] + weight[3], 1.0, 1e-10) ||
        !close_enough(weight[0] + weight[2], 1.0, 1e-10) ||
        !close_enough(weight[1] + weight[3], 1.0, 1e-10)) {
        fprintf(stderr, "balanced weights miss target marginals\n");
        return 0;
    }
    if (memcmp(rotor, rotor_before, sizeof(rotor)) != 0) {
        fprintf(stderr, "Sinkhorn modified the rotor planes\n");
        return 0;
    }
    for (size_t i = 0; i < 2; ++i) {
        for (size_t j = 0; j < 2; ++j) {
            const double expected = row_scale[i] * weight_before[i * 2 + j] * col_scale[j];
            if (!close_enough(weight[i * 2 + j], expected, 1e-14)) {
                fprintf(stderr, "balanced weights do not equal diagonal scaling\n");
                return 0;
            }
        }
    }
    for (size_t i = 0; i < 4; ++i) {
        if (!(weight[i] > 0.0) || !isfinite(weight[i])) {
            fprintf(stderr, "Sinkhorn produced a nonpositive/nonfinite weight\n");
            return 0;
        }
    }
    return 1;
}

static int test_invalid_weight_is_rejected_without_mutation(void) {
    double weight[] = {1.0, 0.0, 3.0, 4.0};
    double original[4];
    memcpy(original, weight, sizeof(weight));
    double rotor[] = {1.0, 2.0, 3.0, 4.0};
    PolarBivectorOverlap overlap = {2, 1, weight, rotor};
    const double target[] = {1.0, 1.0};
    double row_scale[2], col_scale[2], scratch[2];

    PolarBivectorSinkhornStatus status = polar_bivector_overlap_sinkhorn(
        &overlap, target, target, 100, 1e-10,
        row_scale, col_scale, scratch, NULL);
    return status == POLAR_BIVECTOR_SINKHORN_INVALID_DATA &&
        memcmp(weight, original, sizeof(weight)) == 0;
}

static int test_marginal_mass_mismatch_is_rejected_without_mutation(void) {
    double weight[] = {1.0, 2.0, 3.0, 4.0};
    double original[4];
    memcpy(original, weight, sizeof(weight));
    double rotor[] = {1.0, 2.0, 3.0, 4.0};
    PolarBivectorOverlap overlap = {2, 1, weight, rotor};
    const double row_target[] = {1.0, 1.0};
    const double col_target[] = {1.0, 2.0};
    double row_scale[2], col_scale[2], scratch[2];

    PolarBivectorSinkhornStatus status = polar_bivector_overlap_sinkhorn(
        &overlap, row_target, col_target, 100, 1e-10,
        row_scale, col_scale, scratch, NULL);
    return status == POLAR_BIVECTOR_SINKHORN_INFEASIBLE_TARGETS &&
        memcmp(weight, original, sizeof(weight)) == 0;
}

static int test_iteration_limit_is_atomic(void) {
    double weight[] = {1.0, 2.0, 3.0, 4.0};
    double original[4];
    memcpy(original, weight, sizeof(weight));
    double rotor[] = {1.0, 2.0, 3.0, 4.0};
    PolarBivectorOverlap overlap = {2, 1, weight, rotor};
    const double target[] = {1.0, 1.0};
    double row_scale[2], col_scale[2], scratch[2];

    PolarBivectorSinkhornStatus status = polar_bivector_overlap_sinkhorn(
        &overlap, target, target, 1, 1e-30,
        row_scale, col_scale, scratch, NULL);
    return status == POLAR_BIVECTOR_SINKHORN_MAX_ITERATIONS &&
        memcmp(weight, original, sizeof(weight)) == 0;
}

static int test_extent_with_simd_tail(void) {
    enum { N = 9, ENTRIES = N * N, ROTOR_ENTRIES = 2 * ENTRIES };
    double weight[ENTRIES];
    double rotor[ROTOR_ENTRIES];
    double rotor_before[ROTOR_ENTRIES];
    double row_target[N], col_target[N];
    double row_scale[N], col_scale[N], scratch[N];
    for (size_t i = 0; i < N; ++i) {
        row_target[i] = (double)(i + 1) / 45.0;
        col_target[i] = (double)(N - i) / 45.0;
        for (size_t j = 0; j < N; ++j) {
            weight[i * N + j] = 1.0 + (double)((i * 7 + j * 3) % 11) / 7.0;
            rotor[i * N + j] = (double)(i + 2 * j) / 13.0;
            rotor[ENTRIES + i * N + j] = (double)(3 * i + j) / 17.0;
        }
    }
    memcpy(rotor_before, rotor, sizeof(rotor));
    PolarBivectorOverlap overlap = {N, 2, weight, rotor};
    PolarBivectorSinkhornStatus status = polar_bivector_overlap_sinkhorn(
        &overlap, row_target, col_target, 10000, 1e-11,
        row_scale, col_scale, scratch, NULL);
    if (status != POLAR_BIVECTOR_SINKHORN_OK) {
        fprintf(stderr, "non-power-of-two extent balancing failed: status=%d\n", status);
        return 0;
    }
    for (size_t i = 0; i < N; ++i) {
        double row_sum = 0.0, col_sum = 0.0;
        for (size_t j = 0; j < N; ++j) {
            row_sum += weight[i * N + j];
            col_sum += weight[j * N + i];
        }
        if (!close_enough(row_sum, row_target[i], 1e-10) ||
            !close_enough(col_sum, col_target[i], 1e-10)) {
            fprintf(stderr, "non-power-of-two extent misses target marginals\n");
            return 0;
        }
    }
    return memcmp(rotor, rotor_before, sizeof(rotor)) == 0;
}

int main(void) {
    if (!test_sinkhorn_balances_and_preserves_rotor()) return 1;
    if (!test_invalid_weight_is_rejected_without_mutation()) {
        fprintf(stderr, "invalid weights were not rejected atomically\n");
        return 1;
    }
    if (!test_marginal_mass_mismatch_is_rejected_without_mutation()) {
        fprintf(stderr, "incompatible marginals were not rejected atomically\n");
        return 1;
    }
    if (!test_iteration_limit_is_atomic()) {
        fprintf(stderr, "iteration-limit failure was not atomic\n");
        return 1;
    }
    if (!test_extent_with_simd_tail()) {
        fprintf(stderr, "tail-lane balancing or rotor preservation failed\n");
        return 1;
    }
    puts("PASS: polar-bivector Sinkhorn balances weights and preserves rotor planes");
    return 0;
}
