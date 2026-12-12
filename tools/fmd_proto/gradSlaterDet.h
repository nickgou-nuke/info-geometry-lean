#ifndef INFO_GEOMETRY_FMD_GRAD_SLATER_DET_H
#define INFO_GEOMETRY_FMD_GRAD_SLATER_DET_H

#include <stddef.h>

/*
 * Structure-of-arrays storage for a positive overlap weight and its real rotor
 * components. weight[i*n + j] is the scalar Fisher/Sinkhorn weight. rotor is
 * component-major: rotor[c*n*n + i*n + j]. Sinkhorn scaling changes only weight.
 */
typedef struct {
    size_t n;
    size_t rotor_components;
    double *weight;
    double *rotor;
} PolarBivectorOverlap;

typedef enum {
    POLAR_BIVECTOR_SINKHORN_OK = 0,
    POLAR_BIVECTOR_SINKHORN_INVALID_ARGUMENT,
    POLAR_BIVECTOR_SINKHORN_INVALID_DATA,
    POLAR_BIVECTOR_SINKHORN_INFEASIBLE_TARGETS,
    POLAR_BIVECTOR_SINKHORN_MAX_ITERATIONS
} PolarBivectorSinkhornStatus;

/*
 * Scale a strictly positive n-by-n weight matrix toward positive row and
 * column targets. The caller supplies n-entry row_scale, col_scale, and
 * scratch buffers. On success, weight is replaced by D_row * weight * D_col;
 * rotor is byte-for-byte unchanged. On any failure, weight is unchanged.
 * The writable arrays (weight, row_scale, col_scale, scratch, and the optional
 * iterations_used scalar) must not overlap each other or the read-only rotor,
 * row_target, or col_target arrays. The two target arrays may alias each
 * other.
 *
 * The finite iteration limit is explicit: MAX_ITERATIONS means no mutation
 * was applied. AVX2 and AVX-512 kernels are selected at compile time when the
 * compiler target enables them; otherwise the same API uses the scalar path.
 */
PolarBivectorSinkhornStatus polar_bivector_overlap_sinkhorn(
    PolarBivectorOverlap *overlap,
    const double *row_target,
    const double *col_target,
    size_t max_iterations,
    double tolerance,
    double *row_scale,
    double *col_scale,
    double *scratch,
    size_t *iterations_used);

#endif
