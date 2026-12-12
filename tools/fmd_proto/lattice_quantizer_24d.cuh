#ifndef OZAKI2_LATTICE_QUANTIZER_24D_CUH
#define OZAKI2_LATTICE_QUANTIZER_24D_CUH

#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

namespace ozaki2_lattice {

static constexpr int MAX_MODULI = 16;

/* Exact double-double constants verified against 113-bit binary128 sqrtl(8.0L) / sqrtl(24.0L). */
static constexpr double SQRT8_HI      =  0x1.6a09e667f3bcdp+1;
static constexpr double SQRT8_LO      = -0x1.bdd3413b26456p-53;
static constexpr double INV_SQRT8_HI  =  0x1.6a09e667f3bcdp-2;
static constexpr double INV_SQRT8_LO  = -0x1.bdd3413b26456p-56;
static constexpr double INV_SQRT24_HI =  0x1.a20bd700c2c3ep-3;
static constexpr double INV_SQRT24_LO = -0x1.fde99f28943c7p-62;

static constexpr uint32_t kHostModuli[MAX_MODULI] = {
    256, 255, 253, 251, 247, 241, 239, 233,
    229, 227, 223, 211, 199, 197, 193, 191
};

/* Lean ExtendedBinaryGolay.codeSubmodule <-> Conway-Sloane MOG 4x6 coordinate permutation. */
static constexpr int kMOG_PERM[24] = {
    5, 6, 11, 23, 0, 2, 10, 4, 1, 12, 3, 7,
    15, 13, 18, 8, 16, 19, 21, 20, 14, 22, 17, 9
};
static constexpr int kINV_PERM[24] = {
    4, 8, 5, 10, 7, 0, 1, 11, 15, 23, 6, 2,
    9, 13, 20, 12, 16, 22, 14, 17, 19, 18, 21, 3
};

/* 12 generator basis words (= parity checks by self-duality) of Lean ExtendedBinaryGolay.codeSubmodule. */
static constexpr uint32_t kLeanGolayGen[12] = {
    0x800c75u, 0x8018eau, 0x8031d4u, 0x8063a8u,
    0x80c750u, 0x818ea0u, 0x831d40u, 0x863a80u,
    0x8c7500u, 0x98ea00u, 0xb1d400u, 0xe3a800u
};

/* MOG 4-bit column codewords indexed by [p_col][f4_sym][top_bit]. */
static constexpr uint8_t kCOL_CW[2][4][2] = {
    {{0x0u, 0xFu}, {0xCu, 0x3u}, {0xAu, 0x5u}, {0x6u, 0x9u}},
    {{0xEu, 0x1u}, {0x2u, 0xDu}, {0x4u, 0xBu}, {0x8u, 0x7u}}
};

/* [6, 3, 4] Hexacode H6 over F_4 = {0, 1, 2, 3} (64 codewords). */
static constexpr uint8_t kHEXACODE[64][6] = {
    {0,0,0,0,0,0}, {0,0,1,1,1,1}, {0,0,2,2,2,2}, {0,0,3,3,3,3},
    {0,1,0,1,3,2}, {0,1,1,0,2,3}, {0,1,2,3,1,0}, {0,1,3,2,0,1},
    {0,2,0,2,1,3}, {0,2,1,3,0,2}, {0,2,2,0,3,1}, {0,2,3,1,2,0},
    {0,3,0,3,2,1}, {0,3,1,2,3,0}, {0,3,2,1,0,3}, {0,3,3,0,1,2},
    {1,0,0,1,2,3}, {1,0,1,0,3,2}, {1,0,2,3,0,1}, {1,0,3,2,1,0},
    {1,1,0,0,1,1}, {1,1,1,1,0,0}, {1,1,2,2,3,3}, {1,1,3,3,2,2},
    {1,2,0,3,3,0}, {1,2,1,2,2,1}, {1,2,2,1,1,2}, {1,2,3,0,0,3},
    {1,3,0,2,0,2}, {1,3,1,3,1,3}, {1,3,2,0,2,0}, {1,3,3,1,3,1},
    {2,0,0,2,3,1}, {2,0,1,3,2,0}, {2,0,2,0,1,3}, {2,0,3,1,0,2},
    {2,1,0,3,0,3}, {2,1,1,2,1,2}, {2,1,2,1,2,1}, {2,1,3,0,3,0},
    {2,2,0,0,2,2}, {2,2,1,1,3,3}, {2,2,2,2,0,0}, {2,2,3,3,1,1},
    {2,3,0,1,1,0}, {2,3,1,0,0,1}, {2,3,2,3,3,2}, {2,3,3,2,2,3},
    {3,0,0,3,1,2}, {3,0,1,2,0,3}, {3,0,2,1,3,0}, {3,0,3,0,2,1},
    {3,1,0,2,2,0}, {3,1,1,3,3,1}, {3,1,2,0,0,2}, {3,1,3,1,1,3},
    {3,2,0,1,0,1}, {3,2,1,0,1,0}, {3,2,2,3,2,3}, {3,2,3,2,3,2},
    {3,3,0,0,3,3}, {3,3,1,1,2,2}, {3,3,2,2,1,1}, {3,3,3,3,0,0}
};

/* Paley Type I Hadamard matrix H_24 (p = 23): H_24^T H_24 = H_24 H_24^T = 24 I_24. */
static constexpr int8_t kH24[24][24] = {
    { 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    {-1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1},
    {-1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1},
    {-1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1},
    {-1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1},
    {-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1},
    {-1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1},
    {-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1},
    {-1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1},
    {-1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1},
    {-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1},
    {-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1},
    {-1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1},
    {-1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1},
    {-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1},
    {-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1},
    {-1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1},
    {-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1},
    {-1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1},
    {-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1},
    {-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1},
    {-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1},
    {-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1},
    {-1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1}
};

/* Device constant-memory mirrors for static tables (statically initialized at load time). */
__constant__ int c_mog_perm[24] = {
    5, 6, 11, 23, 0, 2, 10, 4, 1, 12, 3, 7,
    15, 13, 18, 8, 16, 19, 21, 20, 14, 22, 17, 9
};
__constant__ int c_inv_perm[24] = {
    4, 8, 5, 10, 7, 0, 1, 11, 15, 23, 6, 2,
    9, 13, 20, 12, 16, 22, 14, 17, 19, 18, 21, 3
};
__constant__ uint32_t c_lean_golay_gen[12] = {
    0x800c75u, 0x8018eau, 0x8031d4u, 0x8063a8u,
    0x80c750u, 0x818ea0u, 0x831d40u, 0x863a80u,
    0x8c7500u, 0x98ea00u, 0xb1d400u, 0xe3a800u
};
__constant__ uint8_t c_col_cw[2][4][2] = {
    {{0x0u, 0xFu}, {0xCu, 0x3u}, {0xAu, 0x5u}, {0x6u, 0x9u}},
    {{0xEu, 0x1u}, {0x2u, 0xDu}, {0x4u, 0xBu}, {0x8u, 0x7u}}
};
__constant__ uint8_t c_hexacode[64][6] = {
    {0,0,0,0,0,0}, {0,0,1,1,1,1}, {0,0,2,2,2,2}, {0,0,3,3,3,3},
    {0,1,0,1,3,2}, {0,1,1,0,2,3}, {0,1,2,3,1,0}, {0,1,3,2,0,1},
    {0,2,0,2,1,3}, {0,2,1,3,0,2}, {0,2,2,0,3,1}, {0,2,3,1,2,0},
    {0,3,0,3,2,1}, {0,3,1,2,3,0}, {0,3,2,1,0,3}, {0,3,3,0,1,2},
    {1,0,0,1,2,3}, {1,0,1,0,3,2}, {1,0,2,3,0,1}, {1,0,3,2,1,0},
    {1,1,0,0,1,1}, {1,1,1,1,0,0}, {1,1,2,2,3,3}, {1,1,3,3,2,2},
    {1,2,0,3,3,0}, {1,2,1,2,2,1}, {1,2,2,1,1,2}, {1,2,3,0,0,3},
    {1,3,0,2,0,2}, {1,3,1,3,1,3}, {1,3,2,0,2,0}, {1,3,3,1,3,1},
    {2,0,0,2,3,1}, {2,0,1,3,2,0}, {2,0,2,0,1,3}, {2,0,3,1,0,2},
    {2,1,0,3,0,3}, {2,1,1,2,1,2}, {2,1,2,1,2,1}, {2,1,3,0,3,0},
    {2,2,0,0,2,2}, {2,2,1,1,3,3}, {2,2,2,2,0,0}, {2,2,3,3,1,1},
    {2,3,0,1,1,0}, {2,3,1,0,0,1}, {2,3,2,3,3,2}, {2,3,3,2,2,3},
    {3,0,0,3,1,2}, {3,0,1,2,0,3}, {3,0,2,1,3,0}, {3,0,3,0,2,1},
    {3,1,0,2,2,0}, {3,1,1,3,3,1}, {3,1,2,0,0,2}, {3,1,3,1,1,3},
    {3,2,0,1,0,1}, {3,2,1,0,1,0}, {3,2,2,3,2,3}, {3,2,3,2,3,2},
    {3,3,0,0,3,3}, {3,3,1,1,2,2}, {3,3,2,2,1,1}, {3,3,3,3,0,0}
};
__constant__ int8_t c_h24[24][24] = {
    { 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    {-1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1},
    {-1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1},
    {-1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1},
    {-1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1},
    {-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1},
    {-1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1},
    {-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1},
    {-1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1},
    {-1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1},
    {-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1},
    {-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1},
    {-1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1},
    {-1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1},
    {-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1,-1},
    {-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1,-1},
    {-1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1, 1},
    {-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1,-1},
    {-1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1, 1},
    {-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1,-1},
    {-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1,-1},
    {-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1,-1},
    {-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1,-1},
    {-1,-1,-1,-1,-1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1, 1, 1}
};

/* Parameterized CRT constants initialized for all S in 1..16. */
__constant__ uint32_t c_moduli[MAX_MODULI];
__constant__ uint64_t c_barrett_mu[MAX_MODULI];
__constant__ uint32_t c_barrett_mu32[MAX_MODULI];
__constant__ uint32_t c_dp4a_mu32_ceil[MAX_MODULI];
__constant__ uint32_t c_dp4a_wlo[MAX_MODULI];
__constant__ uint32_t c_dp4a_whi[MAX_MODULI];
__constant__ uint32_t c_invP[MAX_MODULI];
__constant__ uint32_t c_Pmod[MAX_MODULI][MAX_MODULI];
__constant__ __uint128_t c_Pprefix[MAX_MODULI];
__constant__ __uint128_t c_Mtotal_by_S[MAX_MODULI + 1];
__constant__ __uint128_t c_Mhalf_by_S[MAX_MODULI + 1];

enum QuantMode {
    QUANT_Z24          = 0, /* Scalar round to Z^24, int_input = q, shift_adj = 0 */
    QUANT_E8_UNIMOD    = 1, /* Mode (a): unimodular E8^3 at step 2^(e-b), int_input = 2q, shift_adj = 2 */
    QUANT_LEECH_UNIMOD = 2, /* Mode (a): unimodular Lambda24 at step 2^(e-b), int_input = a in Lambda24_num, shift_adj = 3 */
    QUANT_E8_SUBLAT    = 3, /* Mode (b): equal integer budget 2E8 subset Z^8, shift_adj = 0 (eff b-1) */
    QUANT_LEECH_SUBLAT = 4, /* Mode (b): equal integer budget Lambda24_num subset Z^24, shift_adj = 0 */
    QUANT_H24_Z24      = 5  /* Mode (b): orthogonal Q24^T pre-rotation + Z^24 scalar round, shift_adj = 0 */
};

typedef cublasStatus_t (*cublasGemmStridedBatchedExFn)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const void *,
    const void *, cudaDataType, int, long long int,
    const void *, cudaDataType, int, long long int,
    const void *,
    void *, cudaDataType, int, long long int,
    int, cublasComputeType_t, cublasGemmAlgo_t);

struct EngineState {
    pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
    bool constants_inited = false;

    int8_t *d_A8 = nullptr;
    int8_t *d_B8 = nullptr;
    int32_t *d_C32 = nullptr;
    int32_t *d_expA = nullptr;
    int32_t *d_expB = nullptr;

    size_t cap_A8 = 0;
    size_t cap_B8 = 0;
    size_t cap_C32 = 0;
    size_t cap_expA = 0;
    size_t cap_expB = 0;
};

inline EngineState &get_state() {
    static EngineState st;
    return st;
}

inline uint32_t mod_inv_u32(uint64_t a, uint32_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp_t = t - q * newt; t = newt; newt = tmp_t;
        int64_t tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) {
        fprintf(stderr, "[ozaki2_lattice] non-invertible modulus!\n");
        abort();
    }
    if (t < 0) t += (int64_t)m;
    return (uint32_t)t;
}

inline void ensure_constants_inited() {
    EngineState &st = get_state();
    if (st.constants_inited) return;

    __uint128_t Pprefix[MAX_MODULI];
    uint64_t barrett_mu[MAX_MODULI];
    uint32_t barrett_mu32[MAX_MODULI];
    uint32_t dp4a_mu32_ceil[MAX_MODULI];
    uint32_t dp4a_wlo[MAX_MODULI];
    uint32_t dp4a_whi[MAX_MODULI];
    uint32_t invP[MAX_MODULI];
    uint32_t Pmod[MAX_MODULI][MAX_MODULI];
    __uint128_t Mtotal_by_S[MAX_MODULI + 1];
    __uint128_t Mhalf_by_S[MAX_MODULI + 1];
    Mtotal_by_S[0] = 1;
    Mhalf_by_S[0] = 0;

    __uint128_t P = 1;
    for (int r = 0; r < MAX_MODULI; ++r) {
        Pprefix[r] = P;
        uint32_t mr = kHostModuli[r];
        barrett_mu[r] = (r == 0) ? 0ULL : (uint64_t)((((__uint128_t)1) << 64) / (uint64_t)mr);
        barrett_mu32[r] = (r == 0) ? 0u : (uint32_t)((1ULL << 32) / (uint64_t)mr);
        dp4a_mu32_ceil[r] = (r == 0) ? 0u :
            (uint32_t)(((1ULL << 32) + (uint64_t)mr - 1ULL) / (uint64_t)mr);
        uint32_t wlo = 0u;
        uint32_t whi = 0u;
        if (r > 0) {
            uint32_t w = 1u;
            for (int b = 0; b < 7; ++b) {
                if (b < 4) {
                    wlo |= (w << (8 * b));
                } else {
                    whi |= (w << (8 * (b - 4)));
                }
                w = (uint32_t)(((uint64_t)w * 256ULL) % (uint64_t)mr);
            }
        }
        dp4a_wlo[r] = wlo;
        dp4a_whi[r] = whi;
        uint32_t p_mod_mr = (uint32_t)(P % mr);
        invP[r] = (r == 0) ? 1u : mod_inv_u32(p_mod_mr, mr);
        for (int q = 0; q < MAX_MODULI; ++q) {
            Pmod[r][q] = (q < r) ? (uint32_t)(Pprefix[q] % mr) : 0u;
        }
        P *= mr;
        Mtotal_by_S[r + 1] = P;
        Mhalf_by_S[r + 1] = P >> 1;
    }

    cudaMemcpyToSymbol(c_moduli, kHostModuli, sizeof(kHostModuli));
    cudaMemcpyToSymbol(c_barrett_mu, barrett_mu, sizeof(barrett_mu));
    cudaMemcpyToSymbol(c_barrett_mu32, barrett_mu32, sizeof(barrett_mu32));
    cudaMemcpyToSymbol(c_dp4a_mu32_ceil, dp4a_mu32_ceil, sizeof(dp4a_mu32_ceil));
    cudaMemcpyToSymbol(c_dp4a_wlo, dp4a_wlo, sizeof(dp4a_wlo));
    cudaMemcpyToSymbol(c_dp4a_whi, dp4a_whi, sizeof(dp4a_whi));
    cudaMemcpyToSymbol(c_invP, invP, sizeof(invP));
    cudaMemcpyToSymbol(c_Pmod, Pmod, sizeof(Pmod));
    cudaMemcpyToSymbol(c_Pprefix, Pprefix, sizeof(Pprefix));
    cudaMemcpyToSymbol(c_Mtotal_by_S, Mtotal_by_S, sizeof(Mtotal_by_S));
    cudaMemcpyToSymbol(c_Mhalf_by_S, Mhalf_by_S, sizeof(Mhalf_by_S));
    st.constants_inited = true;
}

template <typename T>
inline cudaError_t ensure_buf(T **ptr, size_t *cap, size_t needed) {
    if (needed <= *cap) return cudaSuccess;
    if (*ptr) {
        cudaFree(*ptr);
        *ptr = nullptr;
        *cap = 0;
    }
    cudaError_t err = cudaMalloc((void **)ptr, needed * sizeof(T));
    if (err == cudaSuccess) *cap = needed;
    return err;
}

/* ============================================================================
 * Host+Device Lattice Quantizer Primitives (E8, E8^3, Leech24, Paley H24)
 * ============================================================================ */

__host__ __device__ inline int get_mog_perm(int i) {
#ifdef __CUDA_ARCH__
    return c_mog_perm[i];
#else
    return kMOG_PERM[i];
#endif
}

__host__ __device__ inline int get_inv_perm(int i) {
#ifdef __CUDA_ARCH__
    return c_inv_perm[i];
#else
    return kINV_PERM[i];
#endif
}

__host__ __device__ inline uint8_t get_col_cw(int p_col, int sym, int t) {
#ifdef __CUDA_ARCH__
    return c_col_cw[p_col][sym][t];
#else
    return kCOL_CW[p_col][sym][t];
#endif
}

__host__ __device__ inline uint8_t get_hexacode(int w, int j) {
#ifdef __CUDA_ARCH__
    return c_hexacode[w][j];
#else
    return kHEXACODE[w][j];
#endif
}

__host__ __device__ inline int8_t get_h24(int r, int c) {
#ifdef __CUDA_ARCH__
    return c_h24[r][c];
#else
    return kH24[r][c];
#endif
}

__host__ __device__ inline uint32_t get_lean_golay_gen(int r) {
#ifdef __CUDA_ARCH__
    return c_lean_golay_gen[r];
#else
    return kLeanGolayGen[r];
#endif
}

__host__ __device__ inline int popcnt32(uint32_t x) {
#ifdef __CUDA_ARCH__
    return __popc(x);
#else
    return __builtin_popcount(x);
#endif
}

/* Exact Conway-Sloane D_8 nearest-point quantizer. */
__host__ __device__ inline void q_D8(const double x[8], int64_t z_out[8], double *dist2_out) {
    int parity = 0;
    int best_k = 0;
    double best_abs = -1.0;
    for (int i = 0; i < 8; ++i) {
        int64_t zi = llrint(x[i]);
        z_out[i] = zi;
        parity ^= (int)(zi & 1LL);
        double d = fabs(x[i] - (double)zi);
        if (d > best_abs) {
            best_abs = d;
            best_k = i;
        }
    }
    if (parity) {
        double dk = x[best_k] - (double)z_out[best_k];
        z_out[best_k] += (dk >= 0.0) ? 1LL : -1LL;
    }
    if (dist2_out) {
        double d2 = 0.0;
        for (int i = 0; i < 8; ++i) {
            double diff = x[i] - (double)z_out[i];
            d2 += diff * diff;
        }
        *dist2_out = d2;
    }
}

/* Exact Conway-Sloane D_8 + 0.5*1 nearest-point quantizer using Knuth TwoSum for y[i] - 0.5
 * so |y[i]| >= 2^52 (where ULP >= 1.0) and half-integer ties remain exact. */
__host__ __device__ inline void q_D8_shifted_half(
    const double y[8], int64_t z_out[8], double *dist2_out) {
    int parity = 0;
    int best_k = 0;
    double min_half_minus_abs = 1e300;
    int64_t flip_dir = 1LL;
    double f_arr[8], t_arr[8];

    for (int i = 0; i < 8; ++i) {
        /* Knuth TwoSum(y[i], -0.5): s + t == y[i] - 0.5 identically for all finite doubles. */
        double yi = y[i];
        double s = yi - 0.5;
        double bb = s - yi;
        double t = (yi - (s - bb)) - (0.5 + bb);

        int64_t vi = llrint(s);
        double f = s - (double)vi; /* Exact: for |s| < 2^52 in [-0.5, 0.5]; for |s| >= 2^52, f == 0.0 */
        if (f == 0.5 && t > 0.0) {
            ++vi;
            f = -0.5;
        } else if (f == -0.5 && t < 0.0) {
            --vi;
            f = 0.5;
        }
        z_out[i] = vi;
        parity ^= (int)(vi & 1LL);
        f_arr[i] = f;
        t_arr[i] = t;

        bool nonneg = (f > 0.0) || (f == 0.0 && t >= 0.0);
        double half_minus_abs = nonneg ? ((0.5 - f) - t) : ((0.5 + f) + t);
        if (half_minus_abs < min_half_minus_abs) {
            min_half_minus_abs = half_minus_abs;
            best_k = i;
            flip_dir = nonneg ? 1LL : -1LL;
        }
    }

    int64_t flipped_delta[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    if (parity) {
        z_out[best_k] += flip_dir;
        flipped_delta[best_k] = flip_dir;
    }

    if (dist2_out) {
        double d2 = 0.0;
        for (int i = 0; i < 8; ++i) {
            double diff = (f_arr[i] - (double)flipped_delta[i]) + t_arr[i];
            d2 += diff * diff;
        }
        *dist2_out = d2;
    }
}

/* Exact Conway-Sloane E_8 nearest-point quantizer returning 2*q in 2*E8 subset Z^8. */
__host__ __device__ inline void q_E8(const double y[8], int64_t q2_out[8]) {
    int64_t u[8], v[8];
    double du = 0.0, dv = 0.0;
    q_D8(y, u, &du);
    q_D8_shifted_half(y, v, &dv);
    if (du <= dv) {
        for (int i = 0; i < 8; ++i) q2_out[i] = 2LL * u[i];
    } else {
        for (int i = 0; i < 8; ++i) q2_out[i] = 2LL * v[i] + 1LL;
    }
}

__host__ __device__ inline bool verify_e8_int2(const int64_t *q2) {
    int parity = (int)(q2[0] & 1LL);
    int64_t sum = 0;
    for (int i = 0; i < 8; ++i) {
        if ((int)(q2[i] & 1LL) != parity) return false;
        sum += (q2[i] - (int64_t)parity) >> 1;
    }
    return (sum & 1LL) == 0LL;
}

__host__ __device__ inline void quantize_e8_int2_f64(const double *y, int64_t *q2_out) {
    q_E8(y, q2_out);
}

__host__ __device__ inline void quantize_e8_f64(const double *y, double *out) {
    int64_t q2[8];
    q_E8(y, q2);
    for (int i = 0; i < 8; ++i) {
        out[i] = 0.5 * (double)q2[i];
    }
}

__host__ __device__ inline void quantize_e8_3_int2_f64(const double *y, int64_t *q2_out) {
    q_E8(y + 0,  q2_out + 0);
    q_E8(y + 8,  q2_out + 8);
    q_E8(y + 16, q2_out + 16);
}

__host__ __device__ inline void quantize_e8_3_24d_f64(const double *y, double *out) {
    quantize_e8_f64(y + 0,  out + 0);
    quantize_e8_f64(y + 8,  out + 8);
    quantize_e8_f64(y + 16, out + 16);
}

/* Internal 5-step Conway-Sloane (1986) MOG / Hexacode H6 nearest-point decoder
 * in Lambda_24^num = sqrt(8)*Lambda_24, given a double-double input (p_hi[i], p_lo[i]).
 * When direct_int is false, (p_hi, p_lo) = two_prod(y, sqrt(8)).
 * When direct_int is true, p_hi = x, p_lo = 0 (for direct quantization onto Lambda_24^num). */
__host__ __device__ inline void quantize_leech24_num_dd(
    const double p_hi[24], const double p_lo[24], int64_t *a_out) {
    int64_t q8[24];
    double y_rem[24];
    for (int i = 0; i < 24; ++i) {
        int64_t q = 8LL * llrint((p_hi[i] + p_lo[i]) * 0.125);
        q8[i] = q;
        y_rem[i] = (p_hi[i] - (double)q) + p_lo[i];
    }

    double w[24];
    for (int i = 0; i < 24; ++i) {
        w[i] = y_rem[get_mog_perm(i)];
    }

    double best_global_err = 1e300;
    int best_p_branch = 0;
    int best_p_col = 0;
    uint8_t best_hw[6] = {0, 0, 0, 0, 0, 0};
    uint8_t best_ts_final[6] = {0, 0, 0, 0, 0, 0};

    for (int p_branch = 0; p_branch < 2; ++p_branch) {
        /* Step 1: 48 1D coset roundings. */
        double d0[24][2];
        double delta[24][2];
        uint8_t p0[24][2];
        for (int i = 0; i < 24; ++i) {
            for (int b = 0; b < 2; ++b) {
                double m = (double)(p_branch + 2 * b);
                double u = (w[i] - m) * 0.25;
                int64_t z0 = llrint(u);
                double diff = u - (double)z0;
                d0[i][b] = 16.0 * diff * diff;
                double dl = 16.0 * (1.0 - 2.0 * fabs(diff));
                delta[i][b] = (dl > 0.0) ? dl : 0.0;
                p0[i][b] = (uint8_t)(z0 & 1LL);
            }
        }

        /* Step 2: 4D column D_4-coset scores. */
        double col_err[6][16][2];
        for (int j = 0; j < 6; ++j) {
            for (int bits = 0; bits < 16; ++bits) {
                double eb = 0.0;
                double mn = 1e300;
                int bp = 0;
                for (int r = 0; r < 4; ++r) {
                    int b = (bits >> r) & 1;
                    int idx = 4 * j + r;
                    eb += d0[idx][b];
                    bp ^= (int)p0[idx][b];
                    if (delta[idx][b] < mn) mn = delta[idx][b];
                }
                col_err[j][bits][bp] = eb;
                col_err[j][bits][bp ^ 1] = eb + mn;
            }
        }

        /* Step 3: Hexacode H6 ML search over p_col in {0, 1}. */
        for (int p_col = 0; p_col < 2; ++p_col) {
            double best_e[6][4];
            uint8_t best_ts[6][4];
            double pen[6][4][4];

            for (int j = 0; j < 6; ++j) {
                for (int sym = 0; sym < 4; ++sym) {
                    uint8_t cw0 = get_col_cw(p_col, sym, 0);
                    uint8_t cw1 = get_col_cw(p_col, sym, 1);
                    double e[4];
                    e[0] = col_err[j][cw0][0];
                    e[1] = col_err[j][cw0][1];
                    e[2] = col_err[j][cw1][0];
                    e[3] = col_err[j][cw1][1];

                    int ts0 = 0;
                    double emin = e[0];
                    for (int ts = 1; ts < 4; ++ts) {
                        if (e[ts] < emin) {
                            emin = e[ts];
                            ts0 = ts;
                        }
                    }
                    best_e[j][sym] = emin;
                    best_ts[j][sym] = (uint8_t)ts0;
                    pen[j][sym][0] = 0.0;
                    pen[j][sym][1] = e[ts0 ^ 1] - emin;
                    pen[j][sym][2] = e[ts0 ^ 2] - emin;
                    pen[j][sym][3] = e[ts0 ^ 3] - emin;
                }
            }

            uint8_t target_par = (uint8_t)((p_col << 1) | p_branch);
            for (int w_idx = 0; w_idx < 64; ++w_idx) {
                uint8_t hw[6];
                double lb = 0.0;
                uint8_t syn = target_par;
                for (int j = 0; j < 6; ++j) {
                    uint8_t s = get_hexacode(w_idx, j);
                    hw[j] = s;
                    lb += best_e[j][s];
                    syn ^= best_ts[j][s];
                }
                if (lb >= best_global_err) continue;

                double total_err = lb;
                uint8_t flip_mask[6] = {0, 0, 0, 0, 0, 0};

                if (syn != 0) {
                    /* Option A: 1 column flips by syn. */
                    double best_1 = 1e300;
                    int j_1 = 0;
                    for (int j = 0; j < 6; ++j) {
                        double p = pen[j][hw[j]][syn];
                        if (p < best_1) {
                            best_1 = p;
                            j_1 = j;
                        }
                    }

                    /* Option B: 2 distinct columns flip by eA, eB where {eA, eB} = {1,2,3} \ {syn}. */
                    int eA = (syn == 1) ? 2 : 1;
                    int eB = (syn == 3) ? 2 : 3;
                    double minA1 = 1e300, minA2 = 1e300;
                    int idxA1 = -1, idxA2 = -1;
                    double minB1 = 1e300, minB2 = 1e300;
                    int idxB1 = -1, idxB2 = -1;
                    for (int j = 0; j < 6; ++j) {
                        double pA = pen[j][hw[j]][eA];
                        if (pA < minA1) {
                            minA2 = minA1; idxA2 = idxA1;
                            minA1 = pA;    idxA1 = j;
                        } else if (pA < minA2) {
                            minA2 = pA;    idxA2 = j;
                        }
                        double pB = pen[j][hw[j]][eB];
                        if (pB < minB1) {
                            minB2 = minB1; idxB2 = idxB1;
                            minB1 = pB;    idxB1 = j;
                        } else if (pB < minB2) {
                            minB2 = pB;    idxB2 = j;
                        }
                    }
                    double best_2;
                    int j2A, j2B;
                    if (idxA1 != idxB1) {
                        best_2 = minA1 + minB1;
                        j2A = idxA1;
                        j2B = idxB1;
                    } else {
                        double opt1 = minA1 + minB2;
                        double opt2 = minA2 + minB1;
                        if (opt1 <= opt2) {
                            best_2 = opt1;
                            j2A = idxA1;
                            j2B = idxB2;
                        } else {
                            best_2 = opt2;
                            j2A = idxA2;
                            j2B = idxB1;
                        }
                    }

                    if (best_1 <= best_2) {
                        total_err = lb + best_1;
                        flip_mask[j_1] = syn;
                    } else {
                        total_err = lb + best_2;
                        flip_mask[j2A] = (uint8_t)eA;
                        flip_mask[j2B] = (uint8_t)eB;
                    }
                }

                if (total_err < best_global_err) {
                    best_global_err = total_err;
                    best_p_branch = p_branch;
                    best_p_col = p_col;
                    for (int j = 0; j < 6; ++j) {
                        best_hw[j] = hw[j];
                        best_ts_final[j] = (uint8_t)(best_ts[j][hw[j]] ^ flip_mask[j]);
                    }
                }
            }
        }
    }

    /* Step 4: Reconstruct winning 24D Lambda_24^num vector. */
    int64_t a_mog[24];
    for (int j = 0; j < 6; ++j) {
        int t = (best_ts_final[j] >> 1) & 1;
        int bp_target = best_ts_final[j] & 1;
        uint8_t cw = get_col_cw(best_p_col, best_hw[j], t);

        int64_t z0[4];
        double diff[4];
        double dl[4];
        int bp = 0;
        for (int r = 0; r < 4; ++r) {
            int b = (cw >> r) & 1;
            double m = (double)(best_p_branch + 2 * b);
            double u = (w[4 * j + r] - m) * 0.25;
            z0[r] = llrint(u);
            diff[r] = u - (double)z0[r];
            dl[r] = 16.0 * (1.0 - 2.0 * fabs(diff[r]));
            bp ^= (int)(z0[r] & 1LL);
        }
        if (bp != bp_target) {
            int r_min = 0;
            double min_dl = dl[0];
            for (int r = 1; r < 4; ++r) {
                if (dl[r] < min_dl) {
                    min_dl = dl[r];
                    r_min = r;
                }
            }
            z0[r_min] += (diff[r_min] >= 0.0) ? 1LL : -1LL;
        }
        for (int r = 0; r < 4; ++r) {
            int b = (cw >> r) & 1;
            a_mog[4 * j + r] = (int64_t)(best_p_branch + 2 * b) + 4LL * z0[r];
        }
    }

    for (int i = 0; i < 24; ++i) {
        a_out[i] = a_mog[get_inv_perm(i)] + q8[i];
    }
}

/* Exact Conway-Sloane Leech lattice quantizer returning integer numerator a in Lambda_24^num
 * closest to sqrt(8) * y (using 106-bit fma two-product). */
__host__ __device__ inline void quantize_leech24_num_f64(const double *y, int64_t *a_out) {
    double p_hi[24], p_lo[24];
    for (int i = 0; i < 24; ++i) {
        double yi = y[i];
        double hi = yi * SQRT8_HI;
        double lo = fma(yi, SQRT8_HI, -hi) + yi * SQRT8_LO;
        p_hi[i] = hi;
        p_lo[i] = lo;
    }
    quantize_leech24_num_dd(p_hi, p_lo, a_out);
}

/* Direct quantization of x onto integer sublattice Lambda_24^num subset Z^24 (without sqrt(8) factor). */
__host__ __device__ inline void quantize_leech24_num_direct_f64(const double *x, int64_t *a_out) {
    double p_hi[24], p_lo[24];
    for (int i = 0; i < 24; ++i) {
        p_hi[i] = x[i];
        p_lo[i] = 0.0;
    }
    quantize_leech24_num_dd(p_hi, p_lo, a_out);
}

/* Exact Conway-Sloane Leech lattice quantizer returning Lambda_24 vector out = a / sqrt(8). */
__host__ __device__ inline void quantize_leech24_f64(const double *y, double *out) {
    int64_t a[24];
    quantize_leech24_num_f64(y, a);
    for (int i = 0; i < 24; ++i) {
        double da = (double)a[i];
        out[i] = fma(da, INV_SQRT8_HI, da * INV_SQRT8_LO);
    }
}

/* Verify LeechLattice.numerator membership invariants:
 * (1) parity uniformity a[i] == t (mod 2),
 * (2) c in ExtendedBinaryGolay.codeSubmodule (12 parity checks == 0),
 * (3) sum z_i == t (mod 2),
 * (4) ||a||^2 % 16 == 0. */
__host__ __device__ inline bool verify_leech24_num(
    const int64_t *a, uint64_t *norm_sq_out = nullptr, int *branch_out = nullptr) {
    int t = (int)(a[0] & 1LL);
    uint32_t c_mask = 0u;
    int64_t sum_z = 0;
    __uint128_t norm_sq = 0;

    for (int i = 0; i < 24; ++i) {
        if ((int)(a[i] & 1LL) != t) return false;
        int64_t rem = a[i] - (int64_t)t;
        int64_t ci = (rem >> 1) & 1LL;
        int64_t zi = (rem - 2LL * ci) >> 2;
        if (ci) c_mask |= (1u << i);
        sum_z += zi;
        __int128 ai = (__int128)a[i];
        norm_sq += (__uint128_t)(ai * ai);
    }
    if ((int)(sum_z & 1LL) != t) return false;
    for (int r = 0; r < 12; ++r) {
        if ((popcnt32(c_mask & get_lean_golay_gen(r)) & 1) != 0) return false;
    }
    if ((norm_sq % 16u) != 0u) return false;
    if (norm_sq_out) *norm_sq_out = (uint64_t)norm_sq;
    if (branch_out) *branch_out = t;
    return true;
}

/* Orthogonal pre-rotation helpers: Q24 = (1/sqrt(24)) H_24, Q24^T = (1/sqrt(24)) H_24^T. */
__host__ __device__ inline void apply_q24_t(const double *in, double *out) {
    for (int r = 0; r < 24; ++r) {
        double acc = 0.0;
        for (int c = 0; c < 24; ++c) {
            acc += (double)get_h24(c, r) * in[c];
        }
        out[r] = fma(acc, INV_SQRT24_HI, acc * INV_SQRT24_LO);
    }
}

__host__ __device__ inline void apply_q24(const double *in, double *out) {
    for (int r = 0; r < 24; ++r) {
        double acc = 0.0;
        for (int c = 0; c < 24; ++c) {
            acc += (double)get_h24(r, c) * in[c];
        }
        out[r] = fma(acc, INV_SQRT24_HI, acc * INV_SQRT24_LO);
    }
}

/* ============================================================================
 * Barrett & __dp4a Residue Primitives
 * ============================================================================ */

__device__ __forceinline__ uint32_t mod_barrett_u64(uint64_t u, uint32_t m, uint64_t mu) {
    uint64_t q = __umul64hi(u, mu);
    uint64_t rem = u - q * (uint64_t)m;
    if (rem >= (uint64_t)m) rem -= (uint64_t)m;
    return (uint32_t)rem;
}

__device__ __forceinline__ uint32_t mod_barrett_u32(uint32_t u, uint32_t m, uint32_t mu32) {
    uint32_t q = __umulhi(u, mu32);
    uint32_t rem = u - q * m;
    if (rem >= m) rem -= m;
    return rem;
}

__device__ __forceinline__ uint32_t mod_barrett_dp4a_u32(uint32_t u, uint32_t m, uint32_t mu32_ceil) {
    uint32_t q = __umulhi(u, mu32_ceil);
    return u - q * m;
}

__device__ __forceinline__ uint32_t mod_barrett_i64_pos(int64_t val, int r) {
    if (r == 0) return (uint32_t)(val & 255);
    uint32_t m = c_moduli[r];
    uint64_t u = (val < 0) ? ((uint64_t)(-(val + 1)) + 1ULL) : (uint64_t)val;
    uint32_t rem = mod_barrett_u64(u, m, c_barrett_mu[r]);
    return (val < 0 && rem != 0) ? (m - rem) : rem;
}

__device__ __forceinline__ int8_t sym_mod_barrett_i64(int64_t val, int r) {
    if (r == 0) return (int8_t)(val & 255);
    uint32_t m = c_moduli[r];
    uint32_t rem = mod_barrett_i64_pos(val, r);
    int32_t signed_r = (rem > (m >> 1)) ? ((int32_t)rem - (int32_t)m) : (int32_t)rem;
    return (int8_t)signed_r;
}

__device__ __forceinline__ void prep_dp4a_mag(
    int64_t val, uint32_t &lo4, uint32_t &hi4, uint32_t &neg, bool &fast) {
    neg = (val < 0) ? 1u : 0u;
    uint64_t u = neg ? ((uint64_t)(-(val + 1)) + 1ULL) : (uint64_t)val;
    fast = ((u >> 56) == 0ULL);
    lo4 = (uint32_t)u;
    hi4 = (uint32_t)(u >> 32);
}

__device__ __forceinline__ int8_t sym_mod_dp4a_parts(
    int64_t val, uint32_t lo4, uint32_t hi4, uint32_t neg, bool fast, int r) {
    if (r == 0) return (int8_t)(val & 255);
    if (!fast) return sym_mod_barrett_i64(val, r);
    uint32_t m = c_moduli[r];
    uint32_t acc = __dp4a((unsigned int)lo4, (unsigned int)c_dp4a_wlo[r], 0u);
    acc = __dp4a((unsigned int)hi4, (unsigned int)c_dp4a_whi[r], (unsigned int)acc);
    uint32_t rem = mod_barrett_dp4a_u32(acc, m, c_dp4a_mu32_ceil[r]);
    if (neg && rem != 0u) rem = m - rem;
    int32_t signed_r = (rem > (m >> 1)) ? ((int32_t)rem - (int32_t)m) : (int32_t)rem;
    return (int8_t)signed_r;
}

__device__ __forceinline__ double int128_to_double(__int128 v) {
    if (v == 0) return 0.0;
    int neg = (v < 0);
    __uint128_t u = neg ? (-(__uint128_t)v) : (__uint128_t)v;
    uint64_t hi = (uint64_t)(u >> 64);
    uint64_t lo = (uint64_t)u;
    double d = ldexp((double)hi, 64) + (double)lo;
    return neg ? -d : d;
}

/* ============================================================================
 * Parameterized Split & Garner Kernels (S in {13, 15, 16}, runtime mant_shift)
 * ============================================================================ */

template <int S_MOD, int MODE>
__device__ __forceinline__ void quantize_24d_block_to_int64(
    const double blk_in[24], int e, int mant_shift, int64_t q_out[24]) {
    if constexpr (MODE == QUANT_Z24) {
        for (int r = 0; r < 24; ++r) {
            q_out[r] = llrint(ldexp(blk_in[r], mant_shift - e));
        }
    } else if constexpr (MODE == QUANT_E8_UNIMOD) {
        double y[24];
        for (int r = 0; r < 24; ++r) y[r] = ldexp(blk_in[r], mant_shift - e);
        quantize_e8_3_int2_f64(y, q_out);
    } else if constexpr (MODE == QUANT_LEECH_UNIMOD) {
        double y[24];
        for (int r = 0; r < 24; ++r) y[r] = ldexp(blk_in[r], mant_shift - e);
        quantize_leech24_num_f64(y, q_out);
    } else if constexpr (MODE == QUANT_E8_SUBLAT) {
        double y[24];
        for (int r = 0; r < 24; ++r) y[r] = ldexp(blk_in[r], (mant_shift - 1) - e);
        quantize_e8_3_int2_f64(y, q_out);
    } else if constexpr (MODE == QUANT_LEECH_SUBLAT) {
        double x[24];
        for (int r = 0; r < 24; ++r) x[r] = ldexp(blk_in[r], mant_shift - e);
        quantize_leech24_num_direct_f64(x, q_out);
    } else {
        /* QUANT_H24_Z24: blk_in is already rotated by Q24^T. */
        for (int r = 0; r < 24; ++r) {
            q_out[r] = llrint(ldexp(blk_in[r], mant_shift - e));
        }
    }
}

template <int S_MOD, int MODE>
__global__ void split_opA_lattice_kernel(
    const double *__restrict__ A,
    int8_t *__restrict__ A8,
    int32_t *__restrict__ expA,
    int M, int K, int M_pad, int K_eff, int K_pad,
    int lda, long long int strideA, int transa, int mant_shift) {
    int i = (int)blockIdx.x;
    int b = (int)blockIdx.y;
    int tid = (int)threadIdx.x;
    size_t mat_stride = (size_t)gridDim.y * (size_t)M_pad * (size_t)K_pad;
    size_t row_base = ((size_t)b * (size_t)M_pad + (size_t)i) * (size_t)K_pad;

    if (i >= M) {
        if (tid == 0) expA[(size_t)b * (size_t)M_pad + (size_t)i] = 0;
        for (int k = tid; k < K_pad; k += blockDim.x) {
            for (int r = 0; r < S_MOD; ++r) {
                A8[(size_t)r * mat_stride + row_base + (size_t)k] = 0;
            }
        }
        return;
    }

    const double *Ab = A + (size_t)b * (size_t)strideA;
    int num_blocks = K_eff / 24;

    __shared__ double smax[256];
    __shared__ int s_e_raw;
    __shared__ int s_e;
    __shared__ bool s_nonzero;

    double local_max_raw = 0.0;
    for (int k = tid; k < K; k += blockDim.x) {
        double v = transa ? Ab[(size_t)k + (size_t)i * (size_t)lda]
                          : Ab[(size_t)i + (size_t)k * (size_t)lda];
        double av = fabs(v);
        if (av > local_max_raw) local_max_raw = av;
    }
    smax[tid] = local_max_raw;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
        __syncthreads();
    }

    if constexpr (MODE == QUANT_H24_Z24) {
        if (tid == 0) {
            double mu_raw = smax[0];
            int er = 0;
            if (mu_raw > 0.0) {
                frexp(mu_raw, &er);
                s_nonzero = true;
            } else {
                s_nonzero = false;
                s_e = 0;
                expA[(size_t)b * (size_t)M_pad + (size_t)i] = 0;
            }
            s_e_raw = er;
        }
        __syncthreads();

        int e_raw_val = s_e_raw;
        double local_max_rot = 0.0;
        if (s_nonzero) {
            for (int blk = tid; blk < num_blocks; blk += blockDim.x) {
                int k0 = blk * 24;
                double raw_scaled[24], rot[24];
                for (int r = 0; r < 24; ++r) {
                    int k = k0 + r;
                    double rv = (k < K) ? (transa ? Ab[(size_t)k + (size_t)i * (size_t)lda]
                                                  : Ab[(size_t)i + (size_t)k * (size_t)lda])
                                        : 0.0;
                    raw_scaled[r] = ldexp(rv, -e_raw_val);
                }
                apply_q24_t(raw_scaled, rot);
                for (int r = 0; r < 24; ++r) {
                    double av = fabs(rot[r]);
                    if (av > local_max_rot) local_max_rot = av;
                }
            }
        }
        smax[tid] = local_max_rot;
        __syncthreads();
        for (int s = 128; s > 0; s >>= 1) {
            if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
            __syncthreads();
        }
        if (tid == 0 && s_nonzero) {
            double mu_rot = smax[0];
            int e_rot = 0;
            if (mu_rot > 0.0) {
                frexp(mu_rot, &e_rot);
                s_e = e_rot;
                expA[(size_t)b * (size_t)M_pad + (size_t)i] = e_raw_val + e_rot;
            } else {
                s_nonzero = false;
                s_e = 0;
                expA[(size_t)b * (size_t)M_pad + (size_t)i] = 0;
            }
        }
        __syncthreads();
    } else {
        if (tid == 0) {
            double mu = smax[0];
            int e = 0;
            if (mu > 0.0) {
                frexp(mu, &e);
                s_nonzero = true;
            } else {
                s_nonzero = false;
            }
            s_e_raw = 0;
            s_e = e;
            expA[(size_t)b * (size_t)M_pad + (size_t)i] = e;
        }
        __syncthreads();
    }

    int e_raw = s_e_raw;
    int e = s_e;
    bool nz = s_nonzero;

    if constexpr (MODE == QUANT_Z24) {
        for (int k = tid; k < K_pad; k += blockDim.x) {
            int64_t q = 0;
            uint32_t lo4 = 0u, hi4 = 0u, neg = 0u;
            bool fast = true;
            if (nz && k < K) {
                double v = transa ? Ab[(size_t)k + (size_t)i * (size_t)lda]
                                  : Ab[(size_t)i + (size_t)k * (size_t)lda];
                q = llrint(ldexp(v, mant_shift - e));
                prep_dp4a_mag(q, lo4, hi4, neg, fast);
            }
            #pragma unroll
            for (int r = 0; r < S_MOD; ++r) {
                A8[(size_t)r * mat_stride + row_base + (size_t)k] =
                    (nz && k < K) ? sym_mod_dp4a_parts(q, lo4, hi4, neg, fast, r) : (int8_t)0;
            }
        }
    } else {
        for (int blk = tid; blk < num_blocks; blk += blockDim.x) {
            int k0 = blk * 24;
            if (!nz) {
                for (int c = 0; c < 24; ++c) {
                    int k = k0 + c;
                    #pragma unroll
                    for (int r = 0; r < S_MOD; ++r) {
                        A8[(size_t)r * mat_stride + row_base + (size_t)k] = 0;
                    }
                }
                continue;
            }
            double raw[24], blk_in[24];
            for (int c = 0; c < 24; ++c) {
                int k = k0 + c;
                raw[c] = (k < K) ? (transa ? Ab[(size_t)k + (size_t)i * (size_t)lda]
                                           : Ab[(size_t)i + (size_t)k * (size_t)lda])
                                 : 0.0;
            }
            if constexpr (MODE == QUANT_H24_Z24) {
                double raw_scaled[24];
                for (int c = 0; c < 24; ++c) raw_scaled[c] = ldexp(raw[c], -e_raw);
                apply_q24_t(raw_scaled, blk_in);
            } else {
                for (int c = 0; c < 24; ++c) blk_in[c] = raw[c];
            }
            int64_t q24[24];
            quantize_24d_block_to_int64<S_MOD, MODE>(blk_in, e, mant_shift, q24);
            for (int c = 0; c < 24; ++c) {
                int k = k0 + c;
                uint32_t lo4 = 0u, hi4 = 0u, neg = 0u;
                bool fast = true;
                prep_dp4a_mag(q24[c], lo4, hi4, neg, fast);
                #pragma unroll
                for (int r = 0; r < S_MOD; ++r) {
                    A8[(size_t)r * mat_stride + row_base + (size_t)k] =
                        sym_mod_dp4a_parts(q24[c], lo4, hi4, neg, fast, r);
                }
            }
        }
        for (int k = K_eff + tid; k < K_pad; k += blockDim.x) {
            #pragma unroll
            for (int r = 0; r < S_MOD; ++r) {
                A8[(size_t)r * mat_stride + row_base + (size_t)k] = 0;
            }
        }
    }
}

template <int S_MOD, int MODE>
__global__ void split_opB_lattice_kernel(
    const double *__restrict__ B,
    int8_t *__restrict__ B8,
    int32_t *__restrict__ expB,
    int K, int N, int K_eff, int K_pad, int N_pad,
    int ldb, long long int strideB, int transb, int mant_shift) {
    int j = (int)blockIdx.x;
    int b = (int)blockIdx.y;
    int tid = (int)threadIdx.x;
    size_t mat_stride = (size_t)gridDim.y * (size_t)N_pad * (size_t)K_pad;
    size_t col_base = ((size_t)b * (size_t)N_pad + (size_t)j) * (size_t)K_pad;

    if (j >= N) {
        if (tid == 0) expB[(size_t)b * (size_t)N_pad + (size_t)j] = 0;
        for (int k = tid; k < K_pad; k += blockDim.x) {
            for (int r = 0; r < S_MOD; ++r) {
                B8[(size_t)r * mat_stride + col_base + (size_t)k] = 0;
            }
        }
        return;
    }

    const double *Bb = B + (size_t)b * (size_t)strideB;
    int num_blocks = K_eff / 24;

    __shared__ double smax[256];
    __shared__ int s_e_raw;
    __shared__ int s_e;
    __shared__ bool s_nonzero;

    double local_max_raw = 0.0;
    for (int k = tid; k < K; k += blockDim.x) {
        double v = transb ? Bb[(size_t)j + (size_t)k * (size_t)ldb]
                          : Bb[(size_t)k + (size_t)j * (size_t)ldb];
        double av = fabs(v);
        if (av > local_max_raw) local_max_raw = av;
    }
    smax[tid] = local_max_raw;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
        __syncthreads();
    }

    if constexpr (MODE == QUANT_H24_Z24) {
        if (tid == 0) {
            double mu_raw = smax[0];
            int er = 0;
            if (mu_raw > 0.0) {
                frexp(mu_raw, &er);
                s_nonzero = true;
            } else {
                s_nonzero = false;
                s_e = 0;
                expB[(size_t)b * (size_t)N_pad + (size_t)j] = 0;
            }
            s_e_raw = er;
        }
        __syncthreads();

        int e_raw_val = s_e_raw;
        double local_max_rot = 0.0;
        if (s_nonzero) {
            for (int blk = tid; blk < num_blocks; blk += blockDim.x) {
                int k0 = blk * 24;
                double raw_scaled[24], rot[24];
                for (int r = 0; r < 24; ++r) {
                    int k = k0 + r;
                    double rv = (k < K) ? (transb ? Bb[(size_t)j + (size_t)k * (size_t)ldb]
                                                  : Bb[(size_t)k + (size_t)j * (size_t)ldb])
                                        : 0.0;
                    raw_scaled[r] = ldexp(rv, -e_raw_val);
                }
                apply_q24_t(raw_scaled, rot);
                for (int r = 0; r < 24; ++r) {
                    double av = fabs(rot[r]);
                    if (av > local_max_rot) local_max_rot = av;
                }
            }
        }
        smax[tid] = local_max_rot;
        __syncthreads();
        for (int s = 128; s > 0; s >>= 1) {
            if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
            __syncthreads();
        }
        if (tid == 0 && s_nonzero) {
            double mu_rot = smax[0];
            int e_rot = 0;
            if (mu_rot > 0.0) {
                frexp(mu_rot, &e_rot);
                s_e = e_rot;
                expB[(size_t)b * (size_t)N_pad + (size_t)j] = e_raw_val + e_rot;
            } else {
                s_nonzero = false;
                s_e = 0;
                expB[(size_t)b * (size_t)N_pad + (size_t)j] = 0;
            }
        }
        __syncthreads();
    } else {
        if (tid == 0) {
            double mu = smax[0];
            int e = 0;
            if (mu > 0.0) {
                frexp(mu, &e);
                s_nonzero = true;
            } else {
                s_nonzero = false;
            }
            s_e_raw = 0;
            s_e = e;
            expB[(size_t)b * (size_t)N_pad + (size_t)j] = e;
        }
        __syncthreads();
    }

    int e_raw = s_e_raw;
    int e = s_e;
    bool nz = s_nonzero;

    if constexpr (MODE == QUANT_Z24) {
        for (int k = tid; k < K_pad; k += blockDim.x) {
            int64_t q = 0;
            uint32_t lo4 = 0u, hi4 = 0u, neg = 0u;
            bool fast = true;
            if (nz && k < K) {
                double v = transb ? Bb[(size_t)j + (size_t)k * (size_t)ldb]
                                  : Bb[(size_t)k + (size_t)j * (size_t)ldb];
                q = llrint(ldexp(v, mant_shift - e));
                prep_dp4a_mag(q, lo4, hi4, neg, fast);
            }
            #pragma unroll
            for (int r = 0; r < S_MOD; ++r) {
                B8[(size_t)r * mat_stride + col_base + (size_t)k] =
                    (nz && k < K) ? sym_mod_dp4a_parts(q, lo4, hi4, neg, fast, r) : (int8_t)0;
            }
        }
    } else {
        for (int blk = tid; blk < num_blocks; blk += blockDim.x) {
            int k0 = blk * 24;
            if (!nz) {
                for (int c = 0; c < 24; ++c) {
                    int k = k0 + c;
                    #pragma unroll
                    for (int r = 0; r < S_MOD; ++r) {
                        B8[(size_t)r * mat_stride + col_base + (size_t)k] = 0;
                    }
                }
                continue;
            }
            double raw[24], blk_in[24];
            for (int c = 0; c < 24; ++c) {
                int k = k0 + c;
                raw[c] = (k < K) ? (transb ? Bb[(size_t)j + (size_t)k * (size_t)ldb]
                                           : Bb[(size_t)k + (size_t)j * (size_t)ldb])
                                 : 0.0;
            }
            if constexpr (MODE == QUANT_H24_Z24) {
                double raw_scaled[24];
                for (int c = 0; c < 24; ++c) raw_scaled[c] = ldexp(raw[c], -e_raw);
                apply_q24_t(raw_scaled, blk_in);
            } else {
                for (int c = 0; c < 24; ++c) blk_in[c] = raw[c];
            }
            int64_t q24[24];
            quantize_24d_block_to_int64<S_MOD, MODE>(blk_in, e, mant_shift, q24);
            for (int c = 0; c < 24; ++c) {
                int k = k0 + c;
                uint32_t lo4 = 0u, hi4 = 0u, neg = 0u;
                bool fast = true;
                prep_dp4a_mag(q24[c], lo4, hi4, neg, fast);
                #pragma unroll
                for (int r = 0; r < S_MOD; ++r) {
                    B8[(size_t)r * mat_stride + col_base + (size_t)k] =
                        sym_mod_dp4a_parts(q24[c], lo4, hi4, neg, fast, r);
                }
            }
        }
        for (int k = K_eff + tid; k < K_pad; k += blockDim.x) {
            #pragma unroll
            for (int r = 0; r < S_MOD; ++r) {
                B8[(size_t)r * mat_stride + col_base + (size_t)k] = 0;
            }
        }
    }
}

template <int S_MOD>
__global__ void garner_crt_reconstruct_colmajor_kernel(
    const int32_t *__restrict__ C32,
    const int32_t *__restrict__ expA,
    const int32_t *__restrict__ expB,
    double *__restrict__ C,
    int M, int N, int M_pad, int N_pad,
    int ldc, long long int strideC,
    double alpha, double beta, int has_beta,
    int mant_shift, int extra_scale_shift) {
    int i = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int j = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int b = (int)blockIdx.z;
    if (i >= M || j >= N) return;

    size_t mat_stride = (size_t)gridDim.z * (size_t)M_pad * (size_t)N_pad;
    size_t c32_idx = ((size_t)b * (size_t)N_pad + (size_t)j) * (size_t)M_pad + (size_t)i;

    uint32_t v[S_MOD];
    __uint128_t x = 0;
    #pragma unroll
    for (int r = 0; r < S_MOD; ++r) {
        uint32_t mr = c_moduli[r];
        uint32_t mu32 = c_barrett_mu32[r];
        int64_t raw = (int64_t)C32[(size_t)r * mat_stride + c32_idx];
        uint32_t cr = mod_barrett_i64_pos(raw, r);

        uint32_t x_mod = 0u;
        for (int q = 0; q < r; ++q) {
            x_mod += v[q] * c_Pmod[r][q];
        }
        uint32_t xm = (r == 0) ? (x_mod & 255u) : mod_barrett_u32(x_mod, mr, mu32);
        uint32_t diff = (cr >= xm) ? (cr - xm) : (cr + mr - xm);
        uint32_t prod = diff * c_invP[r];
        uint32_t vr = (r == 0) ? (prod & 255u) : mod_barrett_u32(prod, mr, mu32);
        v[r] = vr;
        x += (__uint128_t)vr * c_Pprefix[r];
    }

    __uint128_t m_total = c_Mtotal_by_S[S_MOD];
    __uint128_t m_half  = c_Mhalf_by_S[S_MOD];
    __int128 signed_val = (x > m_half) ? -(__int128)(m_total - x) : (__int128)x;
    int shift = expA[(size_t)b * (size_t)M_pad + (size_t)i] +
                expB[(size_t)b * (size_t)N_pad + (size_t)j] -
                2 * mant_shift - extra_scale_shift;
    double val = alpha * ldexp(int128_to_double(signed_val), shift);

    size_t out_idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
    if (has_beta) {
        C[out_idx] = val + beta * C[out_idx];
    } else {
        C[out_idx] = val;
    }
}

__global__ void scale_beta_real_kernel(
    double *__restrict__ C, int M, int N, int ldc, long long int strideC, double beta) {
    int i = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int j = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int b = (int)blockIdx.z;
    if (i >= M || j >= N) return;
    size_t idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
    C[idx] = (beta == 0.0) ? 0.0 : (beta * C[idx]);
}

inline int mode_shift_adj(QuantMode mode) {
    switch (mode) {
        case QUANT_E8_UNIMOD:    return 2;
        case QUANT_LEECH_UNIMOD: return 3;
        default:                 return 0;
    }
}

template <int S_MOD, int MODE>
inline void launch_split_kernels(
    cudaStream_t stream,
    const double *A, int8_t *d_A8, int32_t *d_expA,
    const double *B, int8_t *d_B8, int32_t *d_expB,
    int M, int N, int K, int M_pad, int N_pad, int K_eff, int K_pad,
    int lda, long long int strideA, int ta,
    int ldb, long long int strideB, int tb,
    int batchCount, int mant_shift) {
    dim3 gridA(M_pad, batchCount, 1);
    dim3 gridB(N_pad, batchCount, 1);
    split_opA_lattice_kernel<S_MOD, MODE><<<gridA, 256, 0, stream>>>(
        A, d_A8, d_expA, M, K, M_pad, K_eff, K_pad, lda, strideA, ta, mant_shift);
    split_opB_lattice_kernel<S_MOD, MODE><<<gridB, 256, 0, stream>>>(
        B, d_B8, d_expB, K, N, K_eff, K_pad, N_pad, ldb, strideB, tb, mant_shift);
}

template <int S_MOD>
inline cublasStatus_t launch_crt_gemm(
    cublasHandle_t handle,
    cudaStream_t stream,
    cublasGemmStridedBatchedExFn real_gemm_ex,
    QuantMode mode,
    int mant_shift,
    cublasOperation_t transa,
    cublasOperation_t transb,
    int M, int N, int K,
    int M_pad, int N_pad, int K_eff, int K_pad,
    double alpha,
    const double *A, int lda, long long int strideA,
    const double *B, int ldb, long long int strideB,
    double beta,
    double *C, int ldc, long long int strideC,
    int batchCount,
    EngineState &st) {
    int ta = (transa != CUBLAS_OP_N) ? 1 : 0;
    int tb = (transb != CUBLAS_OP_N) ? 1 : 0;

    switch (mode) {
        case QUANT_Z24:
            launch_split_kernels<S_MOD, QUANT_Z24>(stream, A, st.d_A8, st.d_expA, B, st.d_B8, st.d_expB,
                                                   M, N, K, M_pad, N_pad, K_eff, K_pad, lda, strideA, ta, ldb, strideB, tb, batchCount, mant_shift);
            break;
        case QUANT_E8_UNIMOD:
            launch_split_kernels<S_MOD, QUANT_E8_UNIMOD>(stream, A, st.d_A8, st.d_expA, B, st.d_B8, st.d_expB,
                                                         M, N, K, M_pad, N_pad, K_eff, K_pad, lda, strideA, ta, ldb, strideB, tb, batchCount, mant_shift);
            break;
        case QUANT_LEECH_UNIMOD:
            launch_split_kernels<S_MOD, QUANT_LEECH_UNIMOD>(stream, A, st.d_A8, st.d_expA, B, st.d_B8, st.d_expB,
                                                            M, N, K, M_pad, N_pad, K_eff, K_pad, lda, strideA, ta, ldb, strideB, tb, batchCount, mant_shift);
            break;
        case QUANT_E8_SUBLAT:
            launch_split_kernels<S_MOD, QUANT_E8_SUBLAT>(stream, A, st.d_A8, st.d_expA, B, st.d_B8, st.d_expB,
                                                         M, N, K, M_pad, N_pad, K_eff, K_pad, lda, strideA, ta, ldb, strideB, tb, batchCount, mant_shift);
            break;
        case QUANT_LEECH_SUBLAT:
            launch_split_kernels<S_MOD, QUANT_LEECH_SUBLAT>(stream, A, st.d_A8, st.d_expA, B, st.d_B8, st.d_expB,
                                                            M, N, K, M_pad, N_pad, K_eff, K_pad, lda, strideA, ta, ldb, strideB, tb, batchCount, mant_shift);
            break;
        case QUANT_H24_Z24:
            launch_split_kernels<S_MOD, QUANT_H24_Z24>(stream, A, st.d_A8, st.d_expA, B, st.d_B8, st.d_expB,
                                                       M, N, K, M_pad, N_pad, K_eff, K_pad, lda, strideA, ta, ldb, strideB, tb, batchCount, mant_shift);
            break;
        default:
            return CUBLAS_STATUS_INVALID_VALUE;
    }

    const int32_t one_i32 = 1;
    const int32_t zero_i32 = 0;
    const long long int strideA8 = (long long int)M_pad * K_pad;
    const long long int strideB8 = (long long int)N_pad * K_pad;
    const long long int strideC32 = (long long int)M_pad * N_pad;

    cublasStatus_t gemm_st = real_gemm_ex(
        handle,
        CUBLAS_OP_T, CUBLAS_OP_N,
        M_pad, N_pad, K_pad,
        &one_i32,
        st.d_A8, CUDA_R_8I, K_pad, strideA8,
        st.d_B8, CUDA_R_8I, K_pad, strideB8,
        &zero_i32,
        st.d_C32, CUDA_R_32I, M_pad, strideC32,
        S_MOD * batchCount,
        CUBLAS_COMPUTE_32I,
        CUBLAS_GEMM_DEFAULT);
    if (gemm_st != CUBLAS_STATUS_SUCCESS) return gemm_st;

    int has_beta = (beta != 0.0) ? 1 : 0;
    int shift_adj = mode_shift_adj(mode);
    dim3 rblock(32, 8, 1);
    dim3 rgrid((M + 31) / 32, (N + 7) / 8, batchCount);
    garner_crt_reconstruct_colmajor_kernel<S_MOD><<<rgrid, rblock, 0, stream>>>(
        st.d_C32, st.d_expA, st.d_expB, C, M, N, M_pad, N_pad, ldc, strideC,
        alpha, beta, has_beta, mant_shift, shift_adj);

    return (cudaGetLastError() == cudaSuccess) ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
}

inline cublasStatus_t run_dgemm_lattice(
    cublasHandle_t handle,
    cublasGemmStridedBatchedExFn real_gemm_ex,
    int num_moduli,
    QuantMode mode,
    int mant_shift,
    cublasOperation_t transa,
    cublasOperation_t transb,
    int M, int N, int K,
    double alpha,
    const double *A, int lda, long long int strideA,
    const double *B, int ldb, long long int strideB,
    double beta,
    double *C, int ldc, long long int strideC,
    int batchCount) {
    if (M <= 0 || N <= 0 || batchCount <= 0) return CUBLAS_STATUS_SUCCESS;
    if (num_moduli != 13 && num_moduli != 15 && num_moduli != 16) return CUBLAS_STATUS_INVALID_VALUE;
    if (mant_shift < 1 || mant_shift > 53) return CUBLAS_STATUS_INVALID_VALUE;

    cudaStream_t stream = nullptr;
    cublasGetStream(handle, &stream);

    if (K <= 0 || alpha == 0.0) {
        dim3 block(32, 8, 1);
        dim3 grid((M + 31) / 32, (N + 7) / 8, batchCount);
        scale_beta_real_kernel<<<grid, block, 0, stream>>>(C, M, N, ldc, strideC, beta);
        return (cudaGetLastError() == cudaSuccess) ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
    }

    int S = num_moduli;
    int M_pad = (M + 15) & ~15;
    int N_pad = (N + 15) & ~15;
    int K_eff = ((K + 23) / 24) * 24;
    int K_pad = ((K + 47) / 48) * 48;

    EngineState &st = get_state();
    pthread_mutex_lock(&st.mu);
    ensure_constants_inited();

    size_t need_A8   = (size_t)S * (size_t)batchCount * (size_t)M_pad * (size_t)K_pad;
    size_t need_B8   = (size_t)S * (size_t)batchCount * (size_t)N_pad * (size_t)K_pad;
    size_t need_C32  = (size_t)S * (size_t)batchCount * (size_t)M_pad * (size_t)N_pad;
    size_t need_expA = (size_t)batchCount * (size_t)M_pad;
    size_t need_expB = (size_t)batchCount * (size_t)N_pad;

    if (ensure_buf(&st.d_A8, &st.cap_A8, need_A8) != cudaSuccess ||
        ensure_buf(&st.d_B8, &st.cap_B8, need_B8) != cudaSuccess ||
        ensure_buf(&st.d_C32, &st.cap_C32, need_C32) != cudaSuccess ||
        ensure_buf(&st.d_expA, &st.cap_expA, need_expA) != cudaSuccess ||
        ensure_buf(&st.d_expB, &st.cap_expB, need_expB) != cudaSuccess) {
        pthread_mutex_unlock(&st.mu);
        return CUBLAS_STATUS_ALLOC_FAILED;
    }

    cublasStatus_t status = CUBLAS_STATUS_INVALID_VALUE;
    switch (S) {
        case 13:
            status = launch_crt_gemm<13>(
                handle, stream, real_gemm_ex, mode, mant_shift,
                transa, transb, M, N, K, M_pad, N_pad, K_eff, K_pad,
                alpha, A, lda, strideA, B, ldb, strideB, beta, C, ldc, strideC, batchCount, st);
            break;
        case 15:
            status = launch_crt_gemm<15>(
                handle, stream, real_gemm_ex, mode, mant_shift,
                transa, transb, M, N, K, M_pad, N_pad, K_eff, K_pad,
                alpha, A, lda, strideA, B, ldb, strideB, beta, C, ldc, strideC, batchCount, st);
            break;
        case 16:
            status = launch_crt_gemm<16>(
                handle, stream, real_gemm_ex, mode, mant_shift,
                transa, transb, M, N, K, M_pad, N_pad, K_eff, K_pad,
                alpha, A, lda, strideA, B, ldb, strideB, beta, C, ldc, strideC, batchCount, st);
            break;
    }

    pthread_mutex_unlock(&st.mu);
    return status;
}

} /* namespace ozaki2_lattice */

#endif /* OZAKI2_LATTICE_QUANTIZER_24D_CUH */
