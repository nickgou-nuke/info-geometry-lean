using Test
using LinearAlgebra

include(joinpath(@__DIR__, "EightArchetypes.jl"))
using .EightArchetypes

@testset "Eight Archetypes Validation Suite" begin

    # ==========================================================================
    # Archetype 1: Punctured Celestial Spheres
    # ==========================================================================
    @testset "A1: Punctured Celestial Spheres" begin
        # Exact rational stereographic round-trip and sphere normalization
        for (u, v) in ((Rational{BigInt}(0, 1), Rational{BigInt}(1, 1)),
                       (Rational{BigInt}(3, 4), Rational{BigInt}(-5, 7)),
                       (Rational{BigInt}(1, 2), Rational{BigInt}(1, 3)))
            n = celestial_direction(u, v)
            @test sum(x -> x^2, n) == 1
            @test n != INFINITY_PUNCTURE
            @test chart_inverse(n) == (u, v)

            X = celestial_lift(u, v)
            @test X[1] > 0
            @test interval_sq(X) == 0
            a, (u_rec, v_rec) = future_null_chart_params(X)
            @test a == 1
            @test (u_rec, v_rec) == (u, v)
        end

        # Marked punctures
        @test celestial_direction(0 // 1, 0 // 1) == ZERO_PUNCTURE
        @test celestial_direction(1 // 1, 0 // 1) == ONE_PUNCTURE

        # Future null vector scaling uniqueness: X = a * celestial_lift(u, v)
        u0, v0, a0 = Rational{BigInt}(2, 5), Rational{BigInt}(-7, 3), Rational{BigInt}(11, 4)
        X_scaled = a0 .* celestial_lift(u0, v0)
        @test interval_sq(X_scaled) == 0
        @test future_null_chart_params(X_scaled) == (a0, (u0, v0))

        # S3 action on punctured affine chart C \ {0, 1}
        for z in (Rational{BigInt}(2, 3), Rational{BigInt}(-5, 2), 1.3 + 0.7im)
            @test s3_exchange(s3_exchange(z)) ≈ z
            @test s3_inversion(s3_inversion(z)) ≈ z
            # Braid relation: exchange(inversion(exchange(z))) == inversion(exchange(inversion(z)))
            @test s3_exchange(s3_inversion(s3_exchange(z))) ≈
                  s3_inversion(s3_exchange(s3_inversion(z)))
            # Cycle cubed = id
            c1 = s3_exchange(s3_inversion(s3_exchange(s3_inversion(s3_exchange(s3_inversion(z))))))
            @test c1 ≈ z
        end

        # ConfN 3 embedding and ConfN 4 cross-ratio
        z_exact = Rational{BigInt}(3, 7)
        c3 = punctured_to_conf3(z_exact)
        @test c3 == Rational{BigInt}[0, 1, z_exact]
        # crossRatio convention: ((a - b)*(c - d)) / ((a - c)*(b - d))
        # On [0, 1, z, ∞] -> limit is (0-1)/(0-z) / ...; on [0, z, 1, 2] test exact rational identity
        c4 = Rational{BigInt}[0, z_exact, 1, 5]
        cr = cross_ratio_4(c4)
        @test cr == ((c4[1] - c4[2]) * (c4[3] - c4[4])) // ((c4[1] - c4[3]) * (c4[2] - c4[4]))

        # Falsification / negative tests for A1
        @test_throws DomainError chart_inverse(INFINITY_PUNCTURE)
        @test_throws DomainError future_null_chart_params(Rational{BigInt}[3, 0, 0, 3])
        @test_throws DomainError s3_exchange(0 // 1)
        @test_throws DomainError s3_exchange(1 // 1)
        @test_throws DomainError s3_inversion(0 // 1)
        @test_throws DomainError s3_inversion(1 // 1)
        @test_throws DomainError punctured_to_conf3(0 // 1)
        @test_throws DomainError punctured_to_conf3(1 // 1)
        @test_throws DomainError cross_ratio_4(Rational{BigInt}[1, 2, 1, 4])
    end

    # ==========================================================================
    # Archetype 2: de Rham Cohomology
    # ==========================================================================
    @testset "A2: de Rham Cohomology & Arnold Relations" begin
        # Laurent polynomial exact de Rham decomposition
        f = LaurentPoly{Rational{BigInt}}(
            -3 => Rational{BigInt}(5, 2),
            -1 => Rational{BigInt}(-7, 1),
            0  => Rational{BigInt}(11, 3),
            2  => Rational{BigInt}(4, 5),
            4  => Rational{BigInt}(-3, 1),
        )
        const_part, exact_part = laurent_decomposition(f)
        @test const_part + exact_part == f
        @test laurent_const_coeff(const_part) == Rational{BigInt}(11, 3)
        @test laurent_const_coeff(laurent_diff(f)) == 0

        # Kernel of T∂_T is constants; T -> T^-1 pullback induces -id on H^1
        c_only = LaurentPoly{Rational{BigInt}}(0 => Rational{BigInt}(9, 4))
        @test laurent_diff(c_only) == LaurentPoly{Rational{BigInt}}()
        @test laurent_const_coeff(laurent_h1_pullback(f)) == -laurent_const_coeff(f)
        @test laurent_inversion(laurent_inversion(f)) == f
        @test laurent_h1_pullback(laurent_h1_pullback(f)) == f

        # Winding class residue period match: (n * 2πi) / (2πi) = n
        for n in (-3, -1, 0, 1, 2, 5)
            dlog_n = LaurentPoly{ComplexF64}(0 => ComplexF64(n))
            period = (2 * pi * im) * n
            @test laurent_const_coeff(dlog_n) ≈ period / (2 * pi * im)
        end

        # Orlik-Solomon / Arnold relation on ConfN K n for n = 3, 4, 5 (exact Rational{BigInt})
        z5 = Rational{BigInt}[2 // 1, -3 // 2, 5 // 3, 7 // 1, -1 // 4]
        v = Rational{BigInt}[1, -2, 3, 5, -7]
        w = Rational{BigInt}[4, 1, -6, 2, 9]

        # Symmetry of logarithmic edge form: (v_j - v_i)/(z_j - z_i) == (v_i - v_j)/(z_i - z_j)
        for i in 1:5, j in 1:5
            i == j && continue
            @test edge_form_n(z5, j, i)(v) == edge_form_n(z5, i, j)(v)
        end

        # Arnold 3-term syzygy for every distinct triple (i, j, k) in ConfN ℚ 5
        for i in 1:5, j in 1:5, k in 1:5
            (i != j && j != k && i != k) || continue
            ω_ij = edge_form_n(z5, i, j)
            ω_jk = edge_form_n(z5, j, k)
            ω_ki = edge_form_n(z5, k, i)
            arnold_sum = wedge_2form(ω_ij, ω_jk)(v, w) +
                         wedge_2form(ω_jk, ω_ki)(v, w) +
                         wedge_2form(ω_ki, ω_ij)(v, w)
            @test arnold_sum == 0
        end

        # Falsification / negative test: coincident punctures break edge_form_n
        z_bad = Rational{BigInt}[1, 3, 1, 4]
        @test_throws DomainError edge_form_n(z_bad, 1, 3)
    end

    # ==========================================================================
    # Archetype 3: Log Monodromy
    # ==========================================================================
    @testset "A3: Universal Cover & Hadjiivanov Log Monodromy" begin
        z0 = -1.7 + 2.3im  # off positive real axis to test branch-cut robustness
        period = 2 * pi * im
        windings = (-3, -1, 0, 1, 2, 5)

        # Universal cover sheet shifts match unipotent monodromy (0,1) entry
        for k in (-2, 0, 3), n in windings
            jump = u_log(z0, k + n) - u_log(z0, k)
            M_n = unipotent_monodromy(period, n)
            @test jump ≈ ComplexF64(n) * period
            @test M_n[1, 2] ≈ jump
            @test M_n * unipotent_monodromy(period, -n) ≈ Matrix{ComplexF64}(I, 2, 2)
        end

        # Deck transformations
        @test u_log(deck_up(z0, 2)...) - u_log(z0, 2) ≈ period
        @test u_log(deck_down(z0, 2)...) - u_log(z0, 2) ≈ -period

        # Nilpotency of Jordan shear N
        N = jordan_nilpotent(Rational{BigInt})
        @test N * N == zeros(Rational{BigInt}, 2, 2)

        # Exact integer group homomorphism for unipotent_monodromy over Rational{BigInt}
        p_exact = Rational{BigInt}(7, 3)
        for m in windings, n in windings
            @test unipotent_monodromy(p_exact, m) * unipotent_monodromy(p_exact, n) ==
                  unipotent_monodromy(p_exact, m + n)
        end

        # Hadjiivanov Z-monodromy for negative, zero, positive winding numbers
        h_val = 0.37 - 0.19im
        M1 = hadjiivanov_monodromy(h_val)
        for n in windings
            Mn = hadjiivanov_monodromy_z(h_val, n)
            # Compare against matrix power M1^n (with inv(M1)^(-n) for n < 0)
            M_pow = n >= 0 ? M1^n : inv(M1)^(-n)
            @test Mn ≈ M_pow
            @test Mn[1, 1] ≈ lcft_phase_z(h_val, n)
            @test Mn[2, 2] ≈ lcft_phase_z(h_val, n)
            @test Mn[1, 2] ≈ lcft_phase_z(h_val, n) * (n * LOG_SHEAR_BASE)
            @test isapprox(Mn[2, 1], 0.0; atol=1e-14)
        end
        for m in (-3, -1, 2), n in (-1, 0, 5)
            @test hadjiivanov_monodromy_z(h_val, m) * hadjiivanov_monodromy_z(h_val, n) ≈
                  hadjiivanov_monodromy_z(h_val, m + n)
        end

        # Noncommutativity witness for 2x2 matrices
        U = unipotent_shear(1.0)
        L = Matrix{Float64}(I, 2, 2) + lower_jordan_nilpotent(Float64)
        @test U * L != L * U

        # Falsification test: u_log undefined at 0
        @test_throws DomainError u_log(0.0 + 0.0im, 1)
    end

    # ==========================================================================
    # Archetype 4: Holography ("a sphere with the stars")
    # ==========================================================================
    @testset "A4: Holography & Twistor Star-Sky Incidence" begin
        # Null-separated exact rational 2x2 matrices: det(x - y) == 0 => nonzero shared twistor
        x_null = Rational{BigInt}[3 1; 2 5]
        diff_rank1 = Rational{BigInt}[2 4; 1 2]  # det == 0, nonzero
        y_null = x_null - diff_rank1
        @test det(x_null - y_null) == 0
        w_shared = shared_twistor_witness(x_null, y_null)
        @test !isnothing(w_shared)
        omega, pi_vec = w_shared
        @test any(!iszero, vcat(omega, pi_vec))
        @test in_incidence_space(x_null, omega, pi_vec)
        @test in_incidence_space(y_null, omega, pi_vec)

        # Basis stars [1, 0] and [0, 1] uniquely determine bulk matrix x
        e1 = Rational{BigInt}[1, 0]
        e2 = Rational{BigInt}[0, 1]
        col1, _ = incidence_lift(x_null, e1)
        col2, _ = incidence_lift(x_null, e2)
        @test hcat(col1, col2) == x_null

        # Isometric holographic tensor-network encoding (4x2 isometry W: W'*W = I_2)
        # Rational orthogonal columns scaled to exact isometry over ℚ:
        # col1 = [1, 1, 1, 1]/2, col2 = [1, -1, 1, -1]/2
        W = Rational{BigInt}[1 1; 1 -1; 1 1; 1 -1] .// 2
        W_adj = transpose(W)
        @test W_adj * W == Matrix{Rational{BigInt}}(I, 2, 2)
        P_code = code_projector(W, W_adj)
        @test P_code * P_code == P_code
        @test P_code * (Matrix{Rational{BigInt}}(I, 4, 4) - P_code) == zeros(Rational{BigInt}, 4, 4)

        O_a = Rational{BigInt}[2 -3; 5 7]
        O_b = Rational{BigInt}[-1 4; 2 3]
        @test holographic_pullback(W, W_adj, holographic_encode(W, W_adj, O_a)) == O_a
        @test holographic_encode(W, W_adj, O_a * O_b) ==
              holographic_encode(W, W_adj, O_a) * holographic_encode(W, W_adj, O_b)
        @test idempotency_defect(holographic_encode(W, W_adj, O_a)) ==
              holographic_encode(W, W_adj, idempotency_defect(O_a))

        # Falsification / negative test: non-null-separated matrices det(x - y) != 0
        y_nonnull = Rational{BigInt}[1 0; 0 1]
        @test det(x_null - y_nonnull) != 0
        @test shared_twistor_witness(x_null, y_nonnull) === nothing
    end

    # ==========================================================================
    # Archetype 5: The Two Sheets
    # ==========================================================================
    @testset "A5: Two Sheets & Branched Double Cover" begin
        J = fundamental_symmetry(Rational{BigInt})
        Sigma = sheet_parity(Rational{BigInt})
        PL, PR = cl11_projectors(J, Sigma)

        @test PL * PL == PL
        @test PR * PR == PR
        @test PL + PR == Matrix{Rational{BigInt}}(I, 2, 2)
        @test PL * PR == zeros(Rational{BigInt}, 2, 2)
        @test PR * PL == zeros(Rational{BigInt}, 2, 2)
        @test krein_swap(J, PL) == PR
        @test krein_swap(J, PR) == PL

        X = Rational{BigInt}[3 5; -2 7]
        @test krein_swap(J, peirce_soul_lr(PL, X)) == peirce_soul_rl(PL, krein_swap(J, X))
        @test krein_swap(J, peirce_body(PL, X)) == peirce_body(PL, krein_swap(J, X))

        # Branched double cover (u, v) = (z*w, (1-z)*(1-w))
        z = Rational{BigInt}(3, 5)
        w = Rational{BigInt}(-4, 7)
        u, v = cross_ratios_double_cover(z, w)
        @test cross_ratios_double_cover(w, z) == (u, v)
        @test reconstruction_poly_eval(u, v, z) == 0
        @test reconstruction_poly_eval(u, v, w) == 0
        @test double_cover_discriminant(z, w) == (z - w)^2
        @test double_cover_discriminant(z, w) != 0

        # Ramification locus z == w
        @test double_cover_discriminant(z, z) == 0

        # Falsification test: commuting involutions fail Cl(1,1) projector check
        @test_throws ArgumentError cl11_projectors(Sigma, Sigma)
    end

    # ==========================================================================
    # Archetype 6: DeWitt-Pierce Split
    # ==========================================================================
    @testset "A6: DeWitt-Pierce Split, Oblique Idempotents & Supertrace" begin
        I2 = Matrix{Rational{BigInt}}(I, 2, 2)
        PL = Rational{BigInt}[1 0; 0 0]
        X = Rational{BigInt}[3 5; -7 2]
        Y = Rational{BigInt}[-4 9; 6 1]

        # Basic DeWitt split & superalgebra laws
        B = peirce_body(PL, X)
        F = peirce_soul(PL, X)
        @test B + F == X
        @test peirce_body(PL, B) == B
        @test peirce_soul(PL, F) == F
        @test peirce_body(PL, F) == zeros(Rational{BigInt}, 2, 2)
        @test peirce_soul(PL, B) == zeros(Rational{BigInt}, 2, 2)
        @test peirce_body(PL, F * F) == F * F

        G = peirce_grading_G(PL)
        @test G * B * G == B
        @test G * F * G == -F

        # Noncommutativity between body and soul
        @test peirce_body(PL, X) * peirce_soul(PL, Y) !=
              peirce_soul(PL, Y) * peirce_body(PL, X)

        # Pinching defect law: body(δ(X)) - δ(body(X)) = soul(X)^2 = genV(P, X, X)
        @test peirce_body(PL, idempotency_defect(X)) - idempotency_defect(B) == F * F
        @test F * F == gen_v(PL, X, X)

        # Rotated oblique idempotent P' = U * PL * inv(U) in M_2(ℚ)
        U = Rational{BigInt}[1 2; 1 3]  # det = 1
        U_inv = Rational{BigInt}[3 -2; -1 1]
        @test U * U_inv == I2
        P_oblique = U * PL * U_inv
        @test P_oblique * P_oblique == P_oblique
        @test P_oblique != PL  # genuinely rotated oblique idempotent

        # Nonzero pinching defect on oblique idempotent P'
        B_p = peirce_body(PL, P_oblique)
        F_p = peirce_soul(PL, P_oblique)
        @test idempotency_defect(P_oblique) == zeros(Rational{BigInt}, 2, 2)
        @test idempotency_defect(B_p) == -(F_p * F_p)
        @test idempotency_defect(B_p) != zeros(Rational{BigInt}, 2, 2)

        # Also test 3x3 rotated oblique idempotent in M_3(ℚ) (non-diagonal rank-2 projector)
        I3 = Matrix{Rational{BigInt}}(I, 3, 3)
        P3_diag = Rational{BigInt}[1 0 0; 0 1 0; 0 0 0]
        U3 = Rational{BigInt}[1 1 0; 0 1 1; 1 0 2]  # det = 3
        U3_inv = Rational{BigInt}[2 -2 1; 1 2 -1; -1 1 1] .// 3
        @test U3 * U3_inv == I3
        P3_oblique = U3 * P3_diag * U3_inv
        @test P3_oblique * P3_oblique == P3_oblique
        B3_p = peirce_body(P3_diag, P3_oblique)
        F3_p = peirce_soul(P3_diag, P3_oblique)
        @test idempotency_defect(B3_p) == -(F3_p * F3_p)
        @test idempotency_defect(B3_p) != zeros(Rational{BigInt}, 3, 3)

        # Koszul supertrace vanishing across all 4 homogeneous parity sectors
        E_1 = peirce_body(PL, X)
        E_2 = peirce_body(PL, Y)
        O_1 = peirce_soul(PL, X)
        O_2 = peirce_soul(PL, Y)
        @test super_trace(super_bracket(:even, :even, E_1, E_2)) == 0
        @test super_trace(super_bracket(:even, :odd,  E_1, O_2)) == 0
        @test super_trace(super_bracket(:odd,  :even, O_1, E_2)) == 0
        @test super_trace(super_bracket(:odd,  :odd,  O_1, O_2)) == 0

        # Super-LU Berezinian factorization and exp(STr) bridge
        M = Rational{BigInt}[5 3; -2 7]
        invD = 1 // M[2, 2]
        L, H, R = super_lu_factors(M, invD)
        @test L * H * R == M
        @test berezinian(M, invD) == berezinian(L, 1 // 1) * berezinian(H, invD) * berezinian(R, 1 // 1)

        a_real, d_real = 1.25, -0.75
        M_exp = [exp(a_real) 0.0; 0.0 exp(d_real)]
        M_log = [a_real 0.0; 0.0 d_real]
        @test berezinian(M_exp, exp(-d_real)) ≈ exp(super_trace(M_log))
    end

    # ==========================================================================
    # Archetype 7: Projective Encoding of the Nucleus
    # ==========================================================================
    @testset "A7: Split Octonion & Projective Associative Nucleus" begin
        U1 = oct_U1(Rational{BigInt})
        U2 = oct_U2(Rational{BigInt})
        U3 = oct_U3(Rational{BigInt})
        e1 = oct_e1(Rational{BigInt})
        e2 = oct_e2(Rational{BigInt})
        K0 = para_symplectic_k0(Rational{BigInt})
        one_oct = oct_one(Rational{BigInt})
        zero_oct = oct_zero(Rational{BigInt})

        # Non-commutativity and non-associativity
        @test oct_mul(U1, U2) != oct_mul(U2, U1)
        @test associator(U1, U2, U3) == -K0
        @test associator(U1, U2, U3) != zero_oct

        # General Günaydin-Gürsey 3-quark identities
        cv1 = ColorVec3(Rational{BigInt}(1), Rational{BigInt}(2), Rational{BigInt}(-1))
        cv2 = ColorVec3(Rational{BigInt}(3), Rational{BigInt}(0), Rational{BigInt}(2))
        cv3 = ColorVec3(Rational{BigInt}(-2), Rational{BigInt}(5), Rational{BigInt}(1))
        d = det3(cv1, cv2, cv3)
        @test oct_mul(oct_mul(oct_quark(cv1), oct_quark(cv2)), oct_quark(cv3)) == d * e2
        @test oct_mul(oct_quark(cv1), oct_mul(oct_quark(cv2), oct_quark(cv3))) == d * e1
        @test associator(oct_quark(cv1), oct_quark(cv2), oct_quark(cv3)) == (-d) * K0
        @test symm_triple(oct_quark(cv1), oct_quark(cv2), oct_quark(cv3)) == d * one_oct

        # Positive nucleus tests: scalar multiples c * 1
        for c in (Rational{BigInt}(0, 1), Rational{BigInt}(1, 1), Rational{BigInt}(-7, 4))
            sc = c * one_oct
            @test in_nucleus_witness(sc)
        end

        # Projective ray uniqueness of the nucleus: any two nonzero scalars represent [1]
        s1 = Rational{BigInt}(3, 5) * one_oct
        s2 = Rational{BigInt}(-11, 7) * one_oct
        @test projective_ray_eq(s1, one_oct)
        @test projective_ray_eq(s1, s2)
        @test !projective_ray_eq(s1, K0)

        # Falsification / negative tests: non-singlet octonions have nonzero associator
        non_singlet_diagonal = SplitOctonion(
            Rational{BigInt}(2, 1),
            ColorVec3(Rational{BigInt}(0), Rational{BigInt}(0), Rational{BigInt}(0)),
            ColorVec3(Rational{BigInt}(0), Rational{BigInt}(0), Rational{BigInt}(0)),
            Rational{BigInt}(5, 1),
        )
        @test !in_nucleus_witness(e1)
        @test !in_nucleus_witness(e2)
        @test !in_nucleus_witness(K0)
        @test !in_nucleus_witness(U1)
        @test !in_nucleus_witness(non_singlet_diagonal)
        @test associator(e1, U1, U2) != zero_oct || associator(U1, U2, e1) != zero_oct
    end

    # ==========================================================================
    # Archetype 8: Contextual Meaning
    # ==========================================================================
    @testset "A8: Contextual Company & Yoneda Meaning" begin
        # Diagonal vs Full M_2(ℚ) company
        X = Rational{BigInt}[3 5; -7 2]
        Y = Rational{BigInt}[3 0; 0 2]  # same body, zero soul!
        @test X != Y

        # Falsification test: diagonal company FAILS to distinguish matrices differing in soul!
        @test diag_company_profile(X) == diag_company_profile(Y)
        @test !diag_company_separates(X, Y)

        # Full M_2(ℚ) company IS proper and separates all distinct matrices
        @test full_company_separates(X, Y)
        Z_soul = Rational{BigInt}[0 -4; 9 0]  # pure soul matrix
        @test diag_company_profile(Z_soul) == Rational{BigInt}[0, 0]
        @test full_company_separates(Z_soul, zeros(Rational{BigInt}, 2, 2))

        # Finite Category Yoneda Lemma: objects 1 -> 2 <- 3 with 1 <-> 3 non-iso, plus iso pair (1, 4)
        # Objects: 1, 2, 3 (with f: 1->2, g: 2->3, gf: 1->3, and iso u: 1<->3? Let's make 1≅3, 2 distinct!)
        # Category C: 3 objects: 1 ≅ 2 via u:1->2, v:2->1 (v∘u=id1, u∘v=id2), plus h: 1->3, h∘v: 2->3.
        homs = Dict{Tuple{Int, Int}, Vector{Symbol}}(
            (1, 1) => [:id1],
            (2, 2) => [:id2],
            (3, 3) => [:id3],
            (1, 2) => [:u],
            (2, 1) => [:v],
            (1, 3) => [:h],
            (2, 3) => [:hv],
        )
        id_of = Dict(1 => :id1, 2 => :id2, 3 => :id3)
        comp = Dict{Tuple{Symbol, Symbol}, Symbol}(
            (:id1, :id1) => :id1, (:id2, :id2) => :id2, (:id3, :id3) => :id3,
            (:id2, :u) => :u, (:u, :id1) => :u,
            (:id1, :v) => :v, (:v, :id2) => :v,
            (:v, :u) => :id1, (:u, :v) => :id2,
            (:id3, :h) => :h, (:h, :id1) => :h,
            (:id3, :hv) => :hv, (:hv, :id2) => :hv,
            (:h, :v) => :hv, (:hv, :u) => :h,
        )
        C = FiniteCategory(3, homs, id_of, comp)

        for x in 1:3, y in 1:3
            res = finite_cat_yoneda_hom_bijection(C, x, y)
            @test res.bijective
            @test res.hom_count == res.nat_trans_count

            iso_res = yoneda_isomorphic_check(C, x, y)
            @test iso_res.equivalent
        end
        @test yoneda_isomorphic_check(C, 1, 2).obj_iso == true
        @test yoneda_isomorphic_check(C, 1, 3).obj_iso == false
        @test yoneda_isomorphic_check(C, 2, 3).obj_iso == false
    end

    # ==========================================================================
    # Gate 2 Regression & Boundary Edge Cases
    # ==========================================================================
    @testset "Gate 2 Regression & Boundary Edge Cases" begin
        # A1: Extreme/negative/fractional stereographic round-trips & S3 on ConfN Q 4
        for (u, v) in (
            (Rational{BigInt}(-10^6, 1), Rational{BigInt}(10^6, 3)),
            (Rational{BigInt}(1, 10^6), Rational{BigInt}(-1, 10^6)),
            (Rational{BigInt}(-7, 13), Rational{BigInt}(-19, 23)),
        )
            n = celestial_direction(u, v)
            @test sum(x -> x^2, n) == 1
            @test chart_inverse(n) == (u, v)
            X = celestial_lift(u, v)
            @test interval_sq(X) == 0
            @test future_null_chart_params(X) == (1 // 1, (u, v))
        end

        z4 = Rational{BigInt}[-7 // 5, 3 // 11, 19 // 4, -2 // 9]
        s24(v) = [v[1], v[4], v[3], v[2]]
        s23(v) = [v[1], v[3], v[2], v[4]]
        cr4 = cross_ratio_4(z4)
        @test cross_ratio_4(s24(z4)) == s3_exchange(cr4)
        @test cross_ratio_4(s23(z4)) == s3_inversion(cr4)
        @test cross_ratio_4(s24(s23(s24(z4)))) == cross_ratio_4(s23(s24(s23(z4))))
        @test cross_ratio_4(s24(s23(s24(s23(s24(s23(z4))))))) == cr4

        # A2: ConfN Q 6 and ConfN C 5 Arnold relation + Laurent exact pullback & empty poly
        z6 = Rational{BigInt}[-5 // 2, -1 // 3, 2 // 7, 3 // 2, 11 // 5, 9 // 1]
        v6 = Rational{BigInt}[3, -1, 5, -7, 2, 11]
        w6 = Rational{BigInt}[-4, 6, 1, 3, -9, 2]
        for i in 1:6, j in 1:6, k in 1:6
            (i != j && j != k && i != k) || continue
            ω_ij = edge_form_n(z6, i, j)
            ω_jk = edge_form_n(z6, j, k)
            ω_ki = edge_form_n(z6, k, i)
            @test wedge_2form(ω_ij, ω_jk)(v6, w6) +
                  wedge_2form(ω_jk, ω_ki)(v6, w6) +
                  wedge_2form(ω_ki, ω_ij)(v6, w6) == 0
        end

        z5c = ComplexF64[-1.2 + 0.5im, 0.3 - 1.4im, 2.1 + 0.9im, -0.4 - 0.2im, 1.7 + 2.2im]
        v5c = ComplexF64[1 + 2im, -3 + 0.5im, 0.4 - 1.1im, 2.2 + 0im, -1 - 3im]
        w5c = ComplexF64[-0.5 + 1.5im, 2 - 2im, 1.3 + 0.7im, -1.8 + 0.4im, 3.1 - 0.9im]
        for i in 1:5, j in 1:5, k in 1:5
            (i != j && j != k && i != k) || continue
            ω_ij = edge_form_n(z5c, i, j)
            ω_jk = edge_form_n(z5c, j, k)
            ω_ki = edge_form_n(z5c, k, i)
            @test isapprox(
                wedge_2form(ω_ij, ω_jk)(v5c, w5c) +
                wedge_2form(ω_jk, ω_ki)(v5c, w5c) +
                wedge_2form(ω_ki, ω_ij)(v5c, w5c),
                0.0 + 0.0im;
                atol=1e-11,
            )
        end

        f_mixed = LaurentPoly{Rational{BigInt}}(
            -5 => Rational{BigInt}(3, 7),
            -1 => Rational{BigInt}(-2, 3),
            0 => Rational{BigInt}(5, 4),
            4 => Rational{BigInt}(-7, 2),
        )
        @test laurent_h1_pullback(laurent_diff(f_mixed)) == laurent_diff(laurent_inversion(f_mixed))
        f_empty = LaurentPoly{Rational{BigInt}}()
        @test laurent_decomposition(f_empty) == (f_empty, f_empty)

        # A3: Large integer windings for unipotent_monodromy and Hadjiivanov Z-group law
        p_big = Rational{BigInt}(17, 23)
        for m in (-10^9, -42, 0, 42, 10^9), n in (-10^9, -17, 0, 17, 10^9)
            @test unipotent_monodromy(p_big, m) * unipotent_monodromy(p_big, n) ==
                  unipotent_monodromy(p_big, m + n)
        end
        for m in (-10000, -17, 0, 17, 10000), n in (-10000, -17, 0, 17, 10000)
            @test isapprox(
                hadjiivanov_monodromy_z(0.25 + 0.0im, m) * hadjiivanov_monodromy_z(0.25 + 0.0im, n),
                hadjiivanov_monodromy_z(0.25 + 0.0im, m + n);
                rtol=1e-9, atol=1e-9,
            )
        end

        # A4: Rank-0 & col1-zero singular shared_twistor_witness, plus 3x2 rational isometry
        X_base = Rational{BigInt}[3 -2; 5 7]
        w_rank0 = shared_twistor_witness(X_base, X_base)
        @test !isnothing(w_rank0) && in_incidence_space(X_base, w_rank0[1], w_rank0[2])

        Y_col1zero = X_base - Rational{BigInt}[0 3; 0 6]
        w_col1zero = shared_twistor_witness(X_base, Y_col1zero)
        @test !isnothing(w_col1zero)
        @test any(!iszero, w_col1zero[2])
        @test in_incidence_space(X_base, w_col1zero[1], w_col1zero[2])
        @test in_incidence_space(Y_col1zero, w_col1zero[1], w_col1zero[2])

        W32 = Rational{BigInt}[1 2; 2 -2; 2 1] .// 3
        W32_adj = transpose(W32)
        @test W32_adj * W32 == Matrix{Rational{BigInt}}(I, 2, 2)
        A2 = Rational{BigInt}[3 -4; 7 2]
        B2 = Rational{BigInt}[-5 1; 6 8]
        @test holographic_pullback(W32, W32_adj, holographic_encode(W32, W32_adj, A2)) == A2
        @test holographic_encode(W32, W32_adj, A2 * B2) ==
              holographic_encode(W32, W32_adj, A2) * holographic_encode(W32, W32_adj, B2)

        # A5-A6: Oblique M_4(Q) Cl(1,1) split, defect, and supertrace
        I2 = Matrix{Rational{BigInt}}(I, 2, 2)
        Z2 = zeros(Rational{BigInt}, 2, 2)
        J4_0 = [Z2 I2; I2 Z2]
        S4_0 = [I2 Z2; Z2 -I2]
        U4 = Rational{BigInt}[1 2 0 1; 0 1 1 0; 1 0 2 1; 0 1 0 2]
        U4_inv = inv(U4)
        J4 = U4 * J4_0 * U4_inv
        S4 = U4 * S4_0 * U4_inv
        PL4, PR4 = cl11_projectors(J4, S4)
        @test PL4 != transpose(PL4)
        @test krein_swap(J4, PL4) == PR4

        V4 = Rational{BigInt}[1 1 2 0; 0 1 1 1; 1 0 1 2; 2 1 0 1]
        P4_ob = V4 * [I2 Z2; Z2 Z2] * inv(V4)
        @test P4_ob * P4_ob == P4_ob
        B4_ob = peirce_body(PL4, P4_ob)
        F4_ob = peirce_soul(PL4, P4_ob)
        @test idempotency_defect(B4_ob) == -(F4_ob * F4_ob)

        P4_std = [I2 Z2; Z2 Z2]
        X4 = Rational{BigInt}[1 -2 3 4; 5 0 -1 2; -3 7 2 -5; 4 1 -2 6]
        Y4 = Rational{BigInt}[2 3 -1 0; -4 5 2 1; 1 -3 4 -2; 0 2 5 -1]
        E4_1, E4_2 = peirce_body(P4_std, X4), peirce_body(P4_std, Y4)
        O4_1, O4_2 = peirce_soul(P4_std, X4), peirce_soul(P4_std, Y4)
        @test super_trace(super_bracket(:even, :even, E4_1, E4_2)) == 0
        @test super_trace(super_bracket(:even, :odd, E4_1, O4_2)) == 0
        @test super_trace(super_bracket(:odd, :even, O4_1, E4_2)) == 0
        @test super_trace(super_bracket(:odd, :odd, O4_1, O4_2)) == 0

        # A7: Exhaustive 512-triple probe on {1, e1, U1, U2, U3, V1, V2, V3}
        T_oct = Rational{BigInt}
        V1 = oct_antiquark(ColorVec3(one(T_oct), zero(T_oct), zero(T_oct)))
        V2 = oct_antiquark(ColorVec3(zero(T_oct), one(T_oct), zero(T_oct)))
        V3 = oct_antiquark(ColorVec3(zero(T_oct), zero(T_oct), one(T_oct)))
        basis_1 = [oct_one(T_oct), oct_e1(T_oct), oct_U1(T_oct), oct_U2(T_oct), oct_U3(T_oct), V1, V2, V3]
        z_oct = oct_zero(T_oct)
        zero_assoc_flags = [
            all(associator(X, Y, Z) == z_oct && associator(Y, X, Z) == z_oct && associator(Y, Z, X) == z_oct
                for Y in basis_1 for Z in basis_1)
            for X in basis_1
        ]
        @test zero_assoc_flags == [true, false, false, false, false, false, false, false]

        # A8: Non-skeletal 3-object category with Z/2Z automorphisms & M_2(Q) basis separation
        homs_aut = Dict{Tuple{Int, Int}, Vector{Symbol}}(
            (1, 1) => [:id1, :s1], (2, 2) => [:id2, :s2], (3, 3) => [:id3],
            (1, 2) => [:u, :us], (2, 1) => [:v, :sv],
            (1, 3) => [:p], (2, 3) => [:q],
        )
        id_aut = Dict(1 => :id1, 2 => :id2, 3 => :id3)
        comp_aut = Dict{Tuple{Symbol, Symbol}, Symbol}(
            (:id1, :id1) => :id1, (:id1, :s1) => :s1, (:s1, :id1) => :s1, (:s1, :s1) => :id1,
            (:id2, :id2) => :id2, (:id2, :s2) => :s2, (:s2, :id2) => :s2, (:s2, :s2) => :id2,
            (:id3, :id3) => :id3,
            (:id2, :u) => :u, (:u, :id1) => :u, (:s2, :u) => :us, (:u, :s1) => :us,
            (:id2, :us) => :us, (:us, :id1) => :us, (:s2, :us) => :u, (:us, :s1) => :u,
            (:id1, :v) => :v, (:v, :id2) => :v, (:s1, :v) => :sv, (:v, :s2) => :sv,
            (:id1, :sv) => :sv, (:sv, :id2) => :sv, (:s1, :sv) => :v, (:sv, :s2) => :v,
            (:v, :u) => :id1, (:v, :us) => :s1, (:sv, :u) => :s1, (:sv, :us) => :id1,
            (:u, :v) => :id2, (:u, :sv) => :s2, (:us, :v) => :s2, (:us, :sv) => :id2,
            (:id3, :p) => :p, (:p, :id1) => :p, (:p, :s1) => :p,
            (:id3, :q) => :q, (:q, :id2) => :q, (:q, :s2) => :q,
            (:q, :u) => :p, (:q, :us) => :p, (:p, :v) => :q, (:p, :sv) => :q,
        )
        C_aut = FiniteCategory(3, homs_aut, id_aut, comp_aut)
        for x in 1:3, y in 1:3
            @test finite_cat_yoneda_hom_bijection(C_aut, x, y).bijective
            @test yoneda_isomorphic_check(C_aut, x, y).equivalent
        end
        @test yoneda_isomorphic_check(C_aut, 1, 2).obj_iso == true
        @test yoneda_isomorphic_check(C_aut, 1, 3).obj_iso == false

        M2_basis = [
            Rational{BigInt}[1 0; 0 0], Rational{BigInt}[0 1; 0 0],
            Rational{BigInt}[0 0; 1 0], Rational{BigInt}[0 0; 0 1],
        ]
        Z2_rat = zeros(Rational{BigInt}, 2, 2)
        for i in 1:4
            @test full_company_separates(M2_basis[i], Z2_rat)
            for j in (i+1):4
                @test full_company_separates(M2_basis[i], M2_basis[j])
            end
        end

        # Regression: unipotent_shear exact type preservation & equality with unipotent_monodromy
        @test unipotent_shear(1 // 3) == unipotent_monodromy(1 // 3, 1)
        @test typeof(unipotent_shear(1 // 3)) == Matrix{Rational{Int}}
        p_exact_rb = Rational{BigInt}(17, 23)
        @test unipotent_shear(p_exact_rb) == unipotent_monodromy(p_exact_rb, 1)
        @test typeof(unipotent_shear(p_exact_rb)) == Matrix{Rational{BigInt}}
        @test unipotent_shear(2) == unipotent_monodromy(2, 1)
        @test typeof(unipotent_shear(2)) == Matrix{Int}

        # Regression: projective_ray_eq exactness and symmetry across Int, Rational{BigInt}, and Float64
        X_ray_int = SplitOctonion{Int}(1, ColorVec3(0, 0, 0), ColorVec3(0, 0, 0), 1)
        Y_ray_int = SplitOctonion{Int}(49, ColorVec3(0, 0, 0), ColorVec3(0, 0, 0), 49)
        @test projective_ray_eq(X_ray_int, Y_ray_int) == true
        @test projective_ray_eq(Y_ray_int, X_ray_int) == true

        X_ray_rb = Rational{BigInt}(3, 5) * oct_one(Rational{BigInt})
        Y_ray_rb = Rational{BigInt}(147, 5) * oct_one(Rational{BigInt})
        @test projective_ray_eq(X_ray_rb, Y_ray_rb) == true
        @test projective_ray_eq(Y_ray_rb, X_ray_rb) == true
        @test projective_ray_eq(X_ray_int, X_ray_rb) == true
        @test projective_ray_eq(X_ray_rb, X_ray_int) == true

        Z_ray_int = SplitOctonion{Int}(1, ColorVec3(1, 0, 0), ColorVec3(0, 0, 0), 1)
        @test projective_ray_eq(X_ray_int, Z_ray_int) == false
        @test projective_ray_eq(Z_ray_int, X_ray_int) == false

        X_ray_f = SplitOctonion{Float64}(1.0, ColorVec3(0.0, 0.0, 0.0), ColorVec3(0.0, 0.0, 0.0), 1.0)
        Y_ray_f = (-49.0) * X_ray_f
        Z_ray_f = SplitOctonion{Float64}(1.0, ColorVec3(1e-8, 0.0, 0.0), ColorVec3(0.0, 0.0, 0.0), 1.0)
        @test projective_ray_eq(X_ray_f, Y_ray_f) == true
        @test projective_ray_eq(Y_ray_f, X_ray_f) == true
        @test projective_ray_eq(X_ray_f, Z_ray_f) == false
        @test projective_ray_eq(Z_ray_f, X_ray_f) == false
    end

end
