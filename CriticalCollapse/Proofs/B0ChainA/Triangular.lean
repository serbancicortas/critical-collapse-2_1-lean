module

public import CriticalCollapse.Proofs.B0ChainA.TransportExpansion

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51

/-- The radius traces R_m of, represented by the actual
source jet. The separate fourth trace is needed because C0Jet stops at R_3. -/
noncomputable def jetR (J : C0Jet) (R4 : ℝ → ℝ) (m : ℕ) : ℝ → ℝ :=
  match m with
  | 0 => J.r
  | 1 => J.rV
  | 2 => J.rVV
  | 3 => J.rVVV
  | _ => R4

/-- The scalar traces P_m of, for m=1,2,3. -/
noncomputable def jetP (J : C0Jet) (m : ℕ) : ℝ → ℝ :=
  match m with
  | 1 => J.phiV
  | 2 => J.phiVV
  | _ => J.phiVVV

/-- The log lapse traces L_m of, for m=1,2,3. -/
noncomputable def jetL (J : C0Jet) (m : ℕ) : ℝ → ℝ :=
  match m with
  | 1 => J.ellV
  | 2 => J.ellVV
  | _ => J.ellVVV

/-- The expanded radius transport RHS at orders m=1,...,4, obtained by
V-differentiating H_r. -/
noncomputable def jetRhsR (J : C0Jet) (Λ : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  match m with
  | 1 => Λ / 2 * J.Om u * J.r u
  | 2 => Λ / 2 * (J.OmV u * J.r u + J.Om u * J.rV u)
  | 3 => J.rhsF4 Λ u
  | _ => J.rhsF5 Λ u

/-- The expanded scalar transport RHS at orders m=1,2,3, obtained by
V-differentiating G_phi. -/
noncomputable def jetRhsP (J : C0Jet) (m : ℕ) (u : ℝ) : ℝ :=
  match m with
  | 1 => -(J.N u * J.M u)
  | 2 => -(J.N1 u * J.M u + J.N u * J.M1 u)
  | _ => J.rhsF1 u

/-- The expanded lapse transport RHS at orders m=1,2,3, obtained by
V-differentiating H_ell. -/
noncomputable def jetRhsL (J : C0Jet) (Λ : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  match m with
  | 1 => -J.phiU u * J.phiV u + Λ / 2 * J.Om u
  | 2 => J.rhsF2 Λ u
  | _ => J.rhsF3 Λ u

/-- Graph node B0-JET#transport-system:
explicit algebraic triangularity. Once lower pure jets agree, each expanded
radius RHS agrees; the scalar and lapse RHS differences have precisely the
stated linear coefficients. The mixed and lapse identities are the source
wave equations and exp-lapse derivatives, not jet matching assumptions. -/
theorem jet_rhs_triangular {A E : C0Jet} {R4A R4E : ℝ → ℝ} {Λ u : ℝ}
    (hr : A.r u ≠ 0)
    (hbase : E.r u = A.r u ∧ E.rU u = A.rU u ∧
      E.phiU u = A.phiU u ∧ E.Om u = A.Om u)
    (hsource : ∀ J ∈ ({A,E} : Set C0Jet),
      J.rUV u = jetRhsR J Λ 1 u ∧ J.rUVV u = jetRhsR J Λ 2 u ∧
      J.phiUV u = jetRhsP J 1 u ∧ J.phiUVV u = jetRhsP J 2 u ∧
      J.OmV u = J.Om u * J.ellV u ∧
      J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2) ∧
      J.OmVVV u = J.Om u * (J.ellVVV u +
        3 * J.ellVV u * J.ellV u + J.ellV u ^ 3))
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hlower : ∀ i : ℕ, 1 ≤ i → i < m →
      jetR E R4E i u = jetR A R4A i u ∧
      (i ≤ 3 → jetP E i u = jetP A i u ∧ jetL E i u = jetL A i u)) :
    jetRhsR E Λ m u - jetRhsR A Λ m u = 0 ∧
    (m ≤ 3 →
      (2 * A.r u * (jetRhsP E m u - jetRhsP A m u) +
        A.rU u * (jetP E m u - jetP A m u) +
        A.phiU u * (jetR E R4E m u - jetR A R4A m u) = 0) ∧
      (jetRhsL E Λ m u - jetRhsL A Λ m u =
        -A.phiU u * (jetP E m u - jetP A m u))) := by
  obtain ⟨hbR,hbU,hbP,hbO⟩ := hbase
  obtain ⟨haR1,haR2,haP1,haP2,haO1,haO2,haO3⟩ := hsource A (by simp)
  obtain ⟨heR1,heR2,heP1,heP2,heO1,heO2,heO3⟩ := hsource E (by simp)
  have hRU : E.rUV u = A.rUV u := by
    rw [heR1, haR1]; simp only [jetRhsR, hbO, hbR]
  have low1 (hm : 1 < m) : E.rV u = A.rV u ∧
      E.phiV u = A.phiV u ∧ E.ellV u = A.ellV u := by
    have hh := hlower 1 (by omega) hm
    exact ⟨hh.1, (hh.2 (by omega)).1, (hh.2 (by omega)).2⟩
  have low2 (hm : 2 < m) : E.rVV u = A.rVV u ∧
      E.phiVV u = A.phiVV u ∧ E.ellVV u = A.ellVV u := by
    have hh := hlower 2 (by omega) hm
    exact ⟨hh.1, (hh.2 (by omega)).1, (hh.2 (by omega)).2⟩
  have low3 (hm : 3 < m) : E.rVVV u = A.rVVV u ∧
      E.phiVVV u = A.phiVVV u ∧ E.ellVVV u = A.ellVVV u := by
    have hh := hlower 3 (by omega) hm
    exact ⟨hh.1, (hh.2 (by omega)).1, (hh.2 (by omega)).2⟩
  interval_cases m
  · constructor
    · simp only [jetRhsR, hbO, hbR, sub_self]
    · intro _
      simp only [jetRhsP, jetRhsL, jetR, jetP, C0Jet.N, C0Jet.M, hbR, hbU, hbP, hbO]
      constructor
      · field_simp; ring
      · ring
  · obtain ⟨hR1,hP1,hL1⟩ := low1 (by omega)
    have hPU : E.phiUV u = A.phiUV u := by
      rw [heP1, haP1]
      simp only [jetRhsP, C0Jet.N, C0Jet.M, hbU, hbP, hbR, hP1, hR1]
    have hO1 : E.OmV u = A.OmV u := by rw [heO1,haO1,hbO,hL1]
    constructor
    · simp only [jetRhsR, hbO, hbR, hO1, hR1, sub_self]
    · intro _
      simp only [jetRhsP, jetRhsL, jetR, jetP, C0Jet.N, C0Jet.N1, C0Jet.M,
        C0Jet.M1, C0Jet.rhsF2, hbR, hbU, hbP, hbO, hR1, hP1, hL1, hRU, hPU]
      constructor
      · field_simp; ring
      · ring
  · obtain ⟨hR1,hP1,hL1⟩ := low1 (by omega)
    obtain ⟨hR2,hP2,hL2⟩ := low2 (by omega)
    have hPU : E.phiUV u = A.phiUV u := by
      rw [heP1, haP1]
      simp only [jetRhsP, C0Jet.N, C0Jet.M, hbU, hbP, hbR, hP1, hR1]
    have hO1 : E.OmV u = A.OmV u := by rw [heO1,haO1,hbO,hL1]
    have hO2 : E.OmVV u = A.OmVV u := by rw [heO2,haO2,hbO,hL1,hL2]
    have hRU2 : E.rUVV u = A.rUVV u := by
      rw [heR2,haR2]; simp only [jetRhsR,hO1,hbR,hbO,hR1]
    have hPU2 : E.phiUVV u = A.phiUVV u := by
      rw [heP2,haP2]
      simp only [jetRhsP,C0Jet.N1,C0Jet.N,C0Jet.M,C0Jet.M1,
        hbR,hbU,hbP,hR1,hR2,hP1,hP2,hPU,hRU]
    constructor
    · simp only [jetRhsR,C0Jet.rhsF4,hbO,hbR,hO1,hO2,hR1,hR2,sub_self]
    · intro _
      simp only [jetRhsP,jetRhsL,jetR,jetP,C0Jet.rhsF1,C0Jet.rhsF3,
        C0Jet.N,C0Jet.N1,C0Jet.N2,C0Jet.M,C0Jet.M1,C0Jet.M2,
        hbR,hbU,hbP,hbO,hR1,hR2,hP1,hP2,hL1,hL2,hRU,hRU2,hPU,hPU2]
      constructor
      · field_simp; ring
      · ring
  · obtain ⟨hR1,hP1,hL1⟩ := low1 (by omega)
    obtain ⟨hR2,hP2,hL2⟩ := low2 (by omega)
    obtain ⟨hR3,hP3,hL3⟩ := low3 (by omega)
    constructor
    · simp only [jetRhsR,C0Jet.rhsF5,heO1,heO2,heO3,haO1,haO2,haO3,
        hbO,hbR,hR1,hR2,hR3,hL1,hL2,hL3,sub_self]
    · omega

end CriticalCollapse.B0ChainA
