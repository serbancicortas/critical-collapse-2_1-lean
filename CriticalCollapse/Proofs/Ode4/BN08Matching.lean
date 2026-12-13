module

public import CriticalCollapse.Proofs.Ode4.BN08FirstJets
public import CriticalCollapse.Proofs.Ode4.BN08RadiusJets
public import CriticalCollapse.Proofs.Ode4.BN08LapseJets
public import CriticalCollapse.Proofs.Ode4.BN08Commuted

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Minimal common-interface carrier for BN-08 (BRANCH-NEGATIVE L270-L275).
Coordinates are (y,x), with y along the compact segment and x transversal. The two
closed sides may have different transverse intervals; both contain x0. -/
structure NullInterface (Λ : ℝ) where
  a : ℝ
  b : ℝ
  x0 : ℝ
  J : Set ℝ
  K : Set ℝ
  ab : a < b
  ordJ : J.OrdConnected
  ordK : K.OrdConnected
  nontrivJ : J.Nontrivial
  nontrivK : K.Nontrivial
  memJ : x0 ∈ J
  memK : x0 ∈ K
  left : NullStrip Λ (Icc a b) J
  right : NullStrip Λ (Icc a b) K
  lapse : ∀ y ∈ Icc a b, left.Ω2 (y, x0) = right.Ω2 (y, x0)
  radius : ∀ y ∈ Icc a b, left.r (y, x0) = right.r (y, x0)
  scalar : ∀ y ∈ Icc a b, left.φ (y, x0) = right.φ (y, x0)

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): uniqueness for the affine
transport equation in its multiplied wave-equation form. -/
theorem bn08_match_affine
    {a b τ : ℝ} {r A F y z dy dz : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hrpos : ∀ t ∈ Icc a b, 0 < r t) (hτ : τ ∈ Icc a b)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (dy t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (dz t) (Icc a b) t)
    (hey : ∀ t ∈ Icc a b, 2 * r t * dy t = -A t * y t + F t)
    (hez : ∀ t ∈ Icc a b, 2 * r t * dz t = -A t * z t + F t)
    (hinit : y τ = z τ) : EqOn y z (Icc a b) := by
  have hn : ∀ t ∈ Icc a b, 2 * r t ≠ 0 :=
    fun t ht => mul_ne_zero (by norm_num) (hrpos t ht).ne'
  have he (w dw : ℝ → ℝ) (hw : ∀ t ∈ Icc a b, 2 * r t * dw t = -A t * w t + F t)
      (t : ℝ) (ht : t ∈ Icc a b) :
      (-A t / (2 * r t)) * w t + F t / (2 * r t) = dw t := by
    calc
      _ = (-A t * w t + F t) / (2 * r t) := by ring
      _ = dw t := ((eq_div_iff (hn t ht)).mpr (by linear_combination hw t ht)).symm
  apply bn08_scalar_linear_unique (α := fun t => -A t / (2 * r t))
    (β := fun t => F t / (2 * r t)) (hA.neg.div (continuousOn_const.mul hr) hn) hτ
  · intro t ht
    rw [he y dy hey t ht]
    exact hy t ht
  · intro t ht
    rw [he z dz hez t ht]
    exact hz t ht
  · exact hinit

/-- Graph node BN-08 (BRANCH-NEGATIVE L281): equal transverse-jet traces have
equal tangential derivatives once their one-dimensional derivative statements have been
proved. This also applies at the top transverse order. -/
theorem bn08_equal_trace_derivative {I : Set ℝ} {f g : ℝ → ℝ} {df dg y : ℝ}
    (hI : UniqueDiffWithinAt ℝ I y) (hy : y ∈ I) (heq : EqOn f g I)
    (hf : HasDerivWithinAt f df I y) (hg : HasDerivWithinAt g dg I y) : df = dg :=
  hI.eq_deriv _ hf (hg.congr (fun _t ht => heq ht) (heq hy))

/-- BN-08 (BRANCH-NEGATIVE L275): the pure normal part of the source's one-point
jet agreement. The source assumes all one-sided derivatives, so this retains only the
initial data actually used by transport. -/
def NullInterface.InitialJets {Λ : ℝ} (N : NullInterface Λ) (τ : ℝ) : Prop :=
  (∀ j ≤ 3, (partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.Ω2 (τ, N.x0) =
    (partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.Ω2 (τ, N.x0)) ∧
  (∀ j ≤ 3, (partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ (τ, N.x0) =
    (partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ (τ, N.x0)) ∧
  (∀ j ≤ 4, (partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r (τ, N.x0) =
    (partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r (τ, N.x0))

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): propagation of the scalar and
log-lapse transverse jets through order two, directly from the source solution and
one-point jet hypotheses. The radius and first jets are computed along the way. -/
theorem bn08_secondJets {Λ τ : ℝ} (N : NullInterface Λ)
    (hτ : τ ∈ Icc N.a N.b) (hinit : N.InitialJets τ) :
    let VL := partialV (Icc N.a N.b ×ˢ N.J)
    let VR := partialV (Icc N.a N.b ×ˢ N.K)
    let ωL := fun q => Real.log (N.left.Ω2 q)
    let ωR := fun q => Real.log (N.right.Ω2 q)
    ∀ y ∈ Icc N.a N.b,
      VL N.left.r (y, N.x0) = VR N.right.r (y, N.x0) ∧
      VL N.left.φ (y, N.x0) = VR N.right.φ (y, N.x0) ∧
      VL ωL (y, N.x0) = VR ωR (y, N.x0) ∧
      VL (VL N.left.φ) (y, N.x0) = VR (VR N.right.φ) (y, N.x0) ∧
      VL (VL ωL) (y, N.x0) = VR (VR ωR) (y, N.x0) := by
  let I := Icc N.a N.b
  let DL := I ×ˢ N.J
  let DR := I ×ˢ N.K
  let VL := partialV DL
  let VR := partialV DR
  let UL := partialU DL
  let UR := partialU DR
  let ωL := fun q => Real.log (N.left.Ω2 q)
  let ωR := fun q => Real.log (N.right.Ω2 q)
  let ML := UL (VL N.left.φ)
  let MR := UR (VR N.right.φ)
  let HL := UL (VL N.left.r)
  let HR := UR (VR N.right.r)
  have hIn : I.Nontrivial := ⟨N.a, left_mem_Icc.mpr N.ab.le, N.b, right_mem_Icc.mpr N.ab.le, N.ab.ne⟩
  have hDL := N.left.solution.2.1
  have hDR := N.right.solution.2.1
  have hclL := (bn08_rectangle_calculus ordConnected_Icc N.ordJ hIn N.nontrivJ).2
  have hclR := (bn08_rectangle_calculus ordConnected_Icc N.ordK hIn N.nontrivK).2
  have hfirst : ∀ y ∈ I,
      VL N.left.r (y, N.x0) = VR N.right.r (y, N.x0) ∧
      VL N.left.φ (y, N.x0) = VR N.right.φ (y, N.x0) ∧
      VL ωL (y, N.x0) = VR ωR (y, N.x0) := bn08_firstJets N.ab N.memJ N.memK hτ N.left N.right
    N.lapse N.radius N.scalar (hinit.2.2 1 (by norm_num))
    (hinit.2.1 1 (by norm_num)) (hinit.1 1 (by norm_num))
  have hLtrans := bn08_solution_transverse_derivatives ordConnected_Icc N.ordJ hIn N.nontrivJ
    N.left.solution (by norm_num) N.left.radius_pos
  have hRtrans := bn08_solution_transverse_derivatives ordConnected_Icc N.ordK hIn N.nontrivK
    N.right.solution (by norm_num) N.right.radius_pos
  have hΩL : ContDiffOn ℝ 3 N.left.Ω2 DL := N.left.solution.2.2.1
  have hΩR : ContDiffOn ℝ 3 N.right.Ω2 DR := N.right.solution.2.2.1
  have hrL : ContDiffOn ℝ 4 N.left.r DL := N.left.solution.2.2.2.1
  have hrR : ContDiffOn ℝ 4 N.right.r DR := N.right.solution.2.2.2.1
  have hφL : ContDiffOn ℝ 3 N.left.φ DL := N.left.solution.2.2.2.2.1
  have hφR : ContDiffOn ℝ 3 N.right.φ DR := N.right.solution.2.2.2.2.1
  have hUr (y : ℝ) (hy : y ∈ I) : UL N.left.r (y, N.x0) = UR N.right.r (y, N.x0) :=
    Calc.partialU_edge_eq ordConnected_Icc hIn hy N.memJ N.memK
      (hrL.differentiableOn (by norm_num) _ (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩))
      (hrR.differentiableOn (by norm_num) _ (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)) N.radius
  have hUφ (y : ℝ) (hy : y ∈ I) : UL N.left.φ (y, N.x0) = UR N.right.φ (y, N.x0) :=
    Calc.partialU_edge_eq ordConnected_Icc hIn hy N.memJ N.memK
      (hφL.differentiableOn (by norm_num) _ (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩))
      (hφR.differentiableOn (by norm_num) _ (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)) N.scalar
  have hM (y : ℝ) (hy : y ∈ I) : ML (y, N.x0) = MR (y, N.x0) := by
    apply bn08_equal_trace_derivative (Calc.uniqueDiffOn_of_ordConnected ordConnected_Icc hIn y hy) hy
      (fun z hz => (hfirst z hz).2.1)
      ((hLtrans (y, N.x0) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).1) ((hRtrans (y, N.x0) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).1)
  have hH (y : ℝ) (hy : y ∈ I) : HL (y, N.x0) = HR (y, N.x0) := by
    apply Calc.partialU_edge_eq ordConnected_Icc hIn hy N.memJ N.memK
      ((DoubleNull.contDiffOn_partialV (n := 2) (hrL.of_le (by norm_num)) hDL).differentiableOn
        (by norm_num) _ (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩))
      ((DoubleNull.contDiffOn_partialV (n := 2) (hrR.of_le (by norm_num)) hDR).differentiableOn
        (by norm_num) _ (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩))
    exact fun z hz => (hfirst z hz).1
  have hR2 (y : ℝ) (hy : y ∈ I) : VL (VL N.left.r) (y, N.x0) = VR (VR N.right.r) (y, N.x0) := by
    calc
      _ = VL ωL (y, N.x0) * VL N.left.r (y, N.x0) -
          N.left.r (y, N.x0) * (VL N.left.φ (y, N.x0)) ^ 2 :=
        bn08_radius_constraint N.left.solution (by norm_num) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)
      _ = VR ωR (y, N.x0) * VR N.right.r (y, N.x0) -
          N.right.r (y, N.x0) * (VR N.right.φ (y, N.x0)) ^ 2 := by
        rw [(hfirst y hy).2.2, (hfirst y hy).1, (hfirst y hy).2.1, N.radius y hy]
      _ = _ := (bn08_radius_constraint N.right.solution (by norm_num) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).symm
  have hZ1 (y : ℝ) (hy : y ∈ I) : VL N.left.Ω2 (y, N.x0) = VR N.right.Ω2 (y, N.x0) := by
    have hL := (bn08_lapse_jets hDL hΩL N.left.solution.2.2.2.2.2.1 (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).1
    have hR := (bn08_lapse_jets hDR hΩR N.right.solution.2.2.2.2.2.1 (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).1
    change VL N.left.Ω2 (y, N.x0) = N.left.Ω2 (y, N.x0) * VL ωL (y, N.x0) at hL
    change VR N.right.Ω2 (y, N.x0) = N.right.Ω2 (y, N.x0) * VR ωR (y, N.x0) at hR
    rw [hL, hR, N.lapse y hy, (hfirst y hy).2.2]
  have hrCont := bn08_continuous_trace hrL.continuousOn N.memJ
  have hACont := bn08_continuous_trace
    (DoubleNull.contDiffOn_partialU (n := 2) (hrL.of_le (by norm_num)) hDL).continuousOn N.memJ
  have hφ2 : EqOn (fun y => VL (VL N.left.φ) (y, N.x0))
      (fun y => VR (VR N.right.φ) (y, N.x0)) I := by
    apply bn08_match_affine hrCont hACont (fun y hy => N.left.radius_pos _ (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)) hτ
      (fun y hy => (hLtrans (y, N.x0) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.1)
      (fun y hy => (hRtrans (y, N.x0) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.1)
      (F := fun y => -3 * VL N.left.r (y, N.x0) * ML (y, N.x0) - HL (y, N.x0) *
        VL N.left.φ (y, N.x0) - VL (VL N.left.r) (y, N.x0) * UL N.left.φ (y, N.x0))
    · intro y hy
      have h := (bn08_phi_commuted N.left.solution (by norm_num) N.left.radius_pos hclL (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).1
      change 2 * N.left.r (y, N.x0) * VL ML (y, N.x0) =
        -UL N.left.r (y, N.x0) * VL (VL N.left.φ) (y, N.x0) -
        3 * VL N.left.r (y, N.x0) * ML (y, N.x0) - HL (y, N.x0) * VL N.left.φ (y, N.x0) -
        VL (VL N.left.r) (y, N.x0) * UL N.left.φ (y, N.x0) at h
      linear_combination h
    · intro y hy
      have h := (bn08_phi_commuted N.right.solution (by norm_num) N.right.radius_pos hclR (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).1
      change 2 * N.right.r (y, N.x0) * VR MR (y, N.x0) =
        -UR N.right.r (y, N.x0) * VR (VR N.right.φ) (y, N.x0) -
        3 * VR N.right.r (y, N.x0) * MR (y, N.x0) - HR (y, N.x0) * VR N.right.φ (y, N.x0) -
        VR (VR N.right.r) (y, N.x0) * UR N.right.φ (y, N.x0) at h
      rw [← N.radius y hy, ← hUr y hy, ← (hfirst y hy).1, ← hM y hy, ← hH y hy,
        ← (hfirst y hy).2.1, ← hR2 y hy, ← hUφ y hy] at h
      linear_combination h
    · exact hinit.2.1 2 (by norm_num)
  have hωinit := bn08_log_initial_jets hDL hDR hΩL hΩR
    N.left.solution.2.2.2.2.2.1 N.right.solution.2.2.2.2.2.1 (show (τ, N.x0) ∈ DL from ⟨hτ, N.memJ⟩) (show (τ, N.x0) ∈ DR from ⟨hτ, N.memK⟩)
    (N.lapse τ hτ) (hinit.1 1 (by norm_num)) (hinit.1 2 (by norm_num)) (hinit.1 3 (by norm_num))
  have hω2 : EqOn (fun y => VL (VL ωL) (y, N.x0)) (fun y => VR (VR ωR) (y, N.x0)) I := by
    apply bn08_match_affine (r := fun _ => 1) (A := fun _ => 0) continuousOn_const continuousOn_const
      (fun _ _ => by norm_num) hτ
      (fun y hy => (hLtrans (y, N.x0) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.2.2.2.1)
      (fun y hy => (hRtrans (y, N.x0) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.2.2.2.1)
      (F := fun y => -2 * (UL N.left.φ (y, N.x0) * VL (VL N.left.φ) (y, N.x0) +
        ML (y, N.x0) * VL N.left.φ (y, N.x0)) + Λ * VL N.left.Ω2 (y, N.x0))
    · intro y hy
      have h := (bn08_log_commuted N.left.solution (by norm_num) hclL (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).1
      simpa only [mul_one, zero_mul, neg_zero, zero_add] using h
    · intro y hy
      have h := (bn08_log_commuted N.right.solution (by norm_num) hclR (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).1
      have hp2 : VL (VL N.left.φ) (y, N.x0) = VR (VR N.right.φ) (y, N.x0) := hφ2 hy
      change 2 * VR (UR (VR ωR)) (y, N.x0) =
        -2 * (UR N.right.φ (y, N.x0) * VR (VR N.right.φ) (y, N.x0) +
          MR (y, N.x0) * VR N.right.φ (y, N.x0)) + Λ * VR N.right.Ω2 (y, N.x0) at h
      rw [← hUφ y hy, ← hp2, ← hM y hy, ← (hfirst y hy).2.1, ← hZ1 y hy] at h
      simpa only [mul_one, zero_mul, neg_zero, zero_add] using h
    · exact hωinit.2.1
  dsimp only
  intro y hy
  exact ⟨(hfirst y hy).1, (hfirst y hy).2.1, (hfirst y hy).2.2, hφ2 hy, hω2 hy⟩

end CriticalCollapse.Ode4
