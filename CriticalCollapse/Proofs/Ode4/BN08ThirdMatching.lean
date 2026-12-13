module

public import CriticalCollapse.Proofs.Ode4.BN08Matching

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): propagation of the third
transverse scalar and log-lapse jets from the source one-point data, after the proved
second-order stage. No fourth full derivative of either field is assumed. -/
theorem bn08_thirdJets {Λ τ : ℝ} (N : NullInterface Λ)
    (hτ : τ ∈ Icc N.a N.b) (hinit : N.InitialJets τ) :
    let VL := partialV (Icc N.a N.b ×ˢ N.J)
    let VR := partialV (Icc N.a N.b ×ˢ N.K)
    let ωL := fun q => Real.log (N.left.Ω2 q)
    let ωR := fun q => Real.log (N.right.Ω2 q)
    ∀ y ∈ Icc N.a N.b,
      VL (VL (VL N.left.φ)) (y, N.x0) = VR (VR (VR N.right.φ)) (y, N.x0) ∧
      VL (VL (VL ωL)) (y, N.x0) = VR (VR (VR ωR)) (y, N.x0) := by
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
  have hsecond := bn08_secondJets N hτ hinit
  have hφ2 (y : ℝ) (hy : y ∈ I) : VL (VL N.left.φ) (y, N.x0) = VR (VR N.right.φ) (y, N.x0) :=
    (hsecond y hy).2.2.2.1
  have hω2 (y : ℝ) (hy : y ∈ I) : VL (VL ωL) (y, N.x0) = VR (VR ωR) (y, N.x0) :=
    (hsecond y hy).2.2.2.2
  have hM1 (y : ℝ) (hy : y ∈ I) : VL ML (y, N.x0) = VR MR (y, N.x0) := by
    exact bn08_equal_trace_derivative (Calc.uniqueDiffOn_of_ordConnected ordConnected_Icc hIn y hy) hy
      (fun z hz => hφ2 z hz)
      ((hLtrans (y, N.x0) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.1) ((hRtrans (y, N.x0) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.1)
  have hR3 (y : ℝ) (hy : y ∈ I) : VL (VL (VL N.left.r)) (y, N.x0) = VR (VR (VR N.right.r)) (y, N.x0) := by
    have hL := (bn08_radius_recursion N.left.solution (by norm_num) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.1
    have hR := (bn08_radius_recursion N.right.solution (by norm_num) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.1
    change VL (VL (VL N.left.r)) (y, N.x0) =
      VL (VL ωL) (y, N.x0) * VL N.left.r (y, N.x0) + VL ωL (y, N.x0) * VL (VL N.left.r) (y, N.x0) -
      VL N.left.r (y, N.x0) * (VL N.left.φ (y, N.x0)) ^ 2 -
      2 * N.left.r (y, N.x0) * VL N.left.φ (y, N.x0) * VL (VL N.left.φ) (y, N.x0) at hL
    change VR (VR (VR N.right.r)) (y, N.x0) =
      VR (VR ωR) (y, N.x0) * VR N.right.r (y, N.x0) + VR ωR (y, N.x0) * VR (VR N.right.r) (y, N.x0) -
      VR N.right.r (y, N.x0) * (VR N.right.φ (y, N.x0)) ^ 2 -
      2 * N.right.r (y, N.x0) * VR N.right.φ (y, N.x0) * VR (VR N.right.φ) (y, N.x0) at hR
    rw [hL, hR, hω2 y hy, (hfirst y hy).1, (hfirst y hy).2.2, hR2 y hy,
      (hfirst y hy).2.1, N.radius y hy, hφ2 y hy]
  have hZ2 (y : ℝ) (hy : y ∈ I) : VL (VL N.left.Ω2) (y, N.x0) = VR (VR N.right.Ω2) (y, N.x0) := by
    have hL := (bn08_lapse_jets hDL hΩL N.left.solution.2.2.2.2.2.1 (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.1
    have hR := (bn08_lapse_jets hDR hΩR N.right.solution.2.2.2.2.2.1 (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.1
    change VL (VL N.left.Ω2) (y, N.x0) = N.left.Ω2 (y, N.x0) *
      ((VL ωL (y, N.x0)) ^ 2 + VL (VL ωL) (y, N.x0)) at hL
    change VR (VR N.right.Ω2) (y, N.x0) = N.right.Ω2 (y, N.x0) *
      ((VR ωR (y, N.x0)) ^ 2 + VR (VR ωR) (y, N.x0)) at hR
    rw [hL, hR, N.lapse y hy, (hfirst y hy).2.2, hω2 y hy]
  have hH1 (y : ℝ) (hy : y ∈ I) : VL HL (y, N.x0) = VR HR (y, N.x0) := by
    calc
      _ = (Λ / 2) * (VL N.left.Ω2 (y, N.x0) * N.left.r (y, N.x0) +
          N.left.Ω2 (y, N.x0) * VL N.left.r (y, N.x0)) :=
        bn08_radius_source_derivative N.left.solution (by norm_num) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)
      _ = (Λ / 2) * (VR N.right.Ω2 (y, N.x0) * N.right.r (y, N.x0) +
          N.right.Ω2 (y, N.x0) * VR N.right.r (y, N.x0)) := by
        rw [hZ1 y hy, N.radius y hy, N.lapse y hy, (hfirst y hy).1]
      _ = _ := (bn08_radius_source_derivative N.right.solution (by norm_num) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).symm
  have hφ3 : EqOn (fun y => VL (VL (VL N.left.φ)) (y, N.x0))
      (fun y => VR (VR (VR N.right.φ)) (y, N.x0)) I := by
    apply bn08_match_affine hrCont hACont (fun y hy => N.left.radius_pos _ (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)) hτ
      (fun y hy => (hLtrans (y, N.x0) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.2.1)
      (fun y hy => (hRtrans (y, N.x0) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.2.1)
      (F := fun y => -5 * VL N.left.r (y, N.x0) * VL ML (y, N.x0) -
        4 * VL (VL N.left.r) (y, N.x0) * ML (y, N.x0) -
        2 * HL (y, N.x0) * VL (VL N.left.φ) (y, N.x0) -
        VL HL (y, N.x0) * VL N.left.φ (y, N.x0) -
        VL (VL (VL N.left.r)) (y, N.x0) * UL N.left.φ (y, N.x0))
    · intro y hy
      have h := (bn08_phi_commuted N.left.solution (by norm_num) N.left.radius_pos hclL (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2
      change 2 * N.left.r (y, N.x0) * VL (VL ML) (y, N.x0) =
        -UL N.left.r (y, N.x0) * VL (VL (VL N.left.φ)) (y, N.x0) -
        5 * VL N.left.r (y, N.x0) * VL ML (y, N.x0) - 4 * VL (VL N.left.r) (y, N.x0) * ML (y, N.x0) -
        2 * HL (y, N.x0) * VL (VL N.left.φ) (y, N.x0) - VL HL (y, N.x0) * VL N.left.φ (y, N.x0) -
        VL (VL (VL N.left.r)) (y, N.x0) * UL N.left.φ (y, N.x0) at h
      linear_combination h
    · intro y hy
      have h := (bn08_phi_commuted N.right.solution (by norm_num) N.right.radius_pos hclR (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2
      change 2 * N.right.r (y, N.x0) * VR (VR MR) (y, N.x0) =
        -UR N.right.r (y, N.x0) * VR (VR (VR N.right.φ)) (y, N.x0) -
        5 * VR N.right.r (y, N.x0) * VR MR (y, N.x0) - 4 * VR (VR N.right.r) (y, N.x0) * MR (y, N.x0) -
        2 * HR (y, N.x0) * VR (VR N.right.φ) (y, N.x0) - VR HR (y, N.x0) * VR N.right.φ (y, N.x0) -
        VR (VR (VR N.right.r)) (y, N.x0) * UR N.right.φ (y, N.x0) at h
      rw [← N.radius y hy, ← hUr y hy, ← (hfirst y hy).1, ← hM1 y hy, ← hR2 y hy,
        ← hM y hy, ← hH y hy, ← hφ2 y hy, ← hH1 y hy, ← (hfirst y hy).2.1,
        ← hR3 y hy, ← hUφ y hy] at h
      linear_combination h
    · exact hinit.2.1 3 (by norm_num)
  have hωinit := bn08_log_initial_jets hDL hDR hΩL hΩR
    N.left.solution.2.2.2.2.2.1 N.right.solution.2.2.2.2.2.1 (show (τ, N.x0) ∈ DL from ⟨hτ, N.memJ⟩) (show (τ, N.x0) ∈ DR from ⟨hτ, N.memK⟩)
    (N.lapse τ hτ) (hinit.1 1 (by norm_num)) (hinit.1 2 (by norm_num)) (hinit.1 3 (by norm_num))
  have hω3 : EqOn (fun y => VL (VL (VL ωL)) (y, N.x0)) (fun y => VR (VR (VR ωR)) (y, N.x0)) I := by
    apply bn08_match_affine (r := fun _ => 1) (A := fun _ => 0) continuousOn_const continuousOn_const
      (fun _ _ => by norm_num) hτ
      (fun y hy => (hLtrans (y, N.x0) (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2.2.2.2.2)
      (fun y hy => (hRtrans (y, N.x0) (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2.2.2.2.2)
      (F := fun y => -2 * (UL N.left.φ (y, N.x0) * VL (VL (VL N.left.φ)) (y, N.x0) +
        2 * ML (y, N.x0) * VL (VL N.left.φ) (y, N.x0) + VL ML (y, N.x0) * VL N.left.φ (y, N.x0)) +
        Λ * VL (VL N.left.Ω2) (y, N.x0))
    · intro y hy
      have h := (bn08_log_commuted N.left.solution (by norm_num) hclL (show (y, N.x0) ∈ DL from ⟨hy, N.memJ⟩)).2
      simpa only [mul_one, zero_mul, neg_zero, zero_add] using h
    · intro y hy
      have h := (bn08_log_commuted N.right.solution (by norm_num) hclR (show (y, N.x0) ∈ DR from ⟨hy, N.memK⟩)).2
      have hp3 : VL (VL (VL N.left.φ)) (y, N.x0) = VR (VR (VR N.right.φ)) (y, N.x0) := hφ3 hy
      change 2 * VR (VR (UR (VR ωR))) (y, N.x0) =
        -2 * (UR N.right.φ (y, N.x0) * VR (VR (VR N.right.φ)) (y, N.x0) +
          2 * MR (y, N.x0) * VR (VR N.right.φ) (y, N.x0) + VR MR (y, N.x0) * VR N.right.φ (y, N.x0)) +
          Λ * VR (VR N.right.Ω2) (y, N.x0) at h
      rw [← hUφ y hy, ← hp3, ← hM y hy, ← hφ2 y hy, ← hM1 y hy, ← (hfirst y hy).2.1, ← hZ2 y hy] at h
      simpa only [mul_one, zero_mul, neg_zero, zero_add] using h
    · exact hωinit.2.2
  dsimp only
  intro y hy
  exact ⟨hφ3 hy, hω3 hy⟩

/-- Graph node BN-08 (BRANCH-NEGATIVE L281): every normal jet required for
pasting agrees on the interface: scalar/lapse through order three and radius through
order four. All jet transport and initial log-lapse conversion have been discharged. -/
theorem bn08_normalJets {Λ τ : ℝ} (N : NullInterface Λ)
    (hτ : τ ∈ Icc N.a N.b) (hinit : N.InitialJets τ) :
    ∀ y ∈ Icc N.a N.b,
      (∀ j ≤ 3, (partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ (y, N.x0) =
        (partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ (y, N.x0)) ∧
      (∀ j ≤ 3, (partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.Ω2 (y, N.x0) =
        (partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.Ω2 (y, N.x0)) ∧
      (∀ j ≤ 4, (partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r (y, N.x0) =
        (partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r (y, N.x0)) := by
  intro y hy
  have hpL : (y, N.x0) ∈ Icc N.a N.b ×ˢ N.J := ⟨hy, N.memJ⟩
  have hpR : (y, N.x0) ∈ Icc N.a N.b ×ˢ N.K := ⟨hy, N.memK⟩
  rcases bn08_secondJets N hτ hinit y hy with ⟨hR1, hF1, hW1, hF2, hW2⟩
  rcases bn08_thirdJets N hτ hinit y hy with ⟨hF3, hW3⟩
  rcases bn08_radius_recursion N.left.solution (by norm_num) hpL with ⟨rL2, rL3, rL4⟩
  rcases bn08_radius_recursion N.right.solution (by norm_num) hpR with ⟨rR2, rR3, rR4⟩
  rcases bn08_lapse_jets N.left.solution.2.1 N.left.solution.2.2.1
    N.left.solution.2.2.2.2.2.1 hpL with ⟨zL1, zL2, zL3⟩
  rcases bn08_lapse_jets N.right.solution.2.1 N.right.solution.2.2.1
    N.right.solution.2.2.2.2.2.1 hpR with ⟨zR1, zR2, zR3⟩
  have hR2 : (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (N.left.r)) (y, N.x0)) = (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (N.right.r)) (y, N.x0)) := by
    rw [rL2, rR2, hW1, hR1, hF1, N.radius y hy]
  have hR3 : (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (N.left.r))) (y, N.x0)) = (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (N.right.r))) (y, N.x0)) := by
    rw [rL3, rR3, hW2, hR1, hW1, hR2, hF1, N.radius y hy, hF2]
  have hR4 : (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (N.left.r)))) (y, N.x0)) = (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (N.right.r)))) (y, N.x0)) := by
    rw [rL4, rR4, hW3, hR1, hW2, hR2, hW1, hR3, hF1, hF2, N.radius y hy, hF3]
  have hZ1 : (partialV (Icc N.a N.b ×ˢ N.J) (N.left.Ω2) (y, N.x0)) = (partialV (Icc N.a N.b ×ˢ N.K) (N.right.Ω2) (y, N.x0)) := by
    rw [zL1, zR1, N.lapse y hy, hW1]
  have hZ2 : (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (N.left.Ω2)) (y, N.x0)) = (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (N.right.Ω2)) (y, N.x0)) := by
    rw [zL2, zR2, N.lapse y hy, hW1, hW2]
  have hZ3 : (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (partialV (Icc N.a N.b ×ˢ N.J) (N.left.Ω2))) (y, N.x0)) = (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (partialV (Icc N.a N.b ×ˢ N.K) (N.right.Ω2))) (y, N.x0)) := by
    rw [zL3, zR3, N.lapse y hy, hW1, hW2, hW3]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact N.scalar y hy
    · exact hF1
    · exact hF2
    · exact hF3
  · intro j hj
    interval_cases j
    · exact N.lapse y hy
    · exact hZ1
    · exact hZ2
    · exact hZ3
  · intro j hj
    interval_cases j
    · exact N.radius y hy
    · exact hR1
    · exact hR2
    · exact hR3
    · exact hR4

end CriticalCollapse.Ode4
