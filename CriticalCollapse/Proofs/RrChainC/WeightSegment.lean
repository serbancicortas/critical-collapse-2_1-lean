module

public import CriticalCollapse.Proofs.RrChainC.WeightComparisons

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull Rrx294

/-- Graph node RR-64-B-W (RR-64-B §§4.1–4.3): the complete
fixed-v segment, ratio, two-sided kernel and both corollary calculations
for an actual solution. The ratio upper bound is the sharp PDE bound one.
This analytic implication takes pointwise first-order majorants; it does
not name a selected fragment as a full RR-64-B1 predecessor. -/
theorem rr64bW_actualSegment {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ u b v a A : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) (hΛ : Λ < 0)
    (hA : 0 < A) (ha : 0 ≤ a+2) (hub : u ≤ b) (hb : b < 0) (hv : v < 0)
    (hsegment : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hfirst : ∀ s ∈ Icc u b,
      (|s|^(a+2)+|v|^a)/(A*|v|^a) ≤ partialV D r (s,v) ∧
      partialV D r (s,v) ≤ A*(|s|^(a+2)+|v|^a)/|v|^a ∧
      |s|^(a+2)/(A*(|s|^(a+2)+|v|^a)*|s|^2) ≤ Omega (s,v)/partialV D r (s,v) ∧
      Omega (s,v)/partialV D r (s,v) ≤ A*|s|^(a+2)/((|s|^(a+2)+|v|^a)*|s|^2) ∧
      |s|/A ≤ r (s,v) ∧ r (s,v) ≤ A*|s|) :
    let X := |u|^(a+2)
    let Y := |v|^a
    (∀ s ∈ Icc u b,
      let Xp := |s|^(a+2)
      let ratio := partialV D r (s,v)/partialV D r (u,v)
      let weight := ratio^2*|Λ| * (Omega (s,v)/partialV D r (s,v))*r (s,v)
      (s,v) ∈ D ∧
      (Xp+Y)/(A^2*(X+Y)) ≤ ratio ∧ ratio ≤ 1 ∧
      |Λ|/A^6*((Xp+Y)*Xp/((X+Y)^2*|s|)) ≤ weight ∧
      weight ≤ |Λ| * A^6*((Xp+Y)*Xp/((X+Y)^2*|s|)) ∧
      (Y ≤ Xp → weight ≤ 4*(|Λ| * A^6)*Xp^2/(X^2*|s|)) ∧
      weight ≤ (|Λ| * A^6)*Xp/((X+Y)*|s|)) ∧
    Y/(A^2*(X+Y)) ≤ partialV D r (b,v)/partialV D r (u,v) ∧
    partialV D r (b,v)/partialV D r (u,v) ≤ 1 := by
  have hu : u < 0 := hub.trans_lt hb
  have hX : 0 < |u|^(a+2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hY : 0 < |v|^a := Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _
  have huMem : u ∈ Icc u b := ⟨le_rfl,hub⟩
  have hbMem : b ∈ Icc u b := ⟨hub,le_rfl⟩
  have hrv : 0 < partialV D r (u,v) :=
    (by positivity : 0 < (|u|^(a+2)+|v|^a)/(A*|v|^a)).trans_le (hfirst u huMem).1
  have hr : ∀ s ∈ Icc u b, 0 ≤ r (s,v) := fun s hs =>
    (div_nonneg (abs_nonneg s) hA.le).trans (hfirst s hs).2.2.2.2.1
  have ratioUpper := fun (s : ℝ) (hs : s ∈ Icc u b) =>
    rr64bW_radiusRatioUpper (s := s) hsol hΛ hub hsegment hr hrv hs
  have ratioLower : ∀ s ∈ Icc u b,
      (|s|^(a+2)+|v|^a)/(A^2*(|u|^(a+2)+|v|^a)) ≤
        partialV D r (s,v)/partialV D r (u,v) := by
    intro s hs
    exact (rr64bW_ratioComparison hA hX
      (Real.rpow_pos_of_pos (abs_pos.mpr (hs.2.trans_lt hb).ne) _) hY
      (hfirst u huMem).1 (hfirst u huMem).2.1 (hfirst s hs).1 (hfirst s hs).2.1).1
  dsimp only
  refine ⟨?_,?_,ratioUpper b hbMem⟩
  · intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hsAbs : 0 < |s| := abs_pos.mpr hs0.ne
    have hXp : 0 < |s|^(a+2) := Real.rpow_pos_of_pos hsAbs _
    have hXpX : |s|^(a+2) ≤ |u|^(a+2) := by
      apply Real.rpow_le_rpow hsAbs.le _ ha
      rw [abs_of_neg hs0,abs_of_neg hu]
      linarith only [hs.1]
    obtain ⟨s0,s1,g0,g1,r0,r1⟩ := hfirst s hs
    obtain ⟨q0,q1,w0,w1⟩ := rr64bW_twoSidedWeight hA hX hXp hY hsAbs (abs_nonneg Λ)
      (hfirst u huMem).1 (hfirst u huMem).2.1 s0 s1 g0 g1 r0 r1
    have wUpper :
        (partialV D r (s,v)/partialV D r (u,v))^2*|Λ| * 
          (Omega (s,v)/partialV D r (s,v))*r (s,v) ≤
          (|Λ| * A^6)*(|s|^(a+2)+|v|^a)*|s|^(a+2)/
            ((|u|^(a+2)+|v|^a)^2*|s|) := by
      convert w1 using 1; ring
    refine ⟨hsegment s hs,q0,ratioUpper s hs,w0,w1,?_,?_⟩
    · intro hdom
      exact (rr64bW_dominantUpper hX hXp.le hY.le hdom hsAbs (by positivity) wUpper).2
    · exact rr64bW_globalUpper hX hXp.le hXpX hY.le hsAbs (by positivity) wUpper
  · apply le_trans _ (ratioLower b hbMem)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg b) _)

end CriticalCollapse.RrChainC
