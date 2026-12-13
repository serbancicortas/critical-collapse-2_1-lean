module

public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC,: the actual incoming primitive
b_lambda is uniformly Lipschitz in height on the fixed compact regular
rectangle. This derives the bound from solution regularity, without assuming
an expansion or an outgoing derivative of b_lambda. -/
theorem bpPertLoc_blueshift_lipschitz {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L u0 uTop sigma : ℝ}
    (hL : 0 ≤ L) (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hu : u0 ≤ uTop) (hv : 0 ≤ sigma)
    (hKD : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ D)
    (hrv : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, partialV D r q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma,
      |coneB L u0 D O r q-coneB L u0 D O r (q.1,0)| ≤ C*q.2 := by
  let R := Icc u0 uTop ×ˢ Icc 0 sigma
  let F := fun q => r q*renormLapse D O r q
  have hFc1 : ContDiffOn ℝ 1 F R := by
    have hO := (hs.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono hKD
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).mono hKD
    exact (hs.2.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3) |>.mono hKD).mul (hO.div hdv hrv)
  obtain ⟨K,hK⟩ := hFc1.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc u0 uTop).prod (convex_Icc 0 sigma)) (isCompact_Icc.prod isCompact_Icc)
  let B := (L/2)*(uTop-u0)*(K : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B+1,by positivity,?_⟩
  intro q hq
  have hqv := hq.2.1
  have hseg : ∀ t ∈ Icc u0 q.1, (t,q.2) ∈ R := fun t ht =>
    ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
  have hseg0 : ∀ t ∈ Icc u0 q.1, (t,(0 : ℝ)) ∈ R := fun t ht =>
    ⟨⟨ht.1,ht.2.trans hq.1.2⟩,le_rfl,hv⟩
  have htrace := hFc1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have htrace0 := hFc1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg0
  have hdiff : ∀ t ∈ Icc u0 q.1, |F (t,q.2)-F (t,0)| ≤ (K : ℝ)*q.2 := by
    intro t ht
    have hh := hK.dist_le_mul (t,q.2) (hseg t ht) (t,0) (hseg0 t ht)
    simpa only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hq.2.1,
      max_eq_right hq.2.1] using hh
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u0) (b := q.1) (f := fun t => F (t,q.2)-F (t,0)) (C := (K : ℝ)*q.2)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hdiff t ⟨(uIoc_of_le hq.1.1 ▸ ht).1.le,(uIoc_of_le hq.1.1 ▸ ht).2⟩)
  have heq : coneB L u0 D O r q-coneB L u0 D O r (q.1,0) =
      (L/2)*∫ t in u0..q.1, (F (t,q.2)-F (t,0)) := by
    have hdef (z : ℝ × ℝ) : coneB L u0 D O r z = (L/2)*∫ t in u0..z.1, F (t,z.2) := by
      rw [coneB,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only [F]
      ring
    change ContinuousOn (fun t => F (t,q.2)) (Icc u0 q.1) at htrace
    change ContinuousOn (fun t => F (t,0)) (Icc u0 q.1) at htrace0
    rw [hdef q,hdef (q.1,0),intervalIntegral.integral_sub
      (htrace.intervalIntegrable_of_Icc (μ := volume) hq.1.1)
      (htrace0.intervalIntegrable_of_Icc (μ := volume) hq.1.1)]
    ring
  rw [heq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ L/2)]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hq.1.1)] at hint
  have h1 := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ L/2)
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hq.1.2 u0)
    (show 0 ≤ (L/2)*(K : ℝ)*q.2 by positivity)
  dsimp only [B]
  nlinarith only [h1,h2,hq.2.1]

end CriticalCollapse.BpChainB
