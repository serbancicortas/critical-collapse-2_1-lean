module

public import CriticalCollapse.Proofs.Ria279.WeightedSecondFormula
public import CriticalCollapse.Proofs.Rij276.NullMajorants

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Rij276

/-- K5b incoming transport with an off-centre endpoint. Both endpoint
and bulk estimates use the radius and power weight of the observation
point. The upper limit is the clipped cone, so the length is at most
four times the radius from the source gap comparison. -/
theorem r63b4_weightedSecondIncomingBound {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u b v B C T : ℝ} (hub : u ≤ b) (hbv : b ≤ v)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hseg : ∀ t ∈ Icc u b, (t,v) ∈ D) (hpos : ∀ t ∈ Icc u b, 0 < r (t,v))
    (hgap : v-u ≤ 4*r (u,v)) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    let w₂ := partialV D (partialV D (fun q => Real.sqrt (r q)*f q))
    |w₂ (b,v)| ≤ C*r (u,v)*Real.sqrt (r (u,v))*T →
    (∀ t ∈ Ioo u b, |partialU D w₂ (t,v)| ≤ B*Real.sqrt (r (u,v))*T) →
    |w₂ (u,v)| ≤ (C+4*B)*r (u,v)*Real.sqrt (r (u,v))*T := by
  intro w₂ hBoundary hBulk
  have hDiff (t : ℝ) (ht : t ∈ Icc u b) : ContDiffWithinAt ℝ 1 w₂ D (t,v) := by
    have hp := hseg t ht
    have hW : ContDiffWithinAt ℝ 3 (fun q => Real.sqrt (r q)*f q) D (t,v) :=
      ((hr _ hp).sqrt (hpos t ht).ne').mul (hf _ hp)
    have hWv : ContDiffWithinAt ℝ 2 (partialV D (fun q => Real.sqrt (r q)*f q)) D (t,v) :=
      hW.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) hp
    exact hWv.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) hp
  have hCont : ContinuousOn (fun t => w₂ (t,v)) (Icc u b) := by
    intro t ht
    have hPath : ContinuousWithinAt (fun x : ℝ => (x,v)) (Icc u b) t := by fun_prop
    exact (hDiff t ht).continuousWithinAt.comp (f := fun x : ℝ => (x,v)) hPath hseg
  have hDer (t : ℝ) (ht : t ∈ Ioo u b) :
      HasDerivAt (fun s => w₂ (s,v)) (partialU D w₂ (t,v)) t := by
    have hPath : HasDerivWithinAt (fun s => (s,v)) ((1:ℝ),0) (Icc u b) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    have hDiff' := (hDiff t (Ioo_subset_Icc_self ht)).differentiableWithinAt one_ne_zero
    exact (hDiff'.hasFDerivWithinAt.comp_hasDerivWithinAt t hPath hseg).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hFTC := norm_sub_le_integral_of_norm_deriv_le_of_le hub hCont
    (fun t ht => (hDer t ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by rw [(hDer t ht).deriv,Real.norm_eq_abs]; exact hBulk t ht)
    (show IntervalIntegrable (fun _ : ℝ => B*Real.sqrt (r (u,v))*T) volume u b from
      intervalIntegrable_const)
  simp only [Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] at hFTC
  rw [abs_sub_comm] at hFTC
  have hl : b-u ≤ 4*r (u,v) := (sub_le_sub_right hbv _).trans hgap
  have hLen := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ B*Real.sqrt (r (u,v))*T by positivity)
  have hTriangle := abs_add_le (w₂ (u,v)-w₂ (b,v)) (w₂ (b,v))
  rw [sub_add_cancel] at hTriangle
  linarith only [hTriangle,hFTC,hBoundary,hLen]

end CriticalCollapse.RrChainA
