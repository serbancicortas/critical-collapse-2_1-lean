module

public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra
public import CriticalCollapse.Proofs.BpChainB.OutgoingRepresentations
public import CriticalCollapse.Proofs.BpChainB.Refined

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-a#absorption (3.2)-(3.3),:
the exact Ray-v identity and the mean value theorem give the actual lapse
and radius-lapse difference bounds. No smallness of Theta is assumed. -/
theorem bpPertA_lapse_difference {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u v gamma : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hv : 0 ≤ v) (hgamma : 0 ≤ gamma)
    (hsegD : ∀ t ∈ Icc 0 v, (u,t) ∈ D) (hsegE : ∀ t ∈ Icc 0 v, (u,t) ∈ E)
    (hrl : ∀ t ∈ Icc 0 v, 0 < rl (u,t)) (hr0 : ∀ t ∈ Icc 0 v, 0 < r0 (u,t))
    (hrvl : ∀ t ∈ Icc 0 v, 0 < partialV D rl (u,t))
    (hrv0 : ∀ t ∈ Icc 0 v, 0 < partialV E r0 (u,t))
    (hmatch : renormLapse D Ol rl (u,0) = renormLapse E O0 r0 (u,0))
    (hupperL : renormLapse D Ol rl (u,v) ≤ 2*gamma)
    (hupper0 : renormLapse E O0 r0 (u,v) ≤ 2*gamma)
    (hradius : r0 (u,v) ≤ |u|) :
    |renormLapse D Ol rl (u,v)-renormLapse E O0 r0 (u,v)| ≤
      2*gamma*thetaIntegralDifference E D r0 phi0 rl phil (u,v) ∧
    |rl (u,v)*renormLapse D Ol rl (u,v)-r0 (u,v)*renormLapse E O0 r0 (u,v)| ≤
      2*gamma*|rl (u,v)-r0 (u,v)| +
        2*|u| *gamma*thetaIntegralDifference E D r0 phi0 rl phil (u,v) := by
  have hlog := bpPertLoc_logGamma_representation hl hb hv hsegD hsegE hrl hr0 hrvl hrv0 hmatch
  have hlogBound : |Real.log (renormLapse D Ol rl (u,v))-Real.log (renormLapse E O0 r0 (u,v))| ≤
      thetaIntegralDifference E D r0 phi0 rl phil (u,v) := by
    rw [hlog]
    exact intervalIntegral.abs_integral_le_integral_abs hv
  have hgL : 0 < renormLapse D Ol rl (u,v) :=
    div_pos (hl.2.2.2.2.2.1 _ (hsegD v ⟨hv,le_rfl⟩)) (hrvl v ⟨hv,le_rfl⟩)
  have hg0 : 0 < renormLapse E O0 r0 (u,v) :=
    div_pos (hb.2.2.2.2.2.1 _ (hsegE v ⟨hv,le_rfl⟩)) (hrv0 v ⟨hv,le_rfl⟩)
  have hdiff := (lapse_difference_le_log hgL hg0).trans
    (mul_le_mul (max_le hupperL hupper0) hlogBound (abs_nonneg _) (by positivity))
  refine ⟨hdiff,?_⟩
  have hrlB : |r0 (u,v)| ≤ |u| := by rw [abs_of_pos (hr0 v ⟨hv,le_rfl⟩)]; exact hradius
  have hprod : |rl (u,v)*renormLapse D Ol rl (u,v)-r0 (u,v)*renormLapse E O0 r0 (u,v)| ≤
      |rl (u,v)-r0 (u,v)| *|renormLapse D Ol rl (u,v)|+
        |r0 (u,v)| *|renormLapse D Ol rl (u,v)-renormLapse E O0 r0 (u,v)| := by
    calc
      _ = |(rl (u,v)-r0 (u,v))*renormLapse D Ol rl (u,v)+
          r0 (u,v)*(renormLapse D Ol rl (u,v)-renormLapse E O0 r0 (u,v))| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_mul] using (abs_add_le
          ((rl (u,v)-r0 (u,v))*renormLapse D Ol rl (u,v))
          (r0 (u,v)*(renormLapse D Ol rl (u,v)-renormLapse E O0 r0 (u,v))))
  rw [abs_of_pos hgL] at hprod
  have h1 := mul_le_mul_of_nonneg_left hupperL (abs_nonneg (rl (u,v)-r0 (u,v)))
  have h2 := mul_le_mul hrlB hdiff (abs_nonneg _) (abs_nonneg u)
  nlinarith only [hprod,h1,h2]

end CriticalCollapse.BpChainB
