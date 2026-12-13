module

public import CriticalCollapse.Proofs.Ria279.C2SecondTransport

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull Rij276

/-- R63B-4 K5b (RR-63B-STEPS §5.2). The radius-weighted second scalar
jet can start at the clipped cone or at the centre. Its boundary value
is retained, and the integration uses only the closed incoming segment. -/
theorem r63b4_clippedSecondScalarTransport {G : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {u v a M J T : ℝ}
    (hG : UniqueDiffOn ℝ G) (hr : ContDiffOn ℝ 3 r G) (hf : ContDiffOn ℝ 3 f G)
    (hR : 0 < r (u,v)) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hgap : v-u ≤ 4*r (u,v)) :
    let b := min v a
    let w := fun q => Real.sqrt (r q)*partialV G (partialV G f) q
    u ≤ b →
    (∀ s ∈ Icc u b, (s,v) ∈ G) →
    (∀ s ∈ Ioo u b, 0 < r (s,v)) →
    |w (b,v)| ≤ J*r (u,v)*Real.sqrt (r (u,v))*T →
    (∀ s ∈ Ioo u b, |partialU G w (s,v)| ≤ M*Real.sqrt (r (u,v))*T) →
    |partialV G (partialV G f) (u,v)| ≤ (J+4*M)*r (u,v)*T := by
  intro b w hub hseg hrpos htrace hbulk
  have hfv := contDiffOn_partialV (n := 2) hf hG
  have hfvv := contDiffOn_partialV (n := 1) hfv hG
  have hcont : ContinuousOn (fun s => w (s,v)) (Icc u b) :=
    ((hr.continuousOn.comp (by fun_prop) hseg).sqrt).mul
      (hfvv.continuousOn.comp (by fun_prop) hseg)
  have hdiff (s : ℝ) (hs : s ∈ Ioo u b) : DifferentiableWithinAt ℝ w G (s,v) := by
    have hq := hseg s ⟨hs.1.le,hs.2.le⟩
    exact ((hr.differentiableOn (by norm_num) _ hq).sqrt (hrpos s hs).ne').mul
      (hfvv.differentiableOn (by norm_num) _ hq)
  have hder (s : ℝ) (hs : s ∈ Ioo u b) :
      HasDerivAt (fun t => w (t,v)) (partialU G w (s,v)) s := by
    have hline : HasDerivWithinAt (fun t : ℝ => (t,v)) ((1:ℝ),0) (Icc u b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    have h := (hdiff s hs).hasFDerivWithinAt.comp_hasDerivWithinAt s hline hseg
    exact h.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hI₀ := norm_sub_le_integral_of_norm_deriv_le_of_le hub hcont
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s hs => by rw [(hder s hs).deriv,Real.norm_eq_abs]; exact hbulk s hs)
    intervalIntegrable_const
  have hI : |w (u,v)-w (b,v)| ≤ (b-u)*(M*Real.sqrt (r (u,v))*T) := by
    simpa only [Real.norm_eq_abs,abs_sub_comm,intervalIntegral.integral_const,smul_eq_mul] using hI₀
  have hlen : b-u ≤ 4*r (u,v) := (sub_le_sub_right (min_le_left v a) u).trans hgap
  have hC : 0 ≤ M*Real.sqrt (r (u,v))*T := by positivity
  have hsub : |w (u,v)-w (b,v)| ≤ (4*r (u,v))*(M*Real.sqrt (r (u,v))*T) :=
    hI.trans (mul_le_mul_of_nonneg_right hlen hC)
  have hvalue : |w (u,v)| ≤ Real.sqrt (r (u,v))*((J+4*M)*r (u,v)*T) := by
    calc
      _ ≤ |w (u,v)-w (b,v)|+|w (b,v)| := by
        simpa only [sub_add_cancel] using abs_add_le (w (u,v)-w (b,v)) (w (b,v))
      _ ≤ _ := (add_le_add hsub htrace).trans_eq (by ring)
  dsimp only [w] at hvalue
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hvalue
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hR)).mp hvalue

end CriticalCollapse.Prio7
