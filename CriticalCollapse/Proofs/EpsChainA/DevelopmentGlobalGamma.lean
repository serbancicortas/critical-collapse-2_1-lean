module

public import CriticalCollapse.Proofs.EpsChainA.DevelopmentGamma

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

section
variable {Λ R u a b eps : ℝ} {psi : ℝ → ℝ}
variable {DB D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
variable (hab : a < b) (hB : IsDoubleNullSolution 2 Λ DB O r phi)
variable (h : IsDevelopment 2 Λ R psi D OE rE phiE)
variable (hCone : ∀ t ∈ Icc a b, (u,t) ∈ DB)
variable (hRange : ∀ t ∈ Icc a b, r (u,t) ∈ Icc (0 : ℝ) R)
variable (hData : ∀ t ∈ Icc a b, psi (r (u,t)) = (1-eps)*phi (u,t))
variable (hPos : ∀ t ∈ Icc a b, 0 < partialV DB r (u,t))
variable (hGammaVertex : O (u,a)/partialV DB r (u,a) = 2) (hR : r (u,a) = 0)

include hab hB h hCone hRange hData in
/-- Definition 6.1 scalar data (L2308,L2320,L2330): their first tangential
jet in the actual area-gauge development is derived by the chain rule. -/
theorem development_scaledScalar_derivative_onCone : ∀ t ∈ Icc a b,
    partialV D phiE (0,2*r (u,t))*(2*partialV DB r (u,t)) =
      (1-eps)*partialV DB phi (u,t) := by
  intro t ht
  have hp : (0,2*r (u,t)) ∈ initialCone R :=
    ⟨rfl,by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
  have hc := h.2.2.2.2.1 hp
  have hr := GammaCe.trace_hasDerivWithinAt hCone
    (hB.2.2.2.1.differentiableOn (by norm_num) _ (hCone t ht))
  have hd := development_pulledTrace_hasDerivWithinAt h hRange hr
    (h.2.2.2.2.2.1.2.2.2.2.1.differentiableOn (by norm_num) _ hc)
  have hb := (GammaCe.trace_hasDerivWithinAt hCone
    (hB.2.2.2.2.1.differentiableOn (by norm_num) _ (hCone t ht))).const_mul (1-eps)
  have he : ∀ s ∈ Icc a b, phiE (0,2*r (u,s)) = (1-eps)*phi (u,s) := by
    intro s hs
    have hp' : (0,2*r (u,s)) ∈ initialCone R :=
      ⟨rfl,by linarith [(hRange s hs).1],by linarith [(hRange s hs).2]⟩
    have hh := (h.2.2.2.2.2.2.2.2 (0,2*r (u,s)) hp').2
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh.trans
      (by simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hData s hs)
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd (hb.congr_of_mem he ht)

include hab hB h hCone hRange hData hPos hGammaVertex hR in
/-- P:future-non-collapsing-proposition#gamma-formula-on-c-eps (L2342–2345):
the actual frozen development, evaluated at its area label 2*r(u,t), has
the source gamma scaling. Its vertex normalization and scalar jet are
proved from IsDevelopment. The cone starts at an arbitrary source label,
so the same statement covers the whole barred cone, including V=0. -/
theorem development_gammaFormula_onCone : ∀ t ∈ Icc a b,
    Real.log (2*OE (0,2*r (u,t))) =
      (1-eps)^2*Real.log (O (u,t)/partialV DB r (u,t))+eps*(2-eps)*Real.log 2 ∧
    2*OE (0,2*r (u,t)) =
      (2 : ℝ)^(eps*(2-eps))*(O (u,t)/partialV DB r (u,t))^((1-eps)^2) := by
  have hs := h.2.2.2.2.2.1
  have hc : ∀ v ∈ Icc (0 : ℝ) (2*R), (0,v) ∈ D :=
    fun v hv => h.2.2.2.2.1 ⟨rfl,hv.1,hv.2⟩
  have hpv := development_initialRadius_derivatives h
  have hscale := development_scaledScalar_derivative_onCone hab hB h hCone hRange hData
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun t => Real.log (2*OE (0,2*r (u,t))))
      ((1-eps)^2*(r (u,t)*(partialV DB phi (u,t))^2/partialV DB r (u,t)))
      (Icc a b) t := by
    intro t ht
    have hx : 2*r (u,t) ∈ Icc (0 : ℝ) (2*R) :=
      ⟨by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
    have hlog := solution_logGamma_derivative_c2 hs hc
      (fun v hv => by rw [(hpv v hv).2.1]; norm_num) hx
    have hr := GammaCe.trace_hasDerivWithinAt hCone
      (hB.2.2.2.1.differentiableOn (by norm_num) _ (hCone t ht))
    have hm : MapsTo (fun s => 2*r (u,s)) (Icc a b) (Icc 0 (2*R)) :=
      fun s hs => ⟨by linarith [(hRange s hs).1],by linarith [(hRange s hs).2]⟩
    have hh := hlog.comp t (hr.const_mul 2) hm
    have he : ∀ s ∈ Icc a b,
        Real.log (OE (0,2*r (u,s))/partialV D rE (0,2*r (u,s))) =
          Real.log (2*OE (0,2*r (u,s))) := by
      intro s hs
      rw [(hpv _ ⟨by linarith [(hRange s hs).1],by linarith [(hRange s hs).2]⟩).2.1]
      congr 1
      ring
    have hvalue : (rE (0,2*r (u,t))*(partialV D phiE (0,2*r (u,t)))^2 /
        partialV D rE (0,2*r (u,t)))*(2*partialV DB r (u,t)) =
        (1-eps)^2*(r (u,t)*(partialV DB phi (u,t))^2/partialV DB r (u,t)) := by
      rw [(hpv _ hx).1,(hpv _ hx).2.1]
      have hn := (hPos t ht).ne'
      have hphi : partialV D phiE (0,2*r (u,t)) =
          ((1-eps)*partialV DB phi (u,t))/(2*partialV DB r (u,t)) :=
        (eq_div_iff (mul_ne_zero (by norm_num) hn)).mpr (hscale t ht)
      rw [hphi]
      field_simp
    rw [hvalue] at hh
    exact hh.congr_of_mem (fun s hs => (he s hs).symm) ht
  have hderg : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun t => (1-eps)^2*Real.log (O (u,t)/partialV DB r (u,t))+eps*(2-eps)*Real.log 2)
      ((1-eps)^2*(r (u,t)*(partialV DB phi (u,t))^2/partialV DB r (u,t))) (Icc a b) t := by
    intro t ht
    exact ((solution_logGamma_derivative_c2 hB hCone hPos ht).const_mul _).add_const _
  have heq := eq_of_has_deriv_right_eq
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (hderg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => (hder t ht).continuousWithinAt)
    (fun t ht => (hderg t ht).continuousWithinAt)
    (show Real.log (2*OE (0,2*r (u,a))) =
      (1-eps)^2*Real.log (O (u,a)/partialV DB r (u,a))+eps*(2-eps)*Real.log 2 by
      rw [hR,mul_zero,(development_vertex_normalization h).1,hGammaVertex]
      norm_num
      ring)
  intro t ht
  refine ⟨heq t ht,?_⟩
  exact Eps290.gammaScaling_of_log
    (div_pos (hB.2.2.2.2.2.1 _ (hCone t ht)) (hPos t ht))
    (mul_pos (by norm_num) (hs.2.2.2.2.2.1 _ (hc _
      ⟨by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩))) (heq t ht)

end
end CriticalCollapse.EpsChainA
