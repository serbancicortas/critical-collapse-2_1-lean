module

public import CriticalCollapse.Proofs.EpsChainA.DevelopmentGamma
public import CriticalCollapse.Proofs.EpsChainA.C2Mass

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set MeasureTheory

section
variable {Λ R a b eps : ℝ} {psi : ℝ → ℝ}
variable {DB D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
variable (hab : a < b) (hB : IsDoubleNullSolution 2 Λ DB O r phi)
variable (h : IsDevelopment 2 Λ R psi D OE rE phiE)
variable (hCone : ∀ t ∈ Icc a b, (a,t) ∈ DB)
variable (hRange : ∀ t ∈ Icc a b, r (a,t) ∈ Icc (0 : ℝ) R)
variable (hData : ∀ t ∈ Icc a b, psi (r (a,t)) = (1-eps)*phi (a,t))
variable (hPos : ∀ t ∈ Icc a b, 0 < partialV DB r (a,t))
variable (hO : O (a,a) = 1) (hR : r (a,a) = 0) (hPv : partialV DB r (a,a) = 1/2)

include hab hB h hCone hRange hData hPos hO hR hPv in
/-- P:future-non-collapsing-proposition#du-r-epsilon-interior (L2351–2352):
the exact radius integral in every actual area-gauge development of the
source characteristic datum. The point (0,2*r(a,v)) is the same cone point;
the incoming coordinate has unit slope at the initial cone. Initial cone
membership, vertex derivative and mixed-derivative geometry follow from the
full frozen development carrier. -/
theorem development_incomingRadius_integral : ∀ v ∈ Icc a b,
    partialU D rE (0,2*r (a,v)) = -1/2+
      ∫ t in a..v, Λ/2*(2 : ℝ)^(eps*(2-eps))*
        (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t) := by
  have hs := h.2.2.2.2.2.1
  have hc : ∀ t ∈ Icc a b, (0,2*r (a,t)) ∈ D := by
    intro t ht
    exact h.2.2.2.2.1 ⟨rfl,by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
  have hrad := development_initialRadius_derivatives h
  have hgamma := development_gammaFormula hab hB h hCone hRange hData hPos hO hR hPv
  let density := fun t => Λ/2*(2 : ℝ)^(eps*(2-eps))*
    (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t)
  have hid : ∀ t ∈ Icc a b,
      density t = Λ/2*OE (0,2*r (a,t))*rE (0,2*r (a,t))*(2*partialV DB r (a,t)) := by
    intro t ht
    have hx : 2*r (a,t) ∈ Icc (0 : ℝ) (2*R) :=
      ⟨by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
    dsimp only [density]
    rw [mul_assoc (Λ/2) ((2 : ℝ)^(eps*(2-eps)))
      ((O (a,t)/partialV DB r (a,t))^((1-eps)^2)),← (hgamma t ht).2,(hrad _ hx).1]
    ring
  have hr2 : ContDiffOn ℝ 2 rE D := hs.2.2.2.1.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialU D rE) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 hs.2.1
  have hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => partialU D rE (0,2*r (a,t))) (density t) (Icc a b) t := by
    intro t ht
    have hr := GammaCe.trace_hasDerivWithinAt hCone
      (hB.2.2.2.1.differentiableOn (by norm_num) _ (hCone t ht))
    have hh := development_pulledTrace_hasDerivWithinAt h hRange hr
      (hdu.differentiableOn (by norm_num) _ (hc t ht))
    have hp := hc t ht
    have hcomm := DoubleNull.partialU_partialV_comm hr2 hs.2.1 hp
      (Eps290.development_subset_closureInterior h hp)
    have hw := (hs.2.2.2.2.2.2 _ hp).2.1
    have hvu : partialV D (partialU D rE) (0,2*r (a,t)) =
        Λ/2*OE (0,2*r (a,t))*rE (0,2*r (a,t)) := by linarith only [hcomm,hw]
    rw [hvu,← hid t ht] at hh
    exact hh
  have hrc : ContinuousOn (fun t => r (a,t)) (Icc a b) :=
    hB.2.2.2.1.continuousOn.comp (by fun_prop) hCone
  have hpair : ContinuousOn (fun t => ((0 : ℝ),2*r (a,t))) (Icc a b) :=
    continuousOn_const.prodMk (hrc.const_mul 2)
  have hrv : ContinuousOn (fun t => partialV DB r (a,t)) (Icc a b) :=
    (DoubleNull.contDiffOn_partialV (n := 1)
      (hB.2.2.2.1.of_le (by norm_num)) hB.2.1).continuousOn.comp (by fun_prop) hCone
  have hcont : ContinuousOn density (Icc a b) :=
    (((continuousOn_const.mul (hs.2.2.1.continuousOn.comp hpair hc)).mul
      (hs.2.2.2.1.continuousOn.comp hpair hc)).mul
        (hrv.const_mul 2)).congr (fun t ht => hid t ht)
  intro v hv
  have hsub : Icc a v ⊆ Icc a b := Icc_subset_Icc_right hv.2
  have hi : IntervalIntegrable density volume a v :=
    (hcont.mono hsub).intervalIntegrable_of_Icc hv.1
  have hderv : ∀ t ∈ Icc a v,
      HasDerivWithinAt (fun t => partialU D rE (0,2*r (a,t))) (density t) (Icc a v) t :=
    fun t ht => (hd t (hsub ht)).mono hsub
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.1
    (fun t ht => (hderv t ht).continuousWithinAt)
    (fun t ht => (hderv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))) hi
  rw [hR,mul_zero,(development_vertex_normalization h).2.2.2] at he
  change partialU D rE (0,2*r (a,v)) = -1/2+∫ t in a..v, density t
  linarith only [he]

include hab hB h hCone hRange hData hPos hO hR hPv in
/-- P:future-non-collapsing-proposition#hawking-mass-on-c-eps (L2356–2357):
the exact source expansion for the actual model development at its area
labels. The error remains explicitly four times the incoming-radius error;
no radius estimate or future chart identity is assumed. -/
theorem development_hawkingMass_formula : ∀ v ∈ Icc a b,
    hawkingMass Λ D OE rE (0,2*r (a,v)) =
      ((-2+4*(partialU D rE (0,2*r (a,v))+1/2))/(O (a,v)/partialV DB r (a,v)))*
        (2 : ℝ)^(-eps*(2-eps))*(O (a,v)/partialV DB r (a,v))^(eps*(2-eps))-
          Λ*(r (a,v))^2+1 := by
  intro v hv
  have hx : 2*r (a,v) ∈ Icc (0 : ℝ) (2*R) :=
    ⟨by linarith [(hRange v hv).1],by linarith [(hRange v hv).2]⟩
  have hr := development_initialRadius_derivatives h _ hx
  have hg := development_gammaFormula hab hB h hCone hRange hData hPos hO hR hPv v hv
  have hlog : Real.log (OE (0,2*r (a,v))/partialV D rE (0,2*r (a,v))) =
      (1-eps)^2*Real.log (O (a,v)/partialV DB r (a,v))+eps*(2-eps)*Real.log 2 := by
    rw [hr.2.1]
    convert hg.1 using 1
    congr 1
    ring
  have hm := hawkingMass_point_of_logGamma (Lambda := Λ)
    (div_pos (hB.2.2.2.2.2.1 _ (hCone v hv)) (hPos v hv))
    (div_pos (h.2.2.2.2.2.1.2.2.2.2.2.1 _ (h.2.2.2.2.1 ⟨rfl,hx.1,hx.2⟩))
      (by rw [hr.2.1]; norm_num)) hlog
  simpa only [hr.1,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hm

end
end CriticalCollapse.EpsChainA
