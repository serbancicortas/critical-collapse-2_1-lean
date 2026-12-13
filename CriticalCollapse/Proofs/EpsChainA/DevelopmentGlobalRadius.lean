module

public import CriticalCollapse.Proofs.EpsChainA.DevelopmentGlobalGamma
public import CriticalCollapse.Proofs.EpsChainA.C2Mass

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set MeasureTheory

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

include hab hB h hCone hRange hData hPos hGammaVertex hR in
/-- P:future-non-collapsing-proposition#du-r-epsilon-exterior (L2353–2354):
the exact radius integral in every actual area-gauge development of the
source characteristic datum. The point (0,2*r(u,v)) is the same cone point;
the incoming coordinate has unit slope at the initial cone. Initial cone
membership, vertex derivative and mixed-derivative geometry follow from the
full frozen development carrier. -/
theorem development_incomingRadius_integral_onCone : ∀ v ∈ Icc a b,
    partialU D rE (0,2*r (u,v)) = -1/2+
      ∫ t in a..v, Λ/2*(2 : ℝ)^(eps*(2-eps))*
        (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t) := by
  have hs := h.2.2.2.2.2.1
  have hc : ∀ t ∈ Icc a b, (0,2*r (u,t)) ∈ D := by
    intro t ht
    exact h.2.2.2.2.1 ⟨rfl,by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
  have hrad := development_initialRadius_derivatives h
  have hgamma := development_gammaFormula_onCone hab hB h hCone hRange hData hPos hGammaVertex hR
  let density := fun t => Λ/2*(2 : ℝ)^(eps*(2-eps))*
    (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t)
  have hid : ∀ t ∈ Icc a b,
      density t = Λ/2*OE (0,2*r (u,t))*rE (0,2*r (u,t))*(2*partialV DB r (u,t)) := by
    intro t ht
    have hx : 2*r (u,t) ∈ Icc (0 : ℝ) (2*R) :=
      ⟨by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
    dsimp only [density]
    rw [mul_assoc (Λ/2) ((2 : ℝ)^(eps*(2-eps)))
      ((O (u,t)/partialV DB r (u,t))^((1-eps)^2)),← (hgamma t ht).2,(hrad _ hx).1]
    ring
  have hr2 : ContDiffOn ℝ 2 rE D := hs.2.2.2.1.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialU D rE) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 hs.2.1
  have hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => partialU D rE (0,2*r (u,t))) (density t) (Icc a b) t := by
    intro t ht
    have hr := GammaCe.trace_hasDerivWithinAt hCone
      (hB.2.2.2.1.differentiableOn (by norm_num) _ (hCone t ht))
    have hh := development_pulledTrace_hasDerivWithinAt h hRange hr
      (hdu.differentiableOn (by norm_num) _ (hc t ht))
    have hp := hc t ht
    have hcomm := DoubleNull.partialU_partialV_comm hr2 hs.2.1 hp
      (Eps290.development_subset_closureInterior h hp)
    have hw := (hs.2.2.2.2.2.2 _ hp).2.1
    have hvu : partialV D (partialU D rE) (0,2*r (u,t)) =
        Λ/2*OE (0,2*r (u,t))*rE (0,2*r (u,t)) := by linarith only [hcomm,hw]
    rw [hvu,← hid t ht] at hh
    exact hh
  have hrc : ContinuousOn (fun t => r (u,t)) (Icc a b) :=
    hB.2.2.2.1.continuousOn.comp (by fun_prop) hCone
  have hpair : ContinuousOn (fun t => ((0 : ℝ),2*r (u,t))) (Icc a b) :=
    continuousOn_const.prodMk (hrc.const_mul 2)
  have hrv : ContinuousOn (fun t => partialV DB r (u,t)) (Icc a b) :=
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
      HasDerivWithinAt (fun t => partialU D rE (0,2*r (u,t))) (density t) (Icc a v) t :=
    fun t ht => (hd t (hsub ht)).mono hsub
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.1
    (fun t ht => (hderv t ht).continuousWithinAt)
    (fun t ht => (hderv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))) hi
  rw [hR,mul_zero,(development_vertex_normalization h).2.2.2] at he
  change partialU D rE (0,2*r (u,v)) = -1/2+∫ t in a..v, density t
  linarith only [he]

include hab hB h hCone hRange hData hPos hGammaVertex hR in
/-- P:future-non-collapsing-proposition#hawking-mass-on-c-eps (L2356–2357):
the exact source expansion for the actual model development at its area
labels. The error remains explicitly four times the incoming-radius error;
no radius estimate or future chart identity is assumed. -/
theorem development_hawkingMass_formula_onCone : ∀ v ∈ Icc a b,
    hawkingMass Λ D OE rE (0,2*r (u,v)) =
      ((-2+4*(partialU D rE (0,2*r (u,v))+1/2))/(O (u,v)/partialV DB r (u,v)))*
        (2 : ℝ)^(-eps*(2-eps))*(O (u,v)/partialV DB r (u,v))^(eps*(2-eps))-
          Λ*(r (u,v))^2+1 := by
  intro v hv
  have hx : 2*r (u,v) ∈ Icc (0 : ℝ) (2*R) :=
    ⟨by linarith [(hRange v hv).1],by linarith [(hRange v hv).2]⟩
  have hr := development_initialRadius_derivatives h _ hx
  have hg := development_gammaFormula_onCone hab hB h hCone hRange hData hPos hGammaVertex hR v hv
  have hlog : Real.log (OE (0,2*r (u,v))/partialV D rE (0,2*r (u,v))) =
      (1-eps)^2*Real.log (O (u,v)/partialV DB r (u,v))+eps*(2-eps)*Real.log 2 := by
    rw [hr.2.1]
    convert hg.1 using 1
    congr 1
    ring
  have hm := hawkingMass_point_of_logGamma (Lambda := Λ)
    (div_pos (hB.2.2.2.2.2.1 _ (hCone v hv)) (hPos v hv))
    (div_pos (h.2.2.2.2.2.1.2.2.2.2.2.1 _ (h.2.2.2.2.1 ⟨rfl,hx.1,hx.2⟩))
      (by rw [hr.2.1]; norm_num)) hlog
  simpa only [hr.1,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hm

include hab hB h hCone hRange hData hPos hGammaVertex hR in
/-- P:future-non-collapsing-proposition#du-r-epsilon-exterior (L2353–2354):
the actual model incoming radius is transported between any two ordered
source labels on the cone, including across V=0. -/
theorem development_incomingRadius_between {s : ℝ} (hs : s ∈ Icc a b) :
    ∀ v ∈ Icc s b,
      partialU D rE (0,2*r (u,v)) = partialU D rE (0,2*r (u,s))+
        ∫ t in s..v, Λ/2*(2 : ℝ)^(eps*(2-eps))*
          (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t) := by
  have hsol := h.2.2.2.2.2.1
  have hc : ∀ t ∈ Icc a b, (0,2*r (u,t)) ∈ D := by
    intro t ht
    exact h.2.2.2.2.1 ⟨rfl,by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
  have hrad := development_initialRadius_derivatives h
  have hgamma := development_gammaFormula_onCone hab hB h hCone hRange hData hPos hGammaVertex hR
  let density := fun t => Λ/2*(2 : ℝ)^(eps*(2-eps))*
    (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t)
  have hid : ∀ t ∈ Icc a b,
      density t = Λ/2*OE (0,2*r (u,t))*rE (0,2*r (u,t))*(2*partialV DB r (u,t)) := by
    intro t ht
    have hx : 2*r (u,t) ∈ Icc (0 : ℝ) (2*R) :=
      ⟨by linarith [(hRange t ht).1],by linarith [(hRange t ht).2]⟩
    dsimp only [density]
    rw [mul_assoc (Λ/2) ((2 : ℝ)^(eps*(2-eps)))
      ((O (u,t)/partialV DB r (u,t))^((1-eps)^2)),← (hgamma t ht).2,(hrad _ hx).1]
    ring
  have hrc : ContinuousOn (fun t => r (u,t)) (Icc a b) :=
    hB.2.2.2.1.continuousOn.comp (by fun_prop) hCone
  have hpair : ContinuousOn (fun t => ((0 : ℝ),2*r (u,t))) (Icc a b) :=
    continuousOn_const.prodMk (hrc.const_mul 2)
  have hrv : ContinuousOn (fun t => partialV DB r (u,t)) (Icc a b) :=
    (DoubleNull.contDiffOn_partialV (n := 1)
      (hB.2.2.2.1.of_le (by norm_num)) hB.2.1).continuousOn.comp (by fun_prop) hCone
  have hcont : ContinuousOn density (Icc a b) :=
    (((continuousOn_const.mul (hsol.2.2.1.continuousOn.comp hpair hc)).mul
      (hsol.2.2.2.1.continuousOn.comp hpair hc)).mul
        (hrv.const_mul 2)).congr (fun t ht => hid t ht)
  have hInt := development_incomingRadius_integral_onCone hab hB h hCone hRange hData hPos hGammaVertex hR
  intro v hv
  have hav : a ≤ v := hs.1.trans hv.1
  have hi0 : IntervalIntegrable density volume a s :=
    (hcont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hi1 : IntervalIntegrable density volume s v :=
    (hcont.mono (Icc_subset_Icc hs.1 hv.2)).intervalIntegrable_of_Icc hv.1
  have he := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
  rw [hInt v ⟨hav,hv.2⟩,hInt s hs]
  change -1/2+(∫ t in a..v, density t) = -1/2+(∫ t in a..s, density t)+(∫ t in s..v, density t)
  linarith only [he]

end
end CriticalCollapse.EpsChainA
