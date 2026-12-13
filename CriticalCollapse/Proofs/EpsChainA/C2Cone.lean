module

public import CriticalCollapse.Proofs.EpsChainA.FutureGeometry
public import CriticalCollapse.Proofs.Eps290.RadiusWaveBridge

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set MeasureTheory

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(L2342–2345): Ray-v gives the quotient-lapse derivative for a classical C2
solution. This removes the inherited carrier's unnecessary C3 requirement. -/
theorem solution_logGamma_derivative_c2 {D : Set (ℝ × ℝ)}
    {OmegaSq radius phi : ℝ × ℝ → ℝ} {Lambda u a b : ℝ}
    (hsol : IsDoubleNullSolution 2 Lambda D OmegaSq radius phi)
    (hcone : ∀ y ∈ Icc a b, (u, y) ∈ D)
    (hdRadius : ∀ y ∈ Icc a b, 0 < partialV D radius (u, y))
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt
      (fun y => Real.log (OmegaSq (u, y) / partialV D radius (u, y)))
      (radius (u, x) * (partialV D phi (u, x))^2 / partialV D radius (u, x))
      (Icc a b) x := by
  rcases hsol with ⟨_, huniq, hOmega, hradius, _, hpos, heq⟩
  have hOmega1 : ContDiffOn ℝ 1 OmegaSq D := hOmega.of_le (by norm_num)
  have hradius2 : ContDiffOn ℝ 2 radius D := hradius.of_le (by norm_num)
  have hdRadius1 : ContDiffOn ℝ 1 (partialV D radius) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hradius2 huniq
  let flux : ℝ × ℝ → ℝ := fun p => (OmegaSq p)⁻¹ * partialV D radius p
  have hflux : ContDiffOn ℝ 1 flux D :=
    (hOmega1.inv (fun p hp => (hpos p hp).ne')).mul hdRadius1
  have hp := hcone x hx
  have htrace := GammaCe.trace_hasDerivWithinAt hcone
    (hflux.differentiableOn (by norm_num) (u, x) hp)
  have hRay := (heq (u, x) hp).2.2.2.2
  change partialV D flux (u, x) =
    -((OmegaSq (u, x))⁻¹ * radius (u, x) * partialV D phi (u, x)^2) at hRay
  rw [hRay] at htrace
  have hO : OmegaSq (u, x) ≠ 0 := (hpos (u, x) hp).ne'
  have hR : partialV D radius (u, x) ≠ 0 := (hdRadius x hx).ne'
  have hF : flux (u, x) ≠ 0 := mul_ne_zero (inv_ne_zero hO) hR
  have hlog := (htrace.inv hF).log (inv_ne_zero hF)
  convert hlog using 1
  · funext y
    simp [flux, div_eq_mul_inv, mul_comm]
  · dsimp [flux]
    field_simp


section
variable {DB DE : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
variable {a b eps Lambda : ℝ} (hab : a < b)
variable (hB : IsDoubleNullSolution 2 Lambda DB O r phi)
variable (hE : IsDoubleNullSolution 2 Lambda DE OE rE phiE)
variable (hconeB : ∀ t ∈ Icc a b, (a,t) ∈ DB)
variable (hconeE : ∀ t ∈ Icc a b, (a,t) ∈ DE)
variable (hRadius : ∀ t ∈ Icc a b, rE (a,t) = r (a,t))
variable (hScalar : ∀ t ∈ Icc a b, phiE (a,t) = (1-eps)*phi (a,t))
variable (hPos : ∀ t ∈ Icc a b, 0 < partialV DB r (a,t))
variable (hO : O (a,a) = 1) (hOE : OE (a,a) = 1)
variable (hPv : partialV DB r (a,a) = 1/2)

include hab hB hE hconeB hconeE hRadius hScalar in
/-- Graph node P:non-collapsing-data-on-uepsilon-definition (L2308,L2320):
the two prescribed traces give their actual within-domain tangential
radius and scalar derivative identities already in the C2 solution class. -/
theorem cone_partials_c2 : ∀ t ∈ Icc a b,
    partialV DE rE (a,t) = partialV DB r (a,t) ∧
    partialV DE phiE (a,t) = (1-eps)*partialV DB phi (a,t) := by
  intro t ht
  have hr := GammaCe.trace_hasDerivWithinAt hconeB
    (hB.2.2.2.1.differentiableOn (by norm_num) _ (hconeB t ht))
  have hrE := GammaCe.trace_hasDerivWithinAt hconeE
    (hE.2.2.2.1.differentiableOn (by norm_num) _ (hconeE t ht))
  have hp := (GammaCe.trace_hasDerivWithinAt hconeB
    (hB.2.2.2.2.1.differentiableOn (by norm_num) _ (hconeB t ht))).const_mul (1-eps)
  have hpE := GammaCe.trace_hasDerivWithinAt hconeE
    (hE.2.2.2.2.1.differentiableOn (by norm_num) _ (hconeE t ht))
  exact ⟨(uniqueDiffOn_Icc hab t ht).eq_deriv _ hrE (hr.congr_of_mem hRadius ht),
    (uniqueDiffOn_Icc hab t ht).eq_deriv _ hpE (hp.congr_of_mem hScalar ht)⟩

include hab hB hE hconeB hconeE hRadius hScalar hPos hO hOE hPv in
/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(L2342–2345): both source lapse formulas follow directly for C2
background/future solutions, from their prescribed traces and vertex data. -/
theorem gammaFormulaOnCEps_c2 : ∀ t ∈ Icc a b,
    Real.log (OE (a,t)/partialV DE rE (a,t)) =
      (1-eps)^2*Real.log (O (a,t)/partialV DB r (a,t))+eps*(2-eps)*Real.log 2 ∧
    OE (a,t)/partialV DE rE (a,t) =
      (2 : ℝ)^(eps*(2-eps))*(O (a,t)/partialV DB r (a,t))^((1-eps)^2) := by
  have hd := cone_partials_c2 hab hB hE hconeB hconeE hRadius hScalar
  have hPosE : ∀ t ∈ Icc a b, 0 < partialV DE rE (a,t) := by
    intro t ht
    rw [(hd t ht).1]
    exact hPos t ht
  let T : GammaCe.NonCollapsingConeTrace a b eps := {
    OmegaSq := fun t => O (a,t)
    OmegaEpsSq := fun t => OE (a,t)
    radius := fun t => r (a,t)
    radiusEps := fun t => rE (a,t)
    dRadius := fun t => partialV DB r (a,t)
    dRadiusEps := fun t => partialV DE rE (a,t)
    dPhi := fun t => partialV DB phi (a,t)
    dPhiEps := fun t => partialV DE phiE (a,t)
    hle := hab.le
    hOmegaPos := fun t ht => hB.2.2.2.2.2.1 _ (hconeB t ht)
    hOmegaEpsPos := fun t ht => hE.2.2.2.2.2.1 _ (hconeE t ht)
    hdRadiusPos := hPos
    hdRadiusEpsPos := hPosE
    hradius := hRadius
    hdRadius := fun t ht => (hd t ht).1
    hscale := fun t ht => (hd t ht).2
    hbase := fun t ht => solution_logGamma_derivative_c2 hB hconeB hPos ht
    hperturbed := fun t ht => solution_logGamma_derivative_c2 hE hconeE hPosE ht
    hOmegaVertex := hO
    hOmegaEpsVertex := hOE
    hdRadiusVertex := hPv }
  intro t ht
  have hlog := GammaCe.gammaFormulaOnCEps_actual T t ht
  refine ⟨hlog,?_⟩
  exact Eps290.gammaScaling_of_log
    (div_pos (hB.2.2.2.2.2.1 _ (hconeB t ht)) (hPos t ht))
    (div_pos (hE.2.2.2.2.2.1 _ (hconeE t ht)) (hPosE t ht)) hlog

include hab hB hE hconeB hconeE hRadius hScalar hPos hO hOE hPv in
/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2351–2352): the actual wave integral holds in the source C2 development
class. The vertex derivative is derived from the regular centre's zero
radius/mass and the prescribed lapse; only within-domain partials occur. -/
theorem incomingRadius_integral_c2
    (hr0 : rE (a,a) = 0) (hm0 : hawkingMass Lambda DE OE rE (a,a) = 0)
    (hClosure : ∀ t ∈ Icc a b, (a,t) ∈ closure (interior DE)) :
    ∀ v ∈ Icc a b,
      partialU DE rE (a,v) = -1/2+
        ∫ t in a..v, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t) := by
  have hd := cone_partials_c2 hab hB hE hconeB hconeE hRadius hScalar
  have hga := gammaFormulaOnCEps_c2 hab hB hE hconeB hconeE hRadius hScalar hPos hO hOE hPv
  have hdr : partialV DE rE (a,a) = 1/2 :=
    ((hd a ⟨le_rfl,hab.le⟩).1).trans hPv
  have hvertex : partialU DE rE (a,a) = -1/2 := by
    simp only [hawkingMass,hOE,hdr,hr0,inv_one,zero_pow (by omega : 2 ≠ 0),
      mul_zero,sub_zero] at hm0
    linarith only [hm0]
  let density := fun t => Lambda/2*(2 : ℝ)^(eps*(2-eps))*
    (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t)
  have hid : ∀ t ∈ Icc a b, density t = Lambda/2*OE (a,t)*rE (a,t) := by
    intro t ht
    have hh := (hga t ht).2
    rw [(hd t ht).1] at hh
    have hOm := (div_eq_iff (hPos t ht).ne').mp hh
    dsimp only [density]
    rw [hOm,hRadius t ht]
    ring
  have hr2 : ContDiffOn ℝ 2 rE DE := hE.2.2.2.1.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialU DE rE) DE :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 hE.2.1
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => partialU DE rE (a,t))
      (density t) (Icc a b) t := by
    intro t ht
    have hp := hconeE t ht
    have hh := GammaCe.trace_hasDerivWithinAt hconeE (hdu.differentiableOn (by norm_num) _ hp)
    have hc := DoubleNull.partialU_partialV_comm hr2 hE.2.1 hp (hClosure t ht)
    have hw := (hE.2.2.2.2.2.2 _ hp).2.1
    rw [hid t ht]
    convert hh using 1
    linarith only [hc,hw]
  have hcont : ContinuousOn density (Icc a b) := by
    have hpair : ContinuousOn (fun t : ℝ => (a,t)) (Icc a b) := by fun_prop
    exact ((continuousOn_const.mul (hE.2.2.1.continuousOn.comp hpair hconeE)).mul
      (hE.2.2.2.1.continuousOn.comp hpair hconeE)).congr (fun t ht => hid t ht)
  intro v hv
  have hsub : Icc a v ⊆ Icc a b := Icc_subset_Icc_right hv.2
  have hi : IntervalIntegrable density volume a v :=
    (hcont.mono hsub).intervalIntegrable_of_Icc hv.1
  have hderv : ∀ t ∈ Icc a v, HasDerivWithinAt (fun t => partialU DE rE (a,t))
      (density t) (Icc a v) t := fun t ht => (hder t (hsub ht)).mono hsub
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.1
    (fun t ht => (hderv t ht).continuousWithinAt)
    (fun t ht => (hderv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))) hi
  rw [hvertex] at he
  change partialU DE rE (a,v) = -1/2+∫ t in a..v, density t
  linarith only [he]

end
end CriticalCollapse.EpsChainA
