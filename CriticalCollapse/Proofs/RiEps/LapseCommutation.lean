module

public import CriticalCollapse.Proofs.RiEps.ScalarCommutation
public import CriticalCollapse.Proofs.RiEps.BackgroundHigherU

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.5, U5): the second-u
log-lapse jet obeys the differentiated lapse equation. This follows
from the primitive C3 solution and the within-domain commutations,
including the centre; no third-order equation is assumed. -/
theorem lapse_secondU_transport_equation
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D (partialU D (fun q => Real.log (O q)))) p =
      -partialU D (partialU D phi) p*partialV D phi p-
      partialU D phi p*partialU D (partialV D phi) p+(Lambda/2)*partialU D O p := by
  let L := fun q => Real.log (O q)
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hLU : ContDiffOn ℝ 2 (partialU D L) D := contDiffOn_partialU hL hs.2.1
  have hf2 : ContDiffOn ℝ 2 phi D := hs.2.2.2.2.1.of_le (by norm_num)
  have hswap : EqOn (partialU D (partialV D L)) (partialV D (partialU D L)) D :=
    fun q hq => partialU_partialV_comm (hL.of_le (by norm_num)) hs.2.1 hq (hclosure hq)
  have hthird : partialV D (partialU D (partialU D L)) p =
      partialU D (partialU D (partialV D L)) p := by
    rw [partialU_congr hswap hp]
    exact (partialU_partialV_comm hLU hs.2.1 hp (hclosure hp)).symm
  have heq : EqOn (partialU D (partialV D L))
      (fun q => -partialU D phi q*partialV D phi q+(Lambda/2)*O q) D := by
    intro q hq
    have H := (hs.2.2.2.2.2.2 q hq).2.2.1
    dsimp only [L]
    linarith only [H]
  have dpu := differentiableWithinAt_partialU hf2 hs.2.1 hp
  have dpv := differentiableWithinAt_partialV hf2 hs.2.1 hp
  have dO := (hs.2.2.1.differentiableOn (by norm_num)) p hp
  have H := partialU_eq_of_hasFDerivWithinAt
    ((dpu.hasFDerivWithinAt.neg.mul dpv.hasFDerivWithinAt).add
      (dO.hasFDerivWithinAt.const_mul (Lambda/2))) (hs.2.1 p hp)
  change partialU D (fun q => -partialU D phi q*partialV D phi q+(Lambda/2)*O q) p = _ at H
  rw [hthird,partialU_congr heq hp,H]
  simp only [add_apply,smul_apply,smul_eq_mul,neg_apply]
  change (-partialU D phi p*partialU D (partialV D phi) p+
    partialV D phi p*(-partialU D (partialU D phi) p))+(Lambda/2)*partialU D O p = _
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.2, U2): the mixed third
radius jet is the derivative of the primitive radius wave equation.
Both the uuv and vuu readings use the frozen within-domain operators. -/
theorem radius_secondU_transport_equation
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialV D r)) p =
      (Lambda/2)*(partialU D O p*r p+O p*partialU D r p) ∧
    partialV D (partialU D (partialU D r)) p =
      (Lambda/2)*(partialU D O p*r p+O p*partialU D r p) := by
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr3 hs.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have heq : EqOn (partialU D (partialV D r)) (fun q => (Lambda/2)*O q*r q) D := by
    intro q hq
    have H := (hs.2.2.2.2.2.2 q hq).2.1
    linarith only [H]
  have dO := (hs.2.2.1.differentiableOn (by norm_num)) p hp
  have dr := (hr3.differentiableOn (by norm_num)) p hp
  have H := partialU_eq_of_hasFDerivWithinAt
    ((dO.hasFDerivWithinAt.const_mul (Lambda/2)).mul dr.hasFDerivWithinAt) (hs.2.1 p hp)
  change partialU D (fun q => (Lambda/2)*O q*r q) p = _ at H
  have h1 : partialU D (partialU D (partialV D r)) p =
      (Lambda/2)*(partialU D O p*r p+O p*partialU D r p) := by
    rw [partialU_congr heq hp,H]
    change (Lambda/2)*O p*partialU D r p+r p*((Lambda/2)*partialU D O p) = _
    ring
  refine ⟨h1,?_⟩
  have hswap : EqOn (partialU D (partialV D r)) (partialV D (partialU D r)) D :=
    fun q hq => partialU_partialV_comm hr2 hs.2.1 hq (hclosure hq)
  calc
    _ = partialU D (partialV D (partialU D r)) p :=
      (partialU_partialV_comm hrU hs.2.1 hp (hclosure hp)).symm
    _ = partialU D (partialU D (partialV D r)) p := (partialU_congr hswap hp).symm
    _ = _ := h1

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §§3.5, 4.3):
a closed-segment primitive comparison controls a transport solution by
its centre value and the exact primitive of its source bound. -/
theorem transport_primitive_bound
    {a b : ℝ} {Y F dY dF : ℝ → ℝ} (hab : a ≤ b)
    (hY : ContinuousOn Y (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hdY : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t)
    (hdF : ∀ t ∈ Ioo a b, HasDerivAt F (dF t) t)
    (hbound : ∀ t ∈ Ioo a b, |dY t| ≤ dF t) :
    |Y b| ≤ |Y a|+F b-F a := by
  have H (s : ℝ) (hs : |s| ≤ 1) : AntitoneOn (fun t => s*Y t-F t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      ((continuousOn_const.mul hY).sub hF)
      (f' := fun t => s*dY t-dF t)
    · intro t ht
      rw [interior_Icc] at ht
      exact (((hdY t ht).const_mul s).sub (hdF t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : s*dY t ≤ |dY t| := by
        calc
          _ ≤ |s*dY t| := le_abs_self _
          _ = |s| *|dY t| := abs_mul _ _
          _ ≤ 1*|dY t| := by gcongr
          _ = _ := one_mul _
      linarith only [h1,hbound t ht]
  have hp := H 1 (by norm_num) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  have hm := H (-1) (by norm_num) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  apply abs_le.mpr
  constructor <;> nlinarith only [hp,hm,le_abs_self (Y a),neg_le_abs (Y a)]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.5, U5): integrating the
V^-1 source gives exactly the logarithm of X, uniformly on the closed
negative-u cone segment. No integrability premise is assumed. -/
theorem transport_logarithmic_bound
    {a b M : ℝ} {Y dY : ℝ → ℝ} (hab : a ≤ b) (hb : b < 0)
    (hY : ContinuousOn Y (Icc a b))
    (hdY : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t)
    (hbound : ∀ t ∈ Ioo a b, |dY t| ≤ M/(-t)) :
    |Y b| ≤ |Y a|+M*Real.log (a/b) := by
  let F := fun t => -M*Real.log (-t)
  have htn (t : ℝ) (ht : t ∈ Icc a b) : -t ≠ 0 := by linarith only [ht.2,hb]
  have hF : ContinuousOn F (Icc a b) :=
    continuousOn_const.mul (continuous_neg.continuousOn.log htn)
  have hdF (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (M/(-t)) t := by
    have H := (((hasDerivAt_id t).neg).log (htn t ⟨ht.1.le,ht.2.le⟩)).const_mul (-M)
    convert H using 1 <;> simp [F,div_eq_mul_inv,mul_comm]
  have H := transport_primitive_bound hab hY hF hdY hdF hbound
  have ha : a < 0 := hab.trans_lt hb
  have heq : M*Real.log (a/b) = F b-F a := by
    dsimp only [F]
    rw [show a/b = (-a)/(-b) from by ring,
      Real.log_div (neg_pos.mpr ha).ne' (neg_pos.mpr hb).ne']
    ring
  linarith only [H,heq]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.5, U5): the actual log-lapse
second-u and uuv jets have the logarithmic and V^-1 weights. The source
products are bounded from the primitive scalar and squared-lapse jets,
and the transport is integrated from the given centre jet. Constants
precede the solution and cone segment; no source bound or integral is
assumed as an independent proof step. -/
theorem lapse_secondU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      |Lambda/2| ≤ B → ∀ {u v : ℝ}, u ≤ v → v < 0 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) →
      let U := -u
      let L := fun q => Real.log (O q)
      |partialU D (partialU D L) (u,u)| ≤ B/U^2 →
      (∀ t ∈ Icc u v,
        let X := U/(-t)
        |partialU D phi (u,t)| ≤ B/U ∧
        |partialV D phi (u,t)| ≤ B/U*X^(1/2:ℝ) ∧
        |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        ∃ A : ℝ, A*U^2 ≤ B*X ∧ |partialU D O (u,t)| ≤ B*A/U) →
      |partialU D (partialU D L) (u,v)| ≤ C/U^2*(1+Real.log (u/v)) ∧
      |partialU D (partialU D (partialV D L)) (u,v)| ≤ C/(U^2*(-v)) := by
  let K := 2*B^2+B^3
  let C := 1+B+K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCB : B ≤ C := by dsimp [C]; linarith only [hK]
  have hCK : K ≤ C := by dsimp [C]; linarith only [hB]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hclosure hl u v huv hv hsegment U L hcentre hrows
  have hu : u < 0 := huv.trans_lt hv
  have hnv : 0 < -v := neg_pos.mpr hv
  have hU : 0 < U := neg_pos.mpr hu
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  let Y := partialU D (partialU D L)
  have hY : ContDiffOn ℝ 1 Y D := contDiffOn_partialU (contDiffOn_partialU hL hs.2.1) hs.2.1
  have hsource (t : ℝ) (ht : t ∈ Icc u v) :
      |partialV D Y (u,t)| ≤ K/U^2/(-t) := by
    have ht0 : t < 0 := ht.2.trans_lt hv
    have hV : 0 < -t := neg_pos.mpr ht0
    let X := U/(-t)
    have hX : 1 ≤ X := (one_le_div hV).2 (by dsimp [U]; linarith only [ht.1])
    have hX0 : 0 ≤ X := le_trans (by norm_num) hX
    have hW : 1 ≤ X^(1/2:ℝ) := Real.one_le_rpow hX (by norm_num)
    have hW2 : (X^(1/2:ℝ))^2 = X := by rw [← Real.rpow_mul_natCast hX0]; norm_num
    have hWX : X^(1/2:ℝ) ≤ X := by
      nlinarith only [hW2,mul_nonneg (by positivity : 0 ≤ X^(1/2:ℝ)) (sub_nonneg.mpr hW)]
    obtain ⟨hpu,hpv,hpuu,hpuv,A,hA,hOu⟩ := hrows t ht
    have hA' : A ≤ B*X/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2 hA
    have hOu' : |partialU D O (u,t)| ≤ B^2/U^3*X := by
      calc
        _ ≤ B*A/U := hOu
        _ ≤ B*(B*X/U^2)/U := by gcongr
        _ = _ := by ring
    rw [lapse_secondU_transport_equation hs hclosure (hsegment t ht)]
    calc
      _ ≤ |partialU D (partialU D phi) (u,t)| *|partialV D phi (u,t)|+
          |partialU D phi (u,t)| *|partialU D (partialV D phi) (u,t)|+
          |Lambda/2| *|partialU D O (u,t)| := by
        have h1 := abs_sub (-partialU D (partialU D phi) (u,t)*partialV D phi (u,t))
          (partialU D phi (u,t)*partialU D (partialV D phi) (u,t))
        have h2 := abs_add_le (-partialU D (partialU D phi) (u,t)*partialV D phi (u,t)-
          partialU D phi (u,t)*partialU D (partialV D phi) (u,t)) ((Lambda/2)*partialU D O (u,t))
        simp only [abs_mul,abs_neg] at h1 h2
        linarith only [h1,h2]
      _ ≤ (B/U^2*X^(1/2:ℝ))*(B/U*X^(1/2:ℝ))+
          (B/U)*(B/U^2*X^(1/2:ℝ))+B*(B^2/U^3*X) := by gcongr
      _ = B^2/U^3*(X^(1/2:ℝ))^2+B^2/U^3*X^(1/2:ℝ)+B^3/U^3*X := by ring
      _ ≤ B^2/U^3*X+B^2/U^3*X+B^3/U^3*X := by rw [hW2]; gcongr
      _ = K/U^2/(-t) := by dsimp only [K,X]; field_simp; ring
  have hcont : ContinuousOn (fun t => Y (u,t)) (Icc u v) :=
    hY.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
  have hdY (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt (fun t => Y (u,t)) (partialV D Y (u,t)) t := by
    have H := ((hY.differentiableOn (by norm_num)) (u,t) (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    exact H.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have H := transport_logarithmic_bound huv hv hcont hdY
    (fun t ht => hsource t ⟨ht.1.le,ht.2.le⟩)
  have hlog : 0 ≤ Real.log (u/v) := Real.log_nonneg ((one_le_div_of_neg hv).2 huv)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ B/U^2+(K/U^2)*Real.log (u/v) := H.trans (by gcongr)
      _ ≤ C/U^2+(C/U^2)*Real.log (u/v) := by gcongr
      _ = _ := by ring
  · have hp := hsegment v ⟨huv,le_rfl⟩
    have hLU : ContDiffOn ℝ 2 (partialU D L) D := contDiffOn_partialU hL hs.2.1
    have hswap : EqOn (partialU D (partialV D L)) (partialV D (partialU D L)) D :=
      fun q hq => partialU_partialV_comm (hL.of_le (by norm_num)) hs.2.1 hq (hclosure hq)
    have hthird : partialU D (partialU D (partialV D L)) (u,v) = partialV D Y (u,v) := by
      rw [partialU_congr hswap hp]
      exact partialU_partialV_comm hLU hs.2.1 hp (hclosure hp)
    rw [hthird]
    calc
      _ ≤ K/U^2/(-v) := hsource v ⟨huv,le_rfl⟩
      _ ≤ C/U^2/(-v) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RiEps
