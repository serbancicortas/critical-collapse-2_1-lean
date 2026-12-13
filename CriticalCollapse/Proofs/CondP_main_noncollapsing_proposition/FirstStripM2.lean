module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripSideJets
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FiniteBackground
public import CriticalCollapse.Proofs.NonColl.FirstStripPowerSizesSource
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull Elem NCData Geom B0 RrChainC Rrx294 EpsChainB
open FirstStripFrozen (hHatFn dVh3 dVh4)
open scoped Topology

set_option autoImplicit false

private theorem anomalyJets_congr {S : Set (ℝ × ℝ)} {H H' : ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hNeg : ∀ p ∈ S, p.2 < 0) (hH : EqOn H H' (Iio 0)) (hfg : EqOn f g S) :
    EqOn (dVh3 S H f) (dVh3 S H' g) S ∧ EqOn (dVh4 S H f) (dVh4 S H' g) S := by
  have hc : EqOn (dVh3 S H f) (dVh3 S H' g) S := by
    intro p hp
    have he : H =ᶠ[𝓝 p.2] H' := Filter.eventuallyEq_of_mem (Iio_mem_nhds (hNeg p hp)) hH
    have hj (j : ℕ) := mainNoncollapsing_outgoingJetCongr hfg j hp
    have h1 := hj 1
    have h2 := hj 2
    have h3 := hj 3
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h1 h2 h3
    simp only [dVh3, he.eq_of_nhds, he.deriv.eq_of_nhds, he.deriv.deriv.eq_of_nhds, h1, h2, h3]
  exact ⟨hc,fun p hp => by simp only [dVh4,hH (hNeg p hp),partialV_congr hc hp]⟩

/-- All nine first-strip M2 inequalities of Proposition 6.2 (L.2399, L.2564–66)
for any common solution with the prescribed centre, terminal trace and power-chart fields. -/
theorem mainNoncollapsing_firstStripM2 {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∃ δ > 0, ∃ C > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Cbg : ℝ,
    ∀ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg Ω r φ ΩV rV φV →
    ∀ ε ∈ Ioo (0 : ℝ) (min δ (eps1 a)),
    let t := uEpsVal ε
    let d := (1-ε)*c
    let v := vCurve d Λ t
    let m := 1/(2*(1-d^2))
    let S := regionIIEpsS1Set c Λ a ε
    let F := fun p : ℝ × ℝ => (p.1,coordVEpsMap c ε p.2)
    let T := F '' S
    let D := kM a t v
    ∀ O R Φ OV RV : ℝ × ℝ → ℝ,
    a < t → IsDoubleNullSolution 3 Λ D O R Φ → HasCenterData D (phiCenterLog d) O R Φ →
    (∀ x ∈ Icc t v, R (t,x) = r (t,x) ∧ Φ (t,x) = (1-ε)*φ (t,x)) →
    (∀ p ∈ S, RV (F p) = R p ∧ OV (F p) = 2*m*|(F p).2|^(2*m-1)*O p) →
    ∀ p ∈ T,
      let H := hHatFn c Λ a ε r
      let uc := fun W : ℝ => uCurve d Λ (-|W|^(2*m))
      let L := fun x : ℝ × ℝ => Real.log (OV x)-H x.2
      let G := (|p.1|^2+|p.2|^(2*m-1)*|p.1|^(-d^2))⁻¹
      C⁻¹*|p.1| ≤ RV p ∧ RV p ≤ C*|p.1| ∧
      C⁻¹*G ≤ lapseGamma T OV RV p ∧ lapseGamma T OV RV p ≤ C*G ∧
      C⁻¹*|p.1|^(d^2) ≤ OV p ∧ OV p ≤ C*|p.1|^(d^2) ∧
      (p.2 ≠ coordVEpsMap c ε t →
        |dVh3 T H RV p| ≤ C*(|p.1|^(3*d^2+4)+|p.1|^(d^2+2)*|p.2|^(m-2)*|uc p.2|^(-(1/2):ℝ)+|p.2|^(2*m-3)) ∧
        |dVh3 T H L p| ≤ C*(|p.1|^(3*d^2+3)+|p.2|^(m-2)*|uc p.2|^(-(1/2):ℝ)+|p.2|^(m-3)*|p.1|^(-(1/2):ℝ)) ∧
        |dVh4 T H RV p| ≤ C*(|p.1|^(4*d^2+5)+|p.1|^(d^2+2)*|p.2|^(m-2)*|uc p.2|^(-(1/2):ℝ)+|p.2|^(m-3))) := by
  intro c
  obtain ⟨Uh,hUh,eh,heh,Ch,hCh,high⟩ := NonColl.mainNoncollapsing_firstStripHighRowsOfSource hn hΛ
  obtain ⟨Us,hUs,es,hes,Cs,hCs,sizes⟩ := NonColl.mainNoncollapsing_firstStripPowerSizesOfSource hn hΛ
  obtain ⟨Ub,hUb,background⟩ := mainNoncollapsing_fullBackground n hn Λ hΛ
  obtain ⟨Ud,hUd,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min (min Uh Us) (min Ub Ud)
  let δ := min (min eh es) (1/16)
  let C := max Cs Ch
  have hC : 0 < C := hCs.trans_le (le_max_left _ _)
  refine ⟨U,lt_min (lt_min hUh hUs) (lt_min hUb hUd),δ,lt_min (lt_min heh hes) (by norm_num),C,hC,?_⟩
  intro a ha V₀ hV Cbg Ω r φ ΩV rV φV hBg ε hε t d v m S F T D O R Φ OV RV hat hSol hCentre hTrace hFields
  have ha' {u : ℝ} (h : U ≤ u) : a ∈ Ico (-u) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have he' {e : ℝ} (h : δ ≤ e) : ε ∈ Ioo 0 (min e (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min h le_rfl)⟩
  let Ωb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)*
    Ω (p.1,-|p.2|^(2*(n:ℝ))) else ΩV p
  let rb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then r (p.1,-|p.2|^(2*(n:ℝ))) else rV p
  let φb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then φ (p.1,-|p.2|^(2*(n:ℝ))) else φV p
  obtain ⟨hs,hChart,hPull⟩ := background a (ha' ((min_le_right _ _).trans (min_le_left _ _)))
    V₀ hV Cbg Ω r φ ΩV rV φV hBg
  have hDomain := domain c (b0c_sq_eq n hn) a (ha' ((min_le_right _ _).trans (min_le_right _ _)))
  change regionI c Λ a ∪ regionII c Λ a = b0D a at hDomain
  have hb := mainNoncollapsing_fullBackgroundPredicate hΛ hBg hDomain hChart hPull
  obtain ⟨hReg,hAxis⟩ := exteriorFinite_center hn hΛ ha.2 hV (Ω := Ωb) (r := rb) (φ := φb) hs
    (hDomain ▸ hb.2.1)
  have he16 : ε ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd : 0 < d := mul_pos (by linarith) (b0Par_c_pos n hn)
  have hd₂ : d^2 < 1 := (pow_le_pow_left₀ hd.le
    (mul_le_of_le_one_left (b0Par_c_pos n hn).le (by linarith [hε.1] : 1-ε ≤ 1)) 2).trans_lt
    (b0Par_c_sq_mem n hn).1.2
  let b := 1-d^2
  have hbpos : 0 < b := sub_pos.mpr hd₂
  have hPower : b⁻¹ = 2*m := by change b⁻¹ = 2*(1/(2*b)); field_simp
  have hExp : 1/(2*m) = b := by rw [← hPower,one_div,inv_inv]
  have hSeam : epsilonSeam c Λ ε = v := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) t
  have hv : v < 0 := hSeam ▸ vCurveEps_neg c Λ ε t hΛ hd.ne' (uEps_neg hε.1)
  have hData (x : ℝ) (hx : x ∈ Icc t (epsilonSeam c Λ ε)) :
      R (t,x) = rb (toUV n (t,x)) ∧ Φ (t,x) = (1-ε)*φb (toUV n (t,x)) := by
    rw [hSeam] at hx
    have hp : (t,x) ∈ b0D a := ⟨hat.le,hx.1,hx.2.trans_lt hv⟩
    exact ⟨(hTrace x hx).1.trans (hPull.2.1 hp).symm,
      (hTrace x hx).2.trans (congrArg ((1-ε)*·) (hPull.2.2 hp).symm)⟩
  have hSub : kM a t (epsilonSeam c Λ ε) ⊆ D := hSeam.symm ▸ Subset.rfl
  have hHigh := high a (ha' ((min_le_left _ _).trans (min_le_left _ _))) V₀ hV Ωb rb φb
    ⟨hs,hReg,hAxis⟩ ε (he' ((min_le_left _ _).trans (min_le_left _ _)))
    D O R Φ hSub hSol hCentre hData
  have hSizes := sizes a (ha' ((min_le_left _ _).trans (min_le_right _ _))) V₀ hV Ωb rb φb
    ⟨hs,hReg,hAxis⟩ ε (he' ((min_le_left _ _).trans (min_le_right _ _)))
    D O R Φ hSub hSol hCentre hData
  have hCarrier := NonColl.firstStrip_powerCarrier_eq_paper (a := a) hΛ hε.1 hd.ne' hd₂
  rw [hCarrier] at hHigh
  let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
  let R' := R ∘ w
  let O' := fun x => O (w x)/(b*(-(w x).2)^(b-1))
  let H' := hHatFn c Λ a ε (rb ∘ toUV n)
  let H := hHatFn c Λ a ε r
  have hH : EqOn H' H (Iio 0) := by
    intro W hW
    let x := -|W|^(2*m)
    have hx : x < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (show W < 0 from hW).ne) _)
    change (if t < x then _ else 0) = (if t < x then _ else 0)
    split_ifs with hh
    · have hp : (t,x) ∈ b0D a := ⟨hat.le,hh.le,hx⟩
      rw [hDomain]
      exact congrArg (fun y : ℝ => ε*(2-ε)*Real.log (2*y)) (partialV_congr hPull.2.1 hp)
    · rfl
  have hNeg (p : ℝ × ℝ) (hp : p ∈ T) : p.2 < 0 := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hx.2.2.2.trans_lt hv).ne) _)
  have hRO : EqOn R' RV T ∧ EqOn O' OV T := by
    suffices hh : ∀ x ∈ S, R' (F x) = RV (F x) ∧ O' (F x) = OV (F x) from
      ⟨fun _ ⟨x,hx,he⟩ => he ▸ (hh x hx).1, fun _ ⟨x,hx,he⟩ => he ▸ (hh x hx).2⟩
    intro x hx
    have hxneg := hx.2.2.2.trans_lt hv
    have hLabel : (F x).2 = negativePowerChart b x.2 := by
      change -|x.2|^(1/(2*m)) = -(-x.2)^b
      rw [hExp,abs_of_neg hxneg]
    have hw : w (F x) = x := Prod.ext rfl (by
      change negativePowerChart b⁻¹ (F x).2 = _
      rw [hLabel,negativePowerChart_inverse hbpos.ne' hxneg])
    have hB : b*(2*m-1) = 1-b := by rw [← hPower]; field_simp
    have hPow : |(F x).2|^(2*m-1) = (-x.2)^(1-b) := by
      rw [hLabel]
      change |-(-x.2)^b|^(2*m-1) = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hxneg.le) _),
        ← Real.rpow_mul (neg_nonneg.mpr hxneg.le),hB]
    refine ⟨(congrArg R hw).trans (hFields x hx).1.symm,?_⟩
    change O (w (F x))/(b*(-(w (F x)).2)^(b-1)) = _
    rw [hw,(hFields x hx).2,hPow,← hPower,← neg_sub b 1,Real.rpow_neg (neg_nonneg.mpr hxneg.le)]
    field_simp
  let L' := fun p : ℝ × ℝ => Real.log (O' p)-H' p.2
  let L := fun p : ℝ × ℝ => Real.log (OV p)-H p.2
  have hL : EqOn L' L T := fun p hp => congrArg₂ (·-·) (congrArg Real.log (hRO.2 hp)) (hH (hNeg p hp))
  have hRjets := anomalyJets_congr hNeg hH hRO.1
  have hLjets := anomalyJets_congr hNeg hH hL
  intro p hp _ uc _ G
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩ := hSizes p hp
  change Cs⁻¹*|p.1| ≤ R' p at s₁
  change R' p ≤ Cs*|p.1| at s₂
  change Cs⁻¹*_ ≤ O' p / partialV T R' p at s₃
  change O' p / partialV T R' p ≤ Cs*_ at s₄
  change Cs⁻¹*_ ≤ O' p at s₅
  change O' p ≤ Cs*_ at s₆
  rw [Real.rpow_two] at s₃ s₄
  have hGamma : O' p / partialV T R' p = lapseGamma T OV RV p := by
    rw [hRO.2 hp,partialV_congr hRO.1 hp]; rfl
  rw [hGamma] at s₃ s₄
  rw [hRO.1 hp] at s₁ s₂
  rw [hRO.2 hp] at s₅ s₆
  have hCsC : Cs ≤ C := le_max_left _ _
  have hinv := (inv_le_inv₀ hC hCs).2 hCsC
  refine ⟨(mul_le_mul_of_nonneg_right hinv (abs_nonneg _)).trans s₁,
    s₂.trans (mul_le_mul_of_nonneg_right hCsC (abs_nonneg _)),
    (mul_le_mul_of_nonneg_right hinv (by positivity)).trans s₃,
    s₄.trans (mul_le_mul_of_nonneg_right hCsC (by positivity)),
    (mul_le_mul_of_nonneg_right hinv (by positivity)).trans s₅,
    s₆.trans (mul_le_mul_of_nonneg_right hCsC (by positivity)),?_⟩
  intro hne
  have hLabel := hNeg p hp
  have hInv : negativePowerChart b⁻¹ p.2 = -|p.2|^(2*m) := by
    change -(-p.2)^(b⁻¹) = _
    rw [hPower,abs_of_neg hLabel]
  have hUC := (RrChainD.rr64b1_realIndexFirstStrip (uIn := a) hΛ hε.1 hd.ne').2.2
    (-|p.2|^(2*m)) (neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hLabel.ne) _))
  obtain ⟨hR₃,hL₃,hR₄⟩ := hHigh p hp hne
  dsimp only at hR₃ hL₃ hR₄
  change inverseEpsilonCurve c Λ ε (-|p.2|^(2*m)) = uc p.2 at hUC
  change negativePowerChart (1 - cEps (b0c n) ε ^ 2)⁻¹ p.2 = -|p.2|^(2*m) at hInv
  rw [hInv,hUC] at hR₃ hL₃ hR₄
  change |dVh3 T H RV p| ≤ _ ∧ |dVh3 T H L p| ≤ _ ∧ |dVh4 T H RV p| ≤ _
  rw [← hRjets.1 hp,← hLjets.1 hp,← hRjets.2 hp]
  have hChC : Ch ≤ C := le_max_right _ _
  exact ⟨hR₃.trans (mul_le_mul_of_nonneg_right hChC (by positivity)),
    hL₃.trans (mul_le_mul_of_nonneg_right hChC (by positivity)),
    hR₄.trans (mul_le_mul_of_nonneg_right hChC (by positivity))⟩

end CriticalCollapse.Cond
