module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.CondRR_64_B.ClosedSides

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 RrChainA RrChainB RrChainC Rrx294 Gt36

set_option autoImplicit false

/-- The audited second-lapse jump gives the literal closed-side jump away
from the incoming crossing. At the crossing, it is equivalent to vanishing
of the second outgoing log-lapse derivative in the original power chart. -/
theorem rr64b_lapseJump_of_seam (h_RR_64_B2_SEAM : Skel.RR_64_B2_SEAM) :
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U := hRR64B1.choose
    let e := hRR64B1.choose_spec.2.choose
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let c := b0c n
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
    (∀ v, (t,v) ∈ G →
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
    ∀ (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ) (z : ℝ),
    z < firstStripPowerV c eps t →
    source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
    source.domainEps = G → EqOn Ω source.OmegaEpsSq G →
    EqOn r source.radiusEps G → EqOn φ source.phiEps G →
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let σ := firstStripPowerV c eps t
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m σ)
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let T := P '' B
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
    let inv := Function.invFunOn χ J
    let wHat := fun p : ℝ × ℝ => (p.1,inv p.2)
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    let Lbar := fun q => Real.log (O q)
    let ΩHat := fun q => O (wHat q)*Real.exp (-H (inv q.2))
    let LHat := fun q => Real.log (ΩHat q)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    let left := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iic t)
    let right := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ici t)
    let δ := (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2)
    ∀ q ∈ T, q.2 = σ →
      let p := F q
      let g := Real.exp (-H q.2)
      (partialV right (partialV right LHat) p - partialV left (partialV left LHat) p =
        -g^2*δ) ↔
      vCurveEps c Λ eps uIn ≠ t ∨ ((partialV T)^[2] Lbar) q = 0 := by
  intro n Λ hn hΛ hB1 U e uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he
    c t G B Ω r φ hSol hC hData source z hz hDom hDomEps hΩEq hrEq hφEq
    d b m σ Vend J H₀ H χ P F T w inv wHat O Lbar ΩHat LHat
    hH hMap left right δ q hq hqSeam
  have hTop : t < epsilonSeam c Λ eps := source.hab
  obtain ⟨_, _, hSeam⟩ := h_RR_64_B2_SEAM n Λ hn hΛ
  have hRows := hSeam uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he Ω r φ
    hSol hC hData source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  have he₁₆ : eps ≤ 1/16 :=
    (he.2.le.trans (min_le_left _ _)).trans hB1.choose_spec.2.choose_spec.2.1
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he₁₆
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans hShift.2.2.2.1)
  have ha : d^2 < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have ht : t < 0 := uEps_neg he.1
  have hPower (v : ℝ) (hv : v < 0) :
      firstStripPowerV c eps v = negativePowerChart b v := by
    unfold firstStripPowerV firstStripIndex
    rw [firstStripPower_exponent ha, abs_of_neg hv]
    rfl
  obtain ⟨x,hx,rfl⟩ := hq
  have hv : x.2 < 0 := firstStrip_negativeOutgoing hΛ he.1 hd _ hx
  have hxSeam : x.2 = t := (negativePowerChart_diffeomorphism (sub_pos.mpr ha) 1).strictMonoOn.injOn
    hv ht (hqSeam.trans (hPower t ht))
  have hxMem : x ∈ B ∩ Prod.snd ⁻¹' {t} := ⟨hx,hxSeam⟩
  obtain ⟨_, _, _, _, _, _, _, _, hL, hR, hJump, _⟩ :=
    hRows.2.2.2.2.2.2.2.2.2.2.2 x hxMem
  let limit (K : Set ℝ) := (Real.exp (-H (P x).2))^2 *
    (((partialV T)^[2] Lbar) (P x) - iteratedDerivWithin 2 H K σ)
  have hConst : EqOn H (fun _ => H₀ (outgoingPowerInverse m σ)) (Icc z σ) := by
    intro W hW
    exact ite_eq_right (not_lt_of_ge hW.2)
  have hAnomaly : iteratedDerivWithin 2 H (Icc z σ) σ = 0 := by
    rw [iteratedDerivWithin_congr hConst ⟨hz.le,le_rfl⟩, iteratedDerivWithin_const]
    simp
  have hLeftZero : limit (Icc z σ) = 0 ↔ ((partialV T)^[2] Lbar) (P x) = 0 := by
    simp only [limit,hAnomaly,sub_zero,mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ (Real.exp_ne_zero _))
  have hLimitJump : limit (Icc σ Vend) - limit (Icc z σ) = -(Real.exp (-H (P x).2))^2*δ :=
    hJump
  have hRightEq : (F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Ioi t) = right := by
    dsimp only [right]
    rw [rr64b_rightClosure hΛ he.1 hd hTop]
  have hRightMem : F (P x) ∈ (F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Ioi t) := by
    rw [hRightEq]
    exact mem_image_of_mem _ ⟨hx,hxSeam.ge⟩
  have hRight : partialV right (partialV right LHat) (F (P x)) = limit (Icc σ Vend) := by
    have hRead : ((partialV ((F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Ioi t)))^[2] LHat)
        (F (P x)) = limit (Icc σ Vend) := (hR hRightMem).1
    simpa only [hRightEq, Function.iterate_succ_apply', Function.iterate_zero_apply] using hRead
  change (partialV right (partialV right LHat) (F (P x)) -
    partialV left (partialV left LHat) (F (P x)) = -(Real.exp (-H (P x).2))^2*δ) ↔
    vCurveEps c Λ eps uIn ≠ t ∨ ((partialV T)^[2] Lbar) (P x) = 0
  by_cases hcross : vCurveEps c Λ eps uIn = t
  · have hleft : left = {F (P x)} := by
      have hSingleton := (rr64b_leftAtIncomingCrossing hΛ he.1 hd
        (hx.1.1.trans hx.1.2.1) hTop.le hcross).2
      change B ∩ Prod.snd ⁻¹' Iic t = {(uIn,t)} at hSingleton
      have hxSingleton : x ∈ ({(uIn,t)} : Set (ℝ × ℝ)) := hSingleton ▸ ⟨hx,hxSeam.le⟩
      rw [mem_singleton_iff] at hxSingleton
      simp only [left, hSingleton, image_singleton, Function.comp_apply, hxSingleton]
    rw [hleft, or_iff_right (not_not_intro hcross)]
    exact (rr64b_lapseJumpAtSingleton_iff hRight hLimitJump).trans hLeftZero
  · have hLeftEq : (F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Iio t) = left := by
      dsimp only [left]
      rw [rr64b_leftClosure hΛ he.1 hd hcross]
    have hLeftMem : F (P x) ∈ (F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Iio t) := by
      rw [hLeftEq]
      exact mem_image_of_mem _ ⟨hx,hxSeam.le⟩
    have hLeft : partialV left (partialV left LHat) (F (P x)) = limit (Icc z σ) := by
      have hRead : ((partialV ((F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Iio t)))^[2] LHat)
          (F (P x)) = limit (Icc z σ) := (hL hLeftMem).1
      simpa only [hLeftEq, Function.iterate_succ_apply', Function.iterate_zero_apply] using hRead
    rw [hLeft,hRight]
    exact iff_of_true hLimitJump (Or.inl hcross)

end CriticalCollapse.Cond
