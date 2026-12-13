module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.CondRR_64_B.ClosedSides

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 RrChainA RrChainB RrChainC Rrx294 Gt36

open scoped Topology

set_option autoImplicit false

private theorem partialU_singleton (p : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    partialU {p} f p = 0 := by
  unfold partialU
  rw [fderivWithin, ite_eq_left (hasFDerivWithinAt_singleton f p)]
  rfl

private theorem partialV_singleton (p : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    partialV {p} f p = 0 := by
  unfold partialV
  rw [fderivWithin, ite_eq_left (hasFDerivWithinAt_singleton f p)]
  rfl

private theorem traceAndJump
    {leftOpen rightOpen leftClosed rightClosed left right : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} {f : Set (ℝ × ℝ) → ℝ × ℝ → ℝ}
    {l r jump : ℝ} {crossing : Prop}
    (hl : Tendsto (f leftOpen) (𝓝[leftOpen] p) (𝓝 l))
    (hr : Tendsto (f rightOpen) (𝓝[rightOpen] p) (𝓝 r))
    (hlRead : p ∈ leftClosed → f leftClosed p = l)
    (hrRead : p ∈ rightClosed → f rightClosed p = r)
    (hJump : r - l = jump)
    (hrEq : rightClosed = right) (hrMem : p ∈ right)
    (hlRegular : ¬ crossing → leftClosed = left ∧ p ∈ left)
    (hlCrossing : crossing → leftOpen = ∅ ∧ f left p = 0) :
    (Tendsto (f leftOpen) (𝓝[leftOpen] p) (𝓝 (f left p)) ∧
      Tendsto (f rightOpen) (𝓝[rightOpen] p) (𝓝 (f right p))) ∧
    (f right p - f left p = jump ↔ ¬ crossing ∨ l = 0) := by
  have hrVal : f right p = r := hrEq ▸ hrRead (hrEq.symm ▸ hrMem)
  by_cases hc : crossing
  · obtain ⟨hEmpty, hZero⟩ := hlCrossing hc
    refine ⟨⟨?_, hrVal.symm ▸ hr⟩, ?_⟩
    · simp [hEmpty]
    · rw [hZero, hrVal, sub_zero, or_iff_right (not_not_intro hc), ← hJump]
      constructor <;> intro h <;> linarith
  · obtain ⟨hlEq, hlMem⟩ := hlRegular hc
    have hlVal : f left p = l := hlEq ▸ hlRead (hlEq.symm ▸ hlMem)
    exact ⟨⟨hlVal.symm ▸ hl, hrVal.symm ▸ hr⟩,
      iff_of_true (hrVal.symm ▸ hlVal.symm ▸ hJump) (Or.inl hc)⟩

/-- The audited seam gives all four traces on the literal closed sides.
The four jump clauses are equivalent to vanishing of the left readings at
the incoming crossing, where the literal left side is a singleton. -/
theorem rr64b_seamRows_of_seam (h_RR_64_B2_SEAM : Skel.RR_64_B2_SEAM) :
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
    let R := r ∘ w
    let Φ := φ ∘ w
    let rHat := R ∘ wHat
    let φHat := Φ ∘ wHat
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    let left := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iic t)
    let right := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ici t)
    let δ := (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2)
    iteratedDerivWithin 2 H (Icc σ Vend) σ - iteratedDerivWithin 2 H (Icc z σ) σ = δ ∧
    ∀ q ∈ T, q.2 = σ →
      let p := F q
      let g := Real.exp (-H q.2)
      let traces := fun (f : Set (ℝ × ℝ) → ℝ × ℝ → ℝ) =>
        let leftOpen := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iio t)
        let rightOpen := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ioi t)
        Tendsto (f leftOpen) (𝓝[leftOpen] p) (𝓝 (f left p)) ∧
        Tendsto (f rightOpen) (𝓝[rightOpen] p) (𝓝 (f right p))
      let lapse₂ := fun D => (partialV D)^[2] LHat
      let radius₃ := fun D => (partialV D)^[3] rHat
      let scalar₃ := fun D y => Real.sqrt (rHat y) * ((partialV D)^[3] φHat) y
      let lapseMixed := fun D => partialU D (lapse₂ D)
      (traces lapse₂ ∧ traces radius₃ ∧ traces scalar₃ ∧ traces lapseMixed) ∧
      ((lapse₂ right p - lapse₂ left p = -g^2*δ ∧
        radius₃ right p - radius₃ left p = -g^3*δ*partialV T R q ∧
        Real.sqrt (rHat p) * (((partialV right)^[3] φHat) p - ((partialV left)^[3] φHat) p) =
          -g^3*δ*Real.sqrt (R q)*partialV T Φ q ∧
        lapseMixed right p = lapseMixed left p) ↔
      vCurveEps c Λ eps uIn ≠ t ∨
        ((partialV T)^[2] Lbar) q = 0 ∧ ((partialV T)^[3] R) q = 0 ∧
        Real.sqrt (R q)*((partialV T)^[3] Φ) q = 0 ∧
        (partialV T (partialV T (partialU T Lbar))) q = 0) := by
  intro n Λ hn hΛ hB1 U e uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he
    c t G B Ω r φ hSol hC hData source z hz hDom hDomEps hΩEq hrEq hφEq
    d b m σ Vend J H₀ H χ P F T w inv wHat O Lbar ΩHat LHat R Φ rHat φHat
    hH hMap left right δ
  have hTop : t < epsilonSeam c Λ eps := source.hab
  obtain ⟨_, _, hSeam⟩ := h_RR_64_B2_SEAM n Λ hn hΛ
  have hRows := hSeam uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he Ω r φ
    hSol hC hData source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  refine ⟨hRows.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro q hq hqSeam p g traces lapse₂ radius₃ scalar₃ lapseMixed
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
  obtain ⟨hLl, hLr, hRl, hRr, hΦl, hΦr, hMl, hMr, hL, hR, hLJump, hRJump,
    hΦJump, _, _⟩ := hRows.2.2.2.2.2.2.2.2.2.2.2 x hxMem
  let leftOpen := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iio t)
  let leftClosed := (F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Iio t)
  let rightClosed := (F ∘ P) '' closure (B ∩ Prod.snd ⁻¹' Ioi t)
  let crossing := vCurveEps c Λ eps uIn = t
  have hRightEq : rightClosed = right := by
    dsimp only [rightClosed, right]
    rw [rr64b_rightClosure hΛ he.1 hd hTop]
  have hRightMem : p ∈ right := mem_image_of_mem _ ⟨hx, hxSeam.ge⟩
  have hLeftRegular : ¬ crossing → leftClosed = left ∧ p ∈ left := by
    intro h
    refine ⟨?_, mem_image_of_mem _ ⟨hx, hxSeam.le⟩⟩
    dsimp only [leftClosed, left]
    rw [rr64b_leftClosure hΛ he.1 hd h]
  have hLeftCrossing : crossing → leftOpen = ∅ ∧ left = {p} := by
    intro h
    obtain ⟨hEmpty, hSingleton⟩ := rr64b_leftAtIncomingCrossing hΛ he.1 hd
      (hx.1.1.trans hx.1.2.1) hTop.le h
    change B ∩ Prod.snd ⁻¹' Iio t = ∅ at hEmpty
    change B ∩ Prod.snd ⁻¹' Iic t = {(uIn,t)} at hSingleton
    have hxSingleton : x ∈ ({(uIn,t)} : Set (ℝ × ℝ)) :=
      hSingleton ▸ ⟨hx, hxSeam.le⟩
    rw [mem_singleton_iff] at hxSingleton
    simp only [leftOpen, left, p, hEmpty, hSingleton, image_empty, image_singleton,
      Function.comp_apply, hxSingleton, and_self]
  have hLapse := traceAndJump (f := lapse₂) (p := p) hLl hLr
    (fun hp => (hL hp).1) (fun hp => (hR hp).1) hLJump hRightEq hRightMem hLeftRegular
    (fun hc => by
      obtain ⟨hEmpty, hSingleton⟩ := hLeftCrossing hc
      refine ⟨hEmpty, ?_⟩
      simp only [lapse₂, hSingleton, Function.iterate_succ_apply', Function.iterate_zero_apply,
        partialV_singleton])
  have hRadius := traceAndJump (f := radius₃) (p := p) hRl hRr
    (fun hp => (hL hp).2.1) (fun hp => (hR hp).2.1) hRJump hRightEq hRightMem hLeftRegular
    (fun hc => by
      obtain ⟨hEmpty, hSingleton⟩ := hLeftCrossing hc
      refine ⟨hEmpty, ?_⟩
      simp only [radius₃, hSingleton, Function.iterate_succ_apply', Function.iterate_zero_apply,
        partialV_singleton])
  have hScalar := traceAndJump (f := scalar₃) (p := p) hΦl hΦr
    (fun hp => (hL hp).2.2.1) (fun hp => (hR hp).2.2.1) hΦJump hRightEq hRightMem hLeftRegular
    (fun hc => by
      obtain ⟨hEmpty, hSingleton⟩ := hLeftCrossing hc
      refine ⟨hEmpty, ?_⟩
      simp only [scalar₃, hSingleton, Function.iterate_succ_apply', Function.iterate_zero_apply,
        partialV_singleton, mul_zero])
  have hMixed := traceAndJump (f := lapseMixed) (p := p) hMl hMr
    (fun hp => (hL hp).2.2.2) (fun hp => (hR hp).2.2.2) (sub_self _) hRightEq hRightMem
    hLeftRegular (fun hc => by
      obtain ⟨hEmpty, hSingleton⟩ := hLeftCrossing hc
      refine ⟨hEmpty, ?_⟩
      simp only [lapseMixed, hSingleton, partialU_singleton])
  refine ⟨⟨hLapse.1, hRadius.1, hScalar.1, hMixed.1⟩, ?_⟩
  have hConst : EqOn H (fun _ => H₀ (outgoingPowerInverse m σ)) (Icc z σ) := by
    intro W hW
    exact ite_eq_right (not_lt_of_ge hW.2)
  have hAnomaly : iteratedDerivWithin 2 H (Icc z σ) σ = 0 := by
    rw [iteratedDerivWithin_congr hConst ⟨hz.le,le_rfl⟩, iteratedDerivWithin_const]
    simp
  have hqJ : (P x).2 ∈ J := hMap (mem_image_of_mem _ hx)
  have hσJ : σ ∈ J := hqSeam ▸ hqJ
  have hσL : σ ∈ Icc z σ := ⟨hz.le, le_rfl⟩
  have hDerivLeft : derivWithin H (Icc z σ) σ = 0 := by
    rw [derivWithin_congr hConst (hConst hσL), derivWithin_fun_const, Pi.zero_apply]
  have hDeriv : derivWithin H J (P x).2 = 0 := by
    rw [hqSeam, ← derivWithin_subset (Icc_subset_Icc_right hσJ.2)
      (uniqueDiffOn_Icc hz _ hσL) (hH.differentiableOn (by norm_num) σ hσJ)]
    exact hDerivLeft
  have hg (k : ℕ) : g^k ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  rw [mul_sub, ← sub_eq_zero (a := lapseMixed right p) (b := lapseMixed left p)]
  change (lapse₂ right p - lapse₂ left p = _ ∧ radius₃ right p - radius₃ left p = _ ∧
    scalar₃ right p - scalar₃ left p = _ ∧ lapseMixed right p - lapseMixed left p = 0) ↔ _
  rw [hLapse.2, hRadius.2, hScalar.2, hMixed.2]
  let h₂ := iteratedDerivWithin 2 H (Icc z σ) σ
  change ((¬ crossing ∨ g^2 * (((partialV T)^[2] Lbar) (P x) - h₂) = 0) ∧
    (¬ crossing ∨ g^3 * (((partialV T)^[3] R) (P x) - h₂ * partialV T R (P x)) = 0) ∧
    (¬ crossing ∨ Real.sqrt (R (P x)) * g^3 *
      (((partialV T)^[3] Φ) (P x) - h₂ * partialV T Φ (P x)) = 0) ∧
    (¬ crossing ∨ g^2 * (partialV T (partialV T (partialU T Lbar)) (P x) -
      derivWithin H J (P x).2 * partialV T (partialU T Lbar) (P x)) = 0)) ↔
    ¬ crossing ∨ _
  have h₂Zero : h₂ = 0 := hAnomaly
  simp only [h₂Zero, hDeriv, zero_mul, sub_zero, mul_assoc, mul_eq_zero, hg, false_or]
  by_cases h : crossing <;> simp only [h, not_true_eq_false, not_false_eq_true,
    true_or, false_or, and_self]

end CriticalCollapse.Cond
