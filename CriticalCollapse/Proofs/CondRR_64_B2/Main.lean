module

public import CriticalCollapse.Proofs.CondRR_64_B2.Cancellation

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294 RrChainB RrChainC GarfEight

/-- The continuous full-strip readings, the seven open-side identifications,
and the exact cancellation from the audited RR-64-B2 interface. -/
theorem RR_64_B2_readings_of_skel (hSEAM : Skel.RR_64_B2_SEAM) :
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
    let R := r ∘ w
    let Φ := φ ∘ w
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    let Lbar := fun q => Real.log (O q)
    let rHat := R ∘ wHat
    let φHat := Φ ∘ wHat
    let ΩHat := fun q => O (wHat q)*Real.exp (-H (inv q.2))
    let LHat := fun q => Real.log (ΩHat q)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    let Bleft := B ∩ Prod.snd ⁻¹' Iio t
    let Bright := B ∩ Prod.snd ⁻¹' Ioi t
    let g := fun q : ℝ × ℝ => Real.exp (-H q.2)
    let j := fun q : ℝ × ℝ => derivWithin H J q.2
    let Q := fun f q => g q^2*(partialV T (partialV T f) q-j q*partialV T f q)
    let rVV := Q R
    let φVV := fun q => Real.sqrt (R q)*Q Φ q
    let φuVV := Q (partialU T Φ)
    let LuV := fun q => g q*partialV T (partialU T Lbar) q
    let ruuV := fun q => g q*partialV T (partialU T (partialU T R)) q
    let ruVV := Q (partialU T R)
    let LuVV := Q (partialU T Lbar)
    ContinuousOn rVV T ∧
    ContinuousOn φVV T ∧
    ContinuousOn φuVV T ∧
    ContinuousOn LuV T ∧
    ContinuousOn ruuV T ∧
    ContinuousOn ruVV T ∧
    ContinuousOn LuVV T ∧
    (∀ right : Bool,
      let S := if right then Bright else Bleft
      let D := F '' (P '' S)
      ∀ q ∈ P '' S,
        partialV D (partialV D (rHat)) (F q) = rVV q ∧
        (Real.sqrt (rHat (F q)) * partialV D (partialV D (φHat)) (F q)) = φVV q ∧
        partialU D (partialV D (partialV D (φHat))) (F q) = φuVV q ∧
        partialU D (partialV D (LHat)) (F q) = LuV q ∧
        partialU D (partialU D (partialV D (rHat))) (F q) = ruuV q ∧
        partialU D (partialV D (partialV D (rHat))) (F q) = ruVV q ∧
        partialU D (partialV D (partialV D (LHat))) (F q) = LuVV q) ∧
    (∀ q ∈ T,
      let s := uC q.2
      let A := Iio (0 : ℝ)
      let M := fun V : ℝ => Real.log (1+|V|^m*|s|^(-(1/2):ℝ))
      Real.exp (-3*H q.2)*(4*d^2*iteratedDerivWithin 3 M A q.2) +
        Real.exp (-3*H q.2)*(2*d*iteratedDerivWithin 3 (chartPhi d m s) A q.2) = 0) := by
  intro n Λ hn hΛ hB1 U e uIn huIn V₀ hV₀ Ωb rb φb hBg hBgC eps heps
    c t G B Ω r φ hSol hC hTrace source z hz hDom hDomEps hΩEq hrEq hφEq
    d b m σ Vend J H₀ H χ P F T w inv wHat R Φ O Lbar rHat φHat ΩHat LHat
    β K uC hH hMap Bleft Bright g j Q rVV φVV φuVV LuV ruuV ruVV LuVV
  obtain ⟨_, _, hSeam⟩ := hSEAM n Λ hn hΛ
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, _, _, _, hSide, _⟩ :=
    hSeam uIn huIn V₀ hV₀ Ωb rb φb hBg hBgC eps heps Ω r φ
      hSol hC hTrace source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, ?_⟩
  · intro right S D q hq
    cases right
    · apply hSide Bleft _ q hq
      change Bleft ∈ ({Bleft, Bright} : Set (Set (ℝ × ℝ)))
      simp
    · apply hSide Bright _ q hq
      change Bright ∈ ({Bleft, Bright} : Set (Set (ℝ × ℝ)))
      simp
  · have heCap : e ≤ 1/16 := hB1.choose_spec.2.choose_spec.2.1
    have hSmall : eps < 1 := by
      have := heps.2.trans_le ((min_le_left e (eps1 uIn)).trans heCap)
      linarith only [this]
    have hc : c ≠ 0 := by
      have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hSq : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
      apply sq_pos_iff.mp
      rw [hSq]
      exact div_pos (by linarith) (by linarith)
    exact rr64B2_firstStripCancellation hΛ heps.1 (mul_ne_zero (sub_ne_zero.mpr hSmall.ne') hc) H

end CriticalCollapse.Cond
