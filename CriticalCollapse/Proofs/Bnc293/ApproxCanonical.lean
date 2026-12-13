module

public import CriticalCollapse.Proofs.Bnc293.ApproxRoot
public import CriticalCollapse.Proofs.Bnc293.ReferenceData

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass B03265 Gcc258 SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the complete cutoff conclusion for the actual canonical Sigma reference.
All reference regularity, normalization and Raychaudhuri inputs are discharged
by landed BNC09-00/01S. The open predecessor hBn06 states its four conclusions
directly. The common interval width is chosen before epsilon and n, as in
bnc09RpLoc_uniformBounds_of_inputs and bnc09RpLoc_shrink_width. -/
theorem bnc09RpLoc_approxConeData_canonical_of_inputs
    {H KC Λ ε q uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb)
    (hH : 0 < H) (hHη : H ≤ bncCornerEta0 q Λ uIn εa εb) (hKC : 0 ≤ KC)
    (hwidth : H ≤ 1/(8*(KC+1)))
    {χ φC rC ωC : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχnear : ∀ x ∈ Icc (0 : ℝ) 1, χ x = 1)
    (hχfar : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hφC : ContDiffOn ℝ 3 φC (Icc 0 H)) (hrC : ContDiffOn ℝ 4 rC (Icc 0 H))
    (hωC : ContDiffOn ℝ 3 ωC (Icc 0 H))
    (hωC0 : ωC 0 = 0)
    (hrC0 : derivWithin rC (Icc 0 H) 0 = 1/2)
    (hK : ckNorm 3 H φC+ckNorm 3 H ωC+ckNorm 4 H rC ≤ KC)
    (hBn06 :
      let c := Elem.uEps ε
      let X := bncCornerSigma q Λ uIn εa εb ε
      let φS := fun y => toNullField X.2.2 (c,c+y)
      let rS := fun y => toNullField X.1 (c,c+y)
      let ωS := fun y => toNullField X.2.1 (c,c+y)
      (∀ j ≤ 5, iteratedDerivWithin j φC (Icc 0 H) 0 = iteratedDerivWithin j φS (Icc 0 H) 0) ∧
      (∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 H) 0 = iteratedDerivWithin j rS (Icc 0 H) 0) ∧
      (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc 0 H) 0 = iteratedDerivWithin j ωS (Icc 0 H) 0) ∧
      (iteratedDerivWithin 5 rC (Icc 0 H) 0-iteratedDerivWithin 5 rS (Icc 0 H) 0 =
        (3*|Λ|/16)*ε*(2-ε)*q^2/c^2 ∧
        iteratedDerivWithin 5 rC (Icc 0 H) 0 ≠ iteratedDerivWithin 5 rS (Icc 0 H) 0))
    (hRayC : ∀ x ∈ Icc 0 H,
      derivWithin ωC (Icc 0 H) x*derivWithin rC (Icc 0 H) x =
      derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) x+
        rC x*(derivWithin φC (Icc 0 H) x*derivWithin φC (Icc 0 H) x))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρH : ∀ n, ρ n < H/4)
    (_hρmono : Antitone ρ) (hρlim : Tendsto ρ atTop (𝓝 0)) :
    let c := Elem.uEps ε
    let X := bncCornerSigma q Λ uIn εa εb ε
    let φS := fun y => toNullField X.2.2 (c,c+y)
    let rS := fun y => toNullField X.1 (c,c+y)
    let ωS := fun y => toNullField X.2.1 (c,c+y)
    let φn := fun n => coneCutoffApprox χ (ρ n) φC φS
    let rn := fun n => coneCutoffApprox χ (ρ n) rC rS
    let ωn := fun n => coneCutoffLogLapse H χ (ρ n) rC φC rS φS
    (∀ n, ContDiffOn ℝ 3 (φn n) (Icc 0 H) ∧ ContDiffOn ℝ 4 (rn n) (Icc 0 H) ∧ ωn n 0 = 0) ∧
    Tendsto (fun n => ckNorm 3 H (φn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (ωn n-ωC))
      atTop (𝓝 0) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ContDiffOn ℝ 3 (ωn n) (Icc 0 H) ∧
      (∀ y ∈ Icc 0 (ρ n), φn n y=φS y ∧ rn n y=rS y ∧ ωn n y=ωS y) ∧
      ckNorm 3 H (φn n)+ckNorm 3 H (ωn n)+ckNorm 4 H (rn n) ≤ KC+1 ∧
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin (rn n) (Icc 0 H) y) ∧
      (∀ y ∈ Icc 0 H, derivWithin (ωn n) (Icc 0 H) y*derivWithin (rn n) (Icc 0 H) y =
        derivWithin (derivWithin (rn n) (Icc 0 H)) (Icc 0 H) y+
          rn n y*(derivWithin (φn n) (Icc 0 H) y*derivWithin (φn n) (Icc 0 H) y)) := by
  intro c X φS rS ωS
  obtain ⟨hφS,hrS,hωS,hωS0,hRayS⟩ :=
    bnc09RpLoc_reference_data hq hΛ hab hJ huIn huIn1 hε hH hHη
  exact bnc09RpLoc_approxConeData_of_inputs hH hKC hwidth hχ hχnear hχfar
    hφC hrC hωC hφS hrS hωS hωC0 (by simpa only [add_zero] using hωS0)
    hrC0 hK hBn06 hRayC hRayS
    hρ hρH _hρmono hρlim

end CriticalCollapse.Bnc293
