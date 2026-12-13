module

public import CriticalCollapse.Proofs.BnChainB.SecondStripOnRetained
public import CriticalCollapse.Proofs.BnChainB.SecondStripMixedBounds
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 B0x287 BnChainA DoubleNull Elem GammaCe Geom LocRi191 NCData Rrx294 RrChainD
open scoped ContDiff

/-- Graph node BNCD-Z, second-strip clause (BNCD-CLOSE §3.3 and
LAST6-CLOSE §3.2). For every compact perturbation interval on the
fixed source background, the H5 constant works on the second strip
of the retained BN-05 solution. The radius and scalar traces, with
the centre normalization, identify the prescribed developments. -/
theorem bncdZ_H5_on_prescribed_retained_family {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) 1, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    ∀ vStar < (0 : ℝ), ∀ εa εb εfam : ℝ,
    0 < εa → εb < εfam → εfam ≤ min epsB (eps1 uIn) →
    let a₀ := c^2
    let H := bnc01CommonCoordinate n vStar
    let t₀ := (2 : ℝ)^(-(1/εa))
    ∃ K ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
    let D₁ := CG*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a₀+2))))
    let M := stripConstant CG K t₀ a₀ D₁
    1 ≤ M ∧ ∀ eps ∈ Icc εa εb,
    let t := uEps eps
    let V := epsilonVSeam n c Λ eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    t ≤ vStar →
    ∀ Vcut ∈ Icc 0 V₀, ∀ Ω r φ : ℝ × ℝ → ℝ,
    let P := kM uIn t (H Vcut)
    let Q := Icc uIn t ×ˢ Icc (H V) (H 0)
    IsDoubleNullSolution 3 Λ P Ω r φ →
    (∀ p ∈ P, p ∉ centerLine → 0 < r p) →
    (∀ p ∈ P ∩ centerLine, r p = 0 ∧ partialV P r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1) →
    (∀ y ∈ Icc t (H Vcut), 0 < partialV P r (t,y)) →
    (∀ V ∈ Icc L Vcut, r (t,H V) = r₀ (t,V) ∧ φ (t,H V) = (1-eps)*φ₀ (t,V)) →
    ∀ p ∈ Q, M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
      |partialV P r p|+|partialV P φ p|+|partialV P (fun q => Real.log (Ω q)) p| ≤ M := by
  obtain ⟨U₁,hU₁,hU₁one,e₁,he₁,he₁max,CG,hCG,hH5⟩ := bncdH5_prescribed_source hn hΛ heta heta1
  obtain ⟨U₂,hU₂,e₂,he₂,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min (1/2) (min U₁ U₂)
  let e := min e₁ e₂
  refine ⟨U,lt_min (by norm_num) (lt_min hU₁ hU₂),(min_le_right _ _).trans
    ((min_le_left _ _).trans hU₁one),e,lt_min he₁ he₂,
    (min_le_left _ _).trans he₁max,CG,hCG,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c vStar hStar εa εb εfam ha hb hFam a₀ H t₀
  have hUleft : U ≤ U₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hUright : U ≤ U₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hu₁ : uIn ∈ Ico (-U₁) 0 := ⟨(neg_le_neg hUleft).trans hu.1,hu.2⟩
  have hu₂ : |uIn| ≤ U₂ := by rw [abs_of_neg hu.2]; exact (neg_le.mp hu.1).trans hUright
  have huSmall : -1 < uIn := by
    have h := hu.1
    have hUhalf : U ≤ 1/2 := min_le_left _ _
    linarith
  have hFam₁ : εfam ≤ min e₁ (eps1 uIn) := le_min
    ((hFam.trans (min_le_left _ _)).trans (min_le_left _ _)) (hFam.trans (min_le_right _ _))
  obtain ⟨K,hK,B,hB,hM,hMembers⟩ := hH5 uIn hu₁ V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt
    vStar hStar εa εb εfam ha hb hFam₁
  refine ⟨K,hK,B,hB,hM,?_⟩
  intro eps heJ t V L a htStar Vcut hCut Ω r φ P Q hSol hPos hCentre hSlope hTrace
  have he : 0 < eps := ha.trans_le heJ.1
  have heF : eps < εfam := heJ.2.trans_lt hb
  have heCut := heF.trans_le (hFam.trans (min_le_right _ _))
  have he₂' := heF.le.trans ((hFam.trans (min_le_left _ _)).trans (min_le_right _ _))
  have hut : uIn < t := ((bn01_between_iff hu.2 huSmall he).mpr heCut).1
  obtain ⟨htv,hvb,hb₀,hLV,hVB⟩ := hSeam uIn hu.2 hu₂ eps he he₂' hut
  have hVC : V < 0 := hVB.trans (b0Vchart_neg hb₀)
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨χ,J,O,G,XL,d,_,_,hχc,hχ,_,hOut,_,_,_,_,_,D,E,hDom,hΩ,hr,_,hCover,hRows⟩ :=
    hMembers eps heJ
  exact (bncdZ_prescribed_H5_on_retained hn₁ hΛ hut (htv.trans hvb) hb₀ hStar htStar
    hVC hLV.le hV₀.1 hCut E hDom hΩ hr hχ hχc d hSol hPos hCentre hSlope hTrace
    (fun z hz => ⟨(hOut z hz).1,(hOut z hz).2.2⟩) hCover _ hM hRows).2

end CriticalCollapse.BnChainB
