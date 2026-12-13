module

public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralWhole
public import CriticalCollapse.Proofs.BnChainA.PrescribedRepresentations

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 B0x287 BnChainB DoubleNull Elem GammaCe Gcc258 Geom
  LocRi191 NCData P51x289 RrChainD
open scoped ContDiff

/-- BNASM-B2 (BNASM-CLOSE L.44–61) in the fixed BNC-01 coordinate.
Both lapse clauses are on the pullback of the same prescribed maximal
development. The second clause covers the full natural exterior
width with the same fixed-epsilon M. -/
theorem bnasmB2_prescribed_common_source {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) Vstar, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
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
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →
    ∃ δ > 0,
    ∀ eps ∈ Ioo 0 δ, ∀ vStar ∈ Ioo (uEps eps) 0,
    let t := uEps eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    let H := bnc01CommonCoordinate n vStar
    let Aold := b0VGamma n uIn
    let Jold := Icc Aold V₀
    let JH := Icc uIn (H V₀)
    let FH := Function.invFunOn H Jold
    let DH := kM uIn t (H V₀)
    ∃ K : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    let Q := kM uIn t X
    ∃ d : BackwardDevelopment 3 Λ Q (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧ d.domain = Q ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    ∃ Γ : ℝ → ℝ, EqOn Γ K (Icc L V₀) ∧
    let χ := Γ ∘ FH
    let Ωξ := paperChartLapse JH χ d.lapse
    let rξ := paperChartField χ d.radius
    let φξ := paperChartField χ d.scalar
    IsNullReparam 4 id id χ (H ∘ Function.invFunOn Γ Jold) (Icc uIn t) (Icc uIn t)
      JH (Icc uIn X) DH d.domain ∧
    IsDoubleNullSolution 3 Λ DH Ωξ rξ φξ ∧
    ∀ B' ∈ Icc 0 V₀, ∀ N : Set (ℝ × ℝ),
      ∃ M : ℝ,
        (∀ p ∈ (DH ∩ kM uIn t (H B')) \ N, Ωξ p ≤ M) ∧
        (∀ p ∈ DH ∩ {p | H 0 ≤ p.2}, Ωξ p ≤ M) := by
  obtain ⟨U,hU,Vstar,hVstar,Cext,hCext,hFamily⟩ :=
    bnasmB2_prescribed_integral hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,Vstar,hVstar,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  have huB : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := by rw [abs_of_neg hu.2]; exact (neg_le.mp hu.1).trans (min_le_right _ _)
  obtain ⟨δ,hδ,hSol⟩ := hFamily uIn huB V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hAdata B F₀ hΩlim hRlim hφlim
  refine ⟨min δ eS,lt_min hδ heS,?_⟩
  intro eps he vStar hvStar t L a H Aold Jold JH FH DH
  obtain ⟨hut,_,_,_,_,_,_,K,J,O,G,XL,d,hMax,hJ,hK,hKChart,hData,
    _,_,_,_,_,_,hDom,_,c₁,hc₁,hRadius,_⟩ :=
    hSol eps ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨htv,hvb,hb,_,_⟩ :=
    hSeam uIn hu.2 huS eps he.1 (he.2.le.trans (min_le_right _ _)) hut
  let Q := kM uIn t (K V₀)
  have hQ : d.domain = Q := hDom
  have hs : IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar := hQ ▸ d.solution
  have hSlope (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q d.radius p := by
    rw [← hQ]
    exact hc₁.trans_le (hRadius p (hQ.symm ▸ hp)).1
  obtain ⟨Γ,hΓ,_,_,hChart,_,hsH,_,_,_⟩ := bndO1_prescribed_representations hn1 hut
    (htv.trans hvb) hb hvStar.1.le hvStar.2 hV₀.1 hKChart hK hs hSlope
  let Ωξ := paperChartLapse JH (Γ ∘ FH) d.lapse
  have hD : IsCompact DH := isCompact_kM uIn t (H V₀)
  have hBound : BddAbove (Ωξ '' DH) := hD.bddAbove_image hsH.2.2.1.continuousOn
  refine ⟨K,XL,d,hMax,hQ,hData,Γ,hΓ,hQ.symm ▸ hChart,hsH,?_⟩
  intro B' hB N
  exact hBound.imp (fun _ hM => ⟨fun p hp => hM ⟨p,hp.1.1,rfl⟩,fun p hp => hM ⟨p,hp.1,rfl⟩⟩)

end CriticalCollapse.BnChainA
