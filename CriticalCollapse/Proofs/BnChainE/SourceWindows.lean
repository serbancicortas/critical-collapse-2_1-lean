module

public import CriticalCollapse.Proofs.BnChainE.LandedStabilityChart

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA Bnc181 BnChainD GtCt14

/-- Graph nodes BND-NC, BND-BULK and BND-THMp.
The two endpoint inequalities for the fixed widths imply all polygon
inclusions in the source compact parameter window. The actual inverse
integral cutoff is at nonnegative old V, above the fixed splice. -/
theorem bndStability_source_window_geometry
    {n : ℕ} (hn : 4 ≤ n) {uIn V0 εa εb vStar Vsharp d η : ℝ}
    {Ω r : ℝ × ℝ → ℝ}
    (hV0 : 0 < V0)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt uIn V0))
    (hr : ContDiffOn ℝ 4 r (regionExt uIn V0))
    (hΩpos : ∀ p ∈ regionExt uIn V0, 0 < Ω p)
    (hrpos : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p)
    (ha : 0 < εa) (hsmall : ∀ ε ∈ Icc εa εb, uIn < uEps ε)
    (hvStar : vStar < 0) (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ω r ε V0)
    (hleft : uIn+max d η ≤ uEps εb) (hsplice : uEps εa+η ≤ vStar) :
    let H := bnc01CommonCoordinate n vStar
    let X := fun ε => H (Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp)
    ∀ ε ∈ Icc εa εb, uIn ≤ uEps ε-max d η ∧ uEps ε+η ≤ X ε := by
  intro H X ε hε
  have hεpos : 0 < ε := ha.trans_le hε.1
  have hright : uEps ε+η ≤ vStar := by
    linarith only [bn01_strictAntiOn.antitoneOn ha hεpos hε.1,hsplice]
  have hcut := (bnc02_tildeV_C4_diffeomorphism (n := n) hV0 hεpos
    ⟨(hsmall ε hε).le,uEps_neg hεpos⟩ hΩ hr
    (fun V hV => hΩpos _ ⟨(hsmall ε hε).le,uEps_neg hεpos,hV⟩)
    (fun V hV => hrpos _ ⟨(hsmall ε hε).le,uEps_neg hεpos,hV⟩)).2.mapsTo_inv
    (show Vsharp ∈ Icc 0 (bnTildeV n uIn V0 Ω r ε V0) from ⟨hVsharp,hVfit ε hε⟩)
  have hn1 : 1 ≤ n := by omega
  have hW : vStar ≤ X ε := by
    rw [← bnc01_common_centre hn1 hvStar le_rfl]
    exact (bnc01_common_smooth hn1 hvStar).2.1.monotone
      ((b0Vchart_neg (n := n) hvStar).le.trans hcut.1)
  refine ⟨?_,hright.trans hW⟩
  have hmono := bn01_strictAntiOn.antitoneOn hεpos (hεpos.trans_le hε.2) hε.2
  linarith only [hleft,hmono]

/-- Graph node BND-THMp.
At the reference parameter, the source endpoint conditions suffice
for the fixed-window proof. They replace a geometry premise
quantified over the whole compact parameter interval. -/
theorem bndThmp_endpoint_windows_of_inputs
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb vStar Vsharp εStar κ₁ ε₀ R d δL η : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) rbg p)
    (hvStar : vStar ∈ Ioo (uEps εa) 0)
    (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ωbg rbg ε V0) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ωbg (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => rbg (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φbg (p.1,G p.2)
    let X := fun ε => H (Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) Vsharp)
    let cone := fun ε : ℝ => {p : ℝ × ℝ | p.1=uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)}
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=(2 : ℝ)^(ε*(2-ε))*
          (Ωξ p/partialV D rξ p)^((1-ε)^2)*partialV D rξ p ∧
        r ε p=rξ p ∧ φ ε p=(1-ε)*φξ p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (_hJ : Icc εa εb ⊆ Ioo 0 εStar)
    (_hε₀ : εa < ε₀ ∧ ε₀ < εb)
    (_hR : 0 < R) (_hd : 0 < d) (_hδL : 0 < δL) (_hη : 0 < η)
    (_hleft : uIn+max d η ≤ uEps εb) (_hsplice : uEps εa+η ≤ vStar)
    (_hmargin : R < r ε₀ (uIn,X ε₀))
    (_hBnc0906 : ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) →
      Tendsto εn atTop (𝓝 ε₀) →
      (UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => Ω (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (Ω ε₀ ∘ bnc0906Translate (Elem.uEps ε₀)) ∧
       UniformJetLimit 3 (bndNcWindow d (min δL η) η)
        (fun n => r (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (r ε₀ ∘ bnc0906Translate (Elem.uEps ε₀)) ∧
       UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => φ (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (φ ε₀ ∘ bnc0906Translate (Elem.uEps ε₀))) ∧
      (let L := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Elem.uEps ε₀ ∧
        p.2-p.1 ≤ δL ∧ p.1 ≤ Elem.uEps ε₀-d/2}
       UniformJetLimit 2 L (fun n => Ω (εn n)) (Ω ε₀) ∧
       UniformJetLimit 2 L (fun n => r (εn n)) (r ε₀) ∧
       UniformJetLimit 2 L (fun n => φ (εn n)) (φ ε₀))),
    Tendsto (fun ε => YClass.ckNorm 2 R
      ((fun ξ => φ ε (uIn,ξ)) ∘
          Function.invFunOn (fun ξ => r ε (uIn,ξ)) (Icc uIn (X ε)) -
        (fun ξ => φ ε₀ (uIn,ξ)) ∘
          Function.invFunOn (fun ξ => r ε₀ (uIn,ξ)) (Icc uIn (X ε₀))))
      (𝓝[Ioo 0 εStar] ε₀) (𝓝 0) := by
  intro H J G D Ωξ rξ φξ X cone hBn05 hJ hε₀ hR hd hδL hη hleft hsplice hmargin hBnc0906
  have hab : εa < εb := hε₀.1.trans hε₀.2
  have ha : 0 < εa := (hJ ⟨le_rfl,hab.le⟩).1
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε := by
    have hm := bn01_strictAntiOn.antitoneOn (ha.trans_le hε.1)
      (ha.trans_le (hε.1.trans hε.2)) hε.2
    linarith only [hm,hleft,hd,le_max_left d η]
  have hext : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hpos (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V0) :
      0 < partialV (regionExt uIn V0) rbg p := by
    rw [Model2.partialV_subset hext (CovRootA.uniqueDiffOn_regionExt hV0) hp
      (hs.2.2.2.1.differentiableOn (by norm_num) p (hext hp))]
    exact hslope p (hext hp)
  have hgeometry := bndStability_source_window_geometry (n := n) hn hV0
    (hs.2.2.1.mono hext) (hs.2.2.2.1.mono hext)
    (fun p hp => hs.2.2.2.2.2.1 p (hext hp)) hpos ha hsmall hvStar.2 hVsharp hVfit hleft hsplice
  exact bndThmp_fixed_common_chart_of_inputs hn hΛ huIn hV0 hs hslope hvStar hVsharp hVfit
    hBn05 hJ hε₀ hR hd hδL hη hgeometry hmargin hBnc0906

end CriticalCollapse.BnChainE
