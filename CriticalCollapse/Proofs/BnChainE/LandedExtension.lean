module

public import CriticalCollapse.Proofs.BnChainE.LandedStabilityChart
public import CriticalCollapse.Proofs.BnChainE.SolutionExtension

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA Bnc181 BnChainD GtCt14

/-- Graph node BND-EXT, in the common source chart.
For each admissible reference parameter the continuation has positive width,
agrees with the original solution, and takes the explicit Def. 6.1 top data.
The actual polygon endpoints are obtained from the background integral cutoff.
The full BN-05 family remains the open predecessor. -/
theorem bndExt_fixed_common_chart_of_bn05
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb vStar Vsharp εStar κ₁ : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) rbg p)
    (ha : 0 < εa) (hab : εa < εb) (hb : εb < eps1 uIn)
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
    (_hJ : Icc εa εb ⊆ Ioo 0 εStar),
    ∀ ε₀ ∈ Icc εa εb,
      ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀)) Ωe re φe ∧
        (EqOn Ωe (Ω ε₀) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀)) ∧
          EqOn re (r ε₀) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀)) ∧
          EqOn φe (φ ε₀) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀))) ∧
        (∀ p ∈ bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀) ∩ centerLine,
          re p=0 ∧ partialV (bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀)) re p=1/2 ∧
          Ωe p=1 ∧ φe p=(1-ε₀)*(-(b0c n)*Real.log (-p.1))) ∧
        (∀ p ∈ bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀), p ∉ centerLine → 0 < re p) ∧
        (∀ v ∈ Icc (Elem.uEps ε₀) (X ε₀),
          let p := (uEps ε₀,v)
          Ωe p=(2 : ℝ)^(ε₀*(2-ε₀))*(Ωξ p/partialV D rξ p)^((1-ε₀)^2)*
              partialV D rξ p ∧ re p=rξ p ∧ φe p=(1-ε₀)*φξ p) := by
  intro H J G D Ωξ rξ φξ X cone hBn05 hJ ε₀ hε₀
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn huIn1 (ha.trans_le hε.1)).mpr (hε.2.trans_lt hb)).1
  obtain ⟨_,_,_,_,hpoly,_,_⟩ :=
    bndStability_fixed_background_chart hn huIn hV0 hs hslope ha hab hsmall hvStar hVsharp hVfit
  have hdomain := hpoly ε₀ hε₀
  let Ωd := fun (ε : ℝ) (p : ℝ × ℝ) =>
    (2 : ℝ)^(ε*(2-ε))*(Ωξ p/partialV D rξ p)^((1-ε)^2)*partialV D rξ p
  let φd := fun (ε : ℝ) (p : ℝ × ℝ) => (1-ε)*φξ p
  obtain ⟨σ,hσ,hσ1,Ωe,re,φe,hsol,heq,hcentre,hpos,htop⟩ :=
    bndExt_of_bn05 (Ωd := Ωd) (rd := fun _ => rξ) (φd := φd) hΛ hBn05
      ε₀ (hJ hε₀) hdomain.1 hdomain.2.1
  obtain ⟨_,_,hB⟩ := hBn05
  refine ⟨σ,hσ,hσ1,Ωe,re,φe,hsol,heq,hcentre,hpos,?_⟩
  intro v hv
  obtain ⟨hΩ,hr,hφ⟩ := htop v hv
  obtain ⟨hΩd,hrd,hφd⟩ := (hB ε₀ (hJ hε₀)).2.2.1 (uEps ε₀,v) ⟨rfl,hv⟩
  exact ⟨hΩ.trans hΩd,hr.trans hrd,hφ.trans hφd⟩

end CriticalCollapse.BnChainE
