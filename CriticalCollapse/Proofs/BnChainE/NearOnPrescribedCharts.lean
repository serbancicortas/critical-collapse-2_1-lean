module

public import CriticalCollapse.Proofs.BnChainE.FamilyStability
public import CriticalCollapse.Proofs.BnChainE.ExtensionFromTrace
public import CriticalCollapse.Proofs.BnChainE.SourceWindows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA Bnc181 BnChainD GtCt14

/-- Graph node BND-NC.
On the prescribed common chart, continue the reference member with
its actual top datum and prove second-jet convergence on the
translated centre strip. The reference extension and comparison
width are chosen before the sequence. -/
theorem bndNc_on_prescribed_charts_of_inputs
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb vStar Vsharp εStar κ₁ ε₀ d δL η : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {Ω r φ ΩV rV φV : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) rbg p)
    (ha : 0 < εa) (hε₀ : εa < ε₀ ∧ ε₀ < εb)
    (hvStar : vStar ∈ Ioo (uEps εa) 0)
    (hd : 0 < d) (hδL : 0 < δL) (hη : 0 < η)
    (hleft : uIn+max d η ≤ uEps εb) (hsplice : uEps εa+η ≤ vStar)
    (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ωbg rbg ε V0) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ωbg (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => rbg (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φbg (p.1,G p.2)
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) Vsharp
    let X := fun ε => H (Vcut ε)
    let KV := fun ε => {p : ℝ × ℝ |
      uIn ≤ p.1 ∧ p.1 ≤ uEps ε ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ Vcut ε}
    let K := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let toXi := fun p : ℝ × ℝ => (p.1, H p.2)
    let cone := fun ε : ℝ => {p : ℝ × ℝ | p.1=uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)}
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (K ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (KV ε) (ΩV ε) (rV ε) (φV ε) ∧
      (∀ p ∈ KV ε, ΩV ε p = Ω ε (toXi p) * derivWithin H J p.2 ∧
        rV ε p = r ε (toXi p) ∧ φV ε p = φ ε (toXi p)) ∧
      (∀ p ∈ cone ε, Ω ε p=(2 : ℝ)^(ε*(2-ε))*
          (Ωξ p/partialV D rξ p)^((1-ε)^2)*partialV D rξ p ∧
        r ε p=rξ p ∧ φ ε p=(1-ε)*φξ p) ∧
      (∀ p ∈ K ε ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (K ε) (r ε) p=1/2 ∧
        hawkingMass Λ (K ε) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ K ε,
        0 < partialV (K ε) (r ε) p) ∧
      (∀ p ∈ K ε, p ∉ centerLine → 0 < r ε p) ∧
      (∀ ξ ∈ Icc uIn (X ε), c₀ ≤ partialV (K ε) (r ε) (uIn,ξ)) ∧
      (∀ V ∈ Icc (b0VGamma n uIn) (Vcut ε),
        c₀*κ₁ ≤ partialV (KV ε) (rV ε) (uIn,V)))
    (_hJ : Icc εa εb ⊆ Ioo 0 εStar)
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
              partialV D rξ p ∧ re p=rξ p ∧ φe p=(1-ε₀)*φξ p) ∧
      ∃ δ > 0, δ ≤ d/2 ∧ δ ≤ min δL η ∧ δ ≤ η ∧
        ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
            uIn-(Elem.uEps (εn n)-Elem.uEps ε₀) ≤ p.1 → p.1 ≤ Elem.uEps ε₀ →
              p.1 ≤ p.2 → p.2 ≤ p.1+δ →
              bndJetError
                (bndJet (bnc04Domain (uIn-(Elem.uEps (εn n)-Elem.uEps ε₀))
                  (Elem.uEps ε₀) (X (εn n)-(Elem.uEps (εn n)-Elem.uEps ε₀)))
                  (bndField
                    (fun p => Ω (εn n) (p.1+(Elem.uEps (εn n)-Elem.uEps ε₀),
                      p.2+(Elem.uEps (εn n)-Elem.uEps ε₀)))
                    (fun p => r (εn n) (p.1+(Elem.uEps (εn n)-Elem.uEps ε₀),
                      p.2+(Elem.uEps (εn n)-Elem.uEps ε₀)))
                    (fun p => φ (εn n) (p.1+(Elem.uEps (εn n)-Elem.uEps ε₀),
                      p.2+(Elem.uEps (εn n)-Elem.uEps ε₀)))) p)
                (bndJet (bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀))
                  (bndField Ωe re φe) p) < ε := by
  intro H J G D Ωξ rξ φξ Vcut X KV K toXi cone hBn05 hJ hBnc0906
  have hab : εa < εb := hε₀.1.trans hε₀.2
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε := by
    have hmono := bn01_strictAntiOn.antitoneOn (ha.trans_le hε.1)
      (ha.trans_le hab.le) hε.2
    linarith only [hmono,hleft,hd,le_max_left d η]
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
  obtain ⟨_,_,hB⟩ := hBn05
  obtain ⟨hB₀,_,_,htop₀,hcentre₀,_,_,_,_⟩ := hB ε₀ (hJ ⟨hε₀.1.le,hε₀.2.le⟩)
  have hmem : ε₀ ∈ Icc εa εb := ⟨hε₀.1.le,hε₀.2.le⟩
  obtain ⟨σ,hσ,hσ1,Ωe,re,φe,hBe,heq,hce,hre,htop⟩ :=
    bndExt_fixed_member_of_source_data hn hΛ huIn hV0 hs hslope ha hab hsmall
      hvStar hVsharp hVfit hmem hB₀
      (fun p hp => by
        obtain ⟨hr,hΩ,hder,_,hφ⟩ := hcentre₀ p hp
        exact ⟨hr,hΩ,hder,hφ⟩)
      (fun ξ hξ => htop₀ (uEps ε₀,ξ) ⟨rfl,hξ⟩)
  let Gc := fun t : ℝ => (1-ε₀)*(-(b0c n)*Real.log (-t))
  let A := fC2Norm (uIn-2*σ) ((Elem.uEps ε₀-d/4)-(uIn-2*σ)) Gc+1
  let δ := min (d/2) (min (min δL η) (min η (delta14 (4*(1+|Λ|+A^2)))))
  have hall (εn : ℕ → ℝ) (hεn : ∀ n, εn n ∈ Icc εa εb)
      (hlim : Tendsto εn atTop (𝓝 ε₀)) :=
    bndNc_full_near_strip (q := b0c n) hΛ hσ hd hδL hη (hJ hmem).1 rfl
      (fun _ => rfl) hlim (hgeometry ε₀ hmem).1 (hgeometry ε₀ hmem).2
      (fun n => (hgeometry (εn n) (hεn n)).1)
      (fun n => (hgeometry (εn n) (hεn n)).2)
      (fun n => (hB (εn n) (hJ (hεn n))).1)
      (fun n => (hB (εn n) (hJ (hεn n))).2.2.2.2.2.2.1)
      (fun n t ht => by
        obtain ⟨hz,hΩ,hv,_,hφ⟩ := (hB (εn n) (hJ (hεn n))).2.2.2.2.1 (t,t) ⟨ht,rfl⟩
        exact ⟨hz,hv,hΩ,hφ⟩)
      (hB ε₀ (hJ hmem)).1 hBe hre
      (fun t ht => hce (t,t) ⟨ht,rfl⟩)
      ⟨heq.1.symm,heq.2.1.symm,heq.2.2.symm⟩ (hBnc0906 εn hεn hlim)
  have hconst := hall (fun _ => ε₀) (fun _ => hmem) tendsto_const_nhds
  refine ⟨σ,hσ,hσ1,Ωe,re,φe,hBe,heq,hce,hre,htop,δ,
    hconst.1,hconst.2.1,hconst.2.2.1,hconst.2.2.2.1,?_⟩
  intro εn hεn hlim
  exact (hall εn hεn hlim).2.2.2.2

end CriticalCollapse.BnChainE
