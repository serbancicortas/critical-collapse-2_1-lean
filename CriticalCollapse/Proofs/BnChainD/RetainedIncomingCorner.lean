module

public import CriticalCollapse.Proofs.BnChainD.IncomingCornerAgreement
public import CriticalCollapse.Proofs.BnChainC.RetainedCornerCutoff

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set B0 B0x287 B0ChainB Bnc181 Gcc258 CentreExt GGGou2 Elem B03265 Loc4 Bnc04b SmallSet2.Unique BnChainA BnChainB BnChainC GtCt14

/-- Graph node BNC09-06. At the retained cutoff,
apply the complete corner identification to the full
BN-05 family. The closed incoming edge then has the same jets as the
landed BNC09-03 reference. The width is chosen on the compact interval
before the parameter. -/
theorem bnc0906_incoming_jets_at_retained_cutoff_of_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
    {uIn V0 : ℝ} (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P N uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse N Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV N p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV N p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma N u)=0 ∧
        hawkingMass Λ (b0P N uIn V0) Ω2 rbg (u,b0VGamma N u)=0 ∧
        φbg (u,b0VGamma N u)=-b0c N*Real.log (-u) ∧
        partialV (b0P N uIn V0) rbg (u,b0VGamma N u)/
          (2*(N:ℝ)*|b0VGamma N u|^(2*(N:ℝ)-1))=1/2) :
    ∀ {εa εb ε₂ εStar Vsharp : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    (∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p) →
    0 < Vsharp →
    (∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV N uIn V0 Ω2 rbg ε V0) →
    let Vcut := fun ε => Function.invFunOn (bnTildeV N uIn V0 Ω2 rbg ε) (Icc 0 V0) Vsharp
    ∃ δ > 0, δ ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)},
    let Oold := fun e => bnc09PhysicalConeLapse N uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate N (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma N (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma N (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c N)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),
    ∀ ε ∈ Icc εa εb, ∀ η ∈ Ioc 0 δ,
    let c := uEps ε
    let σ := bncCornerEta0 (b0c N) Λ uIn εa εb
    let R := bncCornerSigma (b0c N) Λ uIn εa εb ε
    let S := centreTriangle (c-σ) (c+σ)
    let Q := cornerNullRectangle c η η
    let ω := fun p => Real.log (Ω ε p)
    Q ⊆ bnc04Domain uIn c (X ε) ∧
    ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 2 →
      wordPartial Q w (r ε) (u,c) = wordPartial S w (toNullField R.1) (u,c) ∧
      wordPartial Q w ω (u,c) = wordPartial S w (toNullField R.2.1) (u,c) ∧
      wordPartial Q w (φ ε) (u,c) = wordPartial S w (toNullField R.2.2) (u,c) := by
  intro εa εb ε₂ εStar Vsharp P hab hJ hExterior hVsharp hWidth Vcut
  obtain ⟨_,_,δ,hδ,hδσ,hcorner⟩ :=
    bnc09_identification_and_bounds_at_retained_width_of_bn05 N hn Λ hΛ huIn hu1 hV0 hbg
      hab hJ hExterior hVsharp hWidth
  have hεa : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hLeft (ε : ℝ) (he : ε ∈ Icc εa εb) : uIn ≤ uEps ε-δ := by
    have hRef := (bnc0903_reference_interval (q := b0c N) hΛ hab hJ huIn hu1 he).2.1
    linarith
  have hVcut := (bncdR_actual_cutoff_continuous hab hεa hV0 hVsharp.le
    (fun ε he => ⟨by linarith [hLeft ε he],uEps_neg (hJ he).1⟩)
    hbg.1 hExterior hWidth).1
  have chartCorner := (bnc09_prescribed_corner_chart (q := b0c N) (by omega : 1 ≤ N)
    hΛ hab huIn hu1 hJ).2.2
  refine ⟨δ,hδ,hδσ,?_⟩
  intro κ₁ Ω r φ Dmax Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 ε he η hη c σ R S Q ω
  obtain ⟨_,_,_,_,_,_,_,hr,hω,hφ,_,_,_,_,hTransfer⟩ := hcorner ε he
  obtain ⟨c₀,hc₀,hf⟩ := hBn05
  obtain ⟨⟨hrC,hωC,hφC⟩,_⟩ := hTransfer (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ)
    ⟨c₀,hc₀,fun ε he => (hf ε he).2⟩
  have hRight : c+δ ≤ X ε := (chartCorner ε he δ hδσ _ (hVcut he).1).1.le
  have hK : bnc04Domain (c-δ) c (c+δ) ⊆ D ε := fun p hp =>
    ⟨(hLeft ε he).trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hRight⟩
  have hT : centreTriangle (c-δ) c ⊆ bnc04Domain (c-δ) c (c+δ) := fun p hp =>
    ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (le_add_of_nonneg_right hδ.le)⟩
  have hQ : Q ⊆ D ε := by
    intro p hp
    rcases hp with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    apply hK
    exact ⟨by linarith [hη.2],h₂,h₂.trans h₃,by linarith [hη.2]⟩
  have heStar : ε ∈ Ioo (0 : ℝ) εStar :=
    ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hs : IsDoubleNullSolution 2 Λ (D ε) (Ω ε) (r ε) (φ ε) :=
    let ⟨_,hu,hΩ,hr,hφ,hpos,heq⟩ := (hf ε heStar).2.1
    ⟨by decide,hu,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
      hφ.of_le (by norm_num),hpos,heq⟩
  refine ⟨hQ,bnc0906_reference_incoming_jets (b0Par_c_pos N hn).le hΛ hab hJ huIn hu1 he
    hη.1 hη.2 hδσ hs (hT.trans hK) hQ ?_⟩
  intro p hp
  exact ⟨(hrC (hT hp)).trans (hr hp),(hωC (hT hp)).trans (hω hp),
    (hφC (hT hp)).trans (hφ hp)⟩

end CriticalCollapse.BnChainD
