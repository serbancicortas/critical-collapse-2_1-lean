module

public import CriticalCollapse.Proofs.BnChainE.SourceStability
public import CriticalCollapse.Proofs.BnChainE.ParameterClosure

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181 GtCt14

/-- Graph node BND-THMp, complete-family analytic implication
( C-5).
The named BN-05 input retains its entire family conclusion, including
both charts and the common initial-cone lower bound. The named
BNC09-06 input retains both uniform convergence clauses and the
radius C3 limit. The reference extension is constructed before any
sequence is selected. Prescribed data give the actual top traces;
the proved stability chain and local sequence closure then give the
parameter limit for the original full-cone area-radius datum.
Background, chart and prescribed-data instances remain explicit
analytic inputs, pending their complete source exports. -/
theorem bndThmp_family_of_inputs
    {q Λ uIn εStar κ₁ εa εb ε₀ R d δL η : ℝ}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (hJ : Icc εa εb ⊆ Ioo 0 εStar)
    (hε₀ : εa < ε₀ ∧ ε₀ < εb)
    (hR : 0 < R) (hd : 0 < d) (hδL : 0 < δL) (hη : 0 < η)
    (hgeometry : ∀ ε ∈ Icc εa εb,
      uIn ≤ Elem.uEps ε-max d η ∧ Elem.uEps ε+η ≤ X ε)
    (hX : ContinuousOn X (Icc εa εb))
    (hD : UniqueDiffOn ℝ Dbg)
    (hΩbg : ContDiffOn ℝ 2 Ωbg Dbg) (hrbg : ContDiffOn ℝ 3 rbg Dbg)
    (hφbg : ContDiffOn ℝ 2 φbg Dbg)
    (hposbg : ∀ p ∈ Dbg, 0 < Ωbg p ∧ 0 < partialV Dbg rbg p)
    (hmap : ∀ ε ∈ Icc εa εb, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      (Elem.uEps ε,ξ) ∈ Dbg)
    (hdata : ∀ ε ∈ Icc εa εb, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      (Elem.uEps ε,ξ) ∈ cone ε ∧
        bndField (Ωd ε) (rd ε) (φd ε) (Elem.uEps ε,ξ) =
          bndTopData Dbg Ωbg rbg φbg ε ξ)
    (hmargin : R < r ε₀ (uIn,X ε₀))
    (hBnc0906 : ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) →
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
       UniformJetLimit 2 L (fun n => φ (εn n)) (φ ε₀))) :
    Tendsto (fun ε => YClass.ckNorm 2 R
      ((fun ξ => φ ε (uIn,ξ)) ∘
          Function.invFunOn (fun ξ => r ε (uIn,ξ)) (Icc uIn (X ε)) -
        (fun ξ => φ ε₀ (uIn,ξ)) ∘
          Function.invFunOn (fun ξ => r ε₀ (uIn,ξ)) (Icc uIn (X ε₀))))
      (𝓝[Ioo 0 εStar] ε₀) (𝓝 0) := by
  have hmem : ε₀ ∈ Icc εa εb := ⟨hε₀.1.le,hε₀.2.le⟩
  have hεa : 0 < εa := (hJ ⟨le_rfl,(hε₀.1.trans hε₀.2).le⟩).1
  have hab : εa < εb := hε₀.1.trans hε₀.2
  have hwidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : Elem.uEps ε < X ε := by
    linarith [(hgeometry ε hε).2]
  have hleft (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < Elem.uEps ε := by
    have hm := le_max_right d η
    linarith [(hgeometry ε hε).1]
  obtain ⟨σ,hσ,_,Ωe,re,φe,hBe,heq,hce,hre,htop⟩ :=
    bndExt_of_bn05 hΛ hBn05 ε₀ (hJ hmem) (hleft ε₀ hmem) (hwidth ε₀ hmem)
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  have htrace (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      EqOn (fun ξ => bndField (Ω ε) (r ε) (φ ε) (Elem.uEps ε,ξ))
        (bndTopData Dbg Ωbg rbg φbg ε) (Icc (Elem.uEps ε) (X ε)) := by
    intro ξ hξ
    obtain ⟨hp,hprescribed⟩ := hdata ε hε ξ hξ
    obtain ⟨hΩ,hr,hφ⟩ := (hB ε (hJ hε)).2.2.1 _ hp
    simpa only [bndField,hΩ,hr,hφ] using hprescribed
  have href : EqOn (fun ξ => bndField Ωe re φe (Elem.uEps ε₀,ξ))
      (bndTopData Dbg Ωbg rbg φbg ε₀) (Icc (Elem.uEps ε₀) (X ε₀)) := by
    intro ξ hξ
    obtain ⟨hΩ,hr,hφ⟩ := htop ξ hξ
    simpa only [bndField,hΩ,hr,hφ] using htrace ε₀ hmem hξ
  apply bndThmp_parameter_closure hε₀
  intro εn hεn hlim
  apply bndThmp_source_fields (q := q) hR hεa hab hmem hεn (fun _ => rfl) rfl hX hD
    hΩbg hrbg hφbg hposbg hwidth hmap
    (fun n => htrace (εn n) (hεn n)) href
    (fun n => (hB (εn n) (hJ (hεn n))).2.2.2.2.1)
    (hB ε₀ (hJ hmem)).2.2.2.2.1 hmargin hΛ hσ hd hδL hη rfl
    (fun _ => rfl) hlim (hgeometry ε₀ hmem).1 (hgeometry ε₀ hmem).2
    (fun n => (hgeometry (εn n) (hεn n)).1)
    (fun n => (hgeometry (εn n) (hεn n)).2)
    (fun n => (hB (εn n) (hJ (hεn n))).1)
    (fun n => (hB (εn n) (hJ (hεn n))).2.2.2.2.2.1)
    _ (hB ε₀ (hJ hmem)).1 hBe hre _
    ⟨heq.1.symm,heq.2.1.symm,heq.2.2.symm⟩ (hBnc0906 εn hεn hlim)
  · intro n t ht
    obtain ⟨hz,hΩ,hv,_,hφ⟩ := (hB (εn n) (hJ (hεn n))).2.2.2.1 (t,t) ⟨ht,rfl⟩
    exact ⟨hz,hv,hΩ,hφ⟩
  · intro t ht
    exact hce (t,t) ⟨ht,rfl⟩

end CriticalCollapse.BnChainE
