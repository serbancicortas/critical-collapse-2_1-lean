module

public import CriticalCollapse.Proofs.BnChainE.FamilyStability
public import CriticalCollapse.Proofs.BnChainE.PrescribedTopField

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181 GtCt14

/-- Graph node BND-THMp, literal source-data family implication
.
The full BN-05 conclusion is specialized to the actual Def.6.1
power-form lapse, radius and scalar datum in the fixed source chart.
Both complete BNC09-06 convergence clauses, including radius C3,
remain explicit. The prescribed logarithmic top field, reference
extension, near/bulk stability, inverse convergence and parameter
closure are derived internally. The remaining analytic inputs are
background and common-chart instances, not renamed predecessors. -/
theorem bndThmp_prescribed_family_of_inputs
    {q Λ uIn εStar κ₁ εa εb ε₀ R d δL η : ℝ}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv : ℝ → ℝ × ℝ → ℝ}
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=(2 : ℝ)^(ε*(2-ε))*
          (Ωbg p/partialV Dbg rbg p)^((1-ε)^2)*partialV Dbg rbg p ∧
        r ε p=rbg p ∧ φ ε p=(1-ε)*φbg p) ∧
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
    (hcone : ∀ ε ∈ Icc εa εb, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      (Elem.uEps ε,ξ) ∈ cone ε)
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
  apply bndThmp_family_of_inputs hΛ hBn05 hJ hε₀ hR hd hδL hη hgeometry
    hX hD hΩbg hrbg hφbg hposbg hmap _ hmargin hBnc0906
  intro ε hε ξ hξ
  obtain ⟨hO,hv⟩ := hposbg _ (hmap ε hε ξ hξ)
  exact ⟨hcone ε hε ξ hξ,bndData_prescribed_field hO hv⟩

end CriticalCollapse.BnChainE
