module

public import CriticalCollapse.Proofs.Mga268.Maximal
public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.Elem.DataMass

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO

/-- Graph node C3-FWD#maximal-c2-is-T (858–868): landed GT-MAX2 supplies existence
and the full MG-APP conclusion supplies domain equality. The mass-margin
clauses are retained in the predecessor hypothesis, although only its data
and domain clauses are needed. The source finite cone has positive radius.
The mass-gap threshold is fixed before the family member epsilon. -/
theorem c3Fwd_maximalC2IsT_of_inputs {n : ℕ} {Λ V0 εfam εMG : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hεfam : εfam ≤ εMG)
    (hMGApp : 0 < εMG ∧ ∀ ε ∈ Ioo 0 εMG,
      let R := forwardRadius rbg V0 ε
      let d := forwardDatum n rbg φbg V0 ε
      ContDiffOn ℝ 3 d (Icc 0 R) ∧
      Elem.dataMass Λ R d R ≤ 1-(7/4:ℝ)/Elem.dataGamma R d R ∧
      1-(7/4:ℝ)/Elem.dataGamma R d R < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D Ω r φ → D = domainOfDependence R)
    (ε : ℝ) (hε : ε ∈ Ioo 0 εfam)
    (hR : 0 < forwardRadius rbg V0 ε) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (∃ Ω r φ : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω r φ) ∧
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R d D Ω r φ → D = domainOfDependence R := by
  dsimp only
  have hMG := hMGApp.2 ε ⟨hε.1,hε.2.trans_le hεfam⟩
  obtain ⟨D,Ω,r,φ,hmax,_⟩ := Mga268.gtMax2_exists_unique hΛ hR (Or.inl hMG.1)
  have hD := hMG.2.2.2 D Ω r φ hmax
  exact ⟨⟨Ω,r,φ,hD ▸ hmax⟩,hMG.2.2.2⟩

end CriticalCollapse.C3Fwd
