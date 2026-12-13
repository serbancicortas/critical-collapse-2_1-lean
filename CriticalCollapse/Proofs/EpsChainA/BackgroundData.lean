module

public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.EpsChainA.CanonicalCone

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set B0 B0x287 Elem
open scoped ContDiff

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (L2302–2330,
VP-15): complete characteristic-data construction on the actual background.
The threshold precedes the cone; the epsilon cap precedes the fields. Both
full background inputs are retained. All trace regularity, positivity,
matching and centre data, and the canonical matching-point geometry, are
proved internally. The same witnesses supply the two ODEs and uniqueness,
the common positive C3 metric, unique C3 area scalar, and the initial traces
of every maximal C2 development. No existence of such a development is asserted. -/
theorem nonCollapsingDataOnUEpsilonDefinition_of_fullBackground
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u, b0VGamma n u) = 0 ∧
        scalar (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) radius p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)),
      ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := Elem.uEps eps
      let VC := b0VC n Λ a
      let r : ℝ → ℝ := fun v => radius (a,b0Vchart n v)
      let phi : ℝ → ℝ := fun v => scalar (a,b0Vchart n v)
      let rBar : ℝ → ℝ := fun V => radius (a,V)
      let phiBar : ℝ → ℝ := fun V => scalar (a,V)
    Elem.uEps eps < 0 ∧ |Elem.uEps eps|^(-2*eps) = 4 ∧
    let a := Elem.uEps eps
    let L := B0.b0VGamma n a
    ∃ O OB R PhiEps G psi : ℝ → ℝ,
      ContDiffOn ℝ ∞ O (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < O v) ∧ O a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
        (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v) →
        EqOn other O (Ico a 0)) ∧
      ContDiffOn ℝ 3 OB (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < OB V) ∧
      OB VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OB t))
        (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
        other VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) →
        EqOn other OB (Icc VC V0)) ∧
      (∀ V ∈ Ico VC 0, OB V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*
        O (GammaCe.inverseOutgoingChart n V)) ∧
      ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 PhiEps (Icc L V0) ∧
      ContDiffOn ℝ 3 G (Icc L V0) ∧
      (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
      (∀ V ∈ Icc L V0, 0 < G V) ∧ R L = 0 ∧
      (∀ V ∈ Ico L 0, R V = r (GammaCe.inverseOutgoingChart n V) ∧
        PhiEps V = (1-eps)*phi (GammaCe.inverseOutgoingChart n V) ∧
        G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
      (∀ V ∈ Icc VC V0, R V = rBar V ∧ PhiEps V = (1-eps)*phiBar V ∧ G V = OB V) ∧
      0 < R V0 ∧ ContDiffOn ℝ 3 psi (Icc 0 (R V0)) ∧
      (∀ V ∈ Icc L V0, psi (R V) = PhiEps V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc L V0, other (R V) = PhiEps V) →
        EqOn other psi (Icc 0 (R V0))) ∧
      (∀ (Lambda : ℝ) (D : Set (ℝ × ℝ)) (OD RD PD : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Lambda (R V0) psi D OD RD PD →
        IsDevelopment 2 Lambda (R V0) psi D OD RD PD ∧
        ∀ V ∈ Icc L V0, (0,2*R V) ∈ D ∧
          RD (0,2*R V) = R V ∧ PD (0,2*R V) = PhiEps V) := by
  obtain ⟨U,hU,_hU1,H⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  obtain ⟨epsCap,hepsCap,Hcap⟩ := H uIn huIn V0 hV0
  refine ⟨epsCap,hepsCap,?_⟩
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps a VC r phi rBar phiBar
  have hg := Hcap eps heps
  have ha : a ∈ Ico uIn 0 := ⟨hg.1.le,hg.2.1⟩
  have hVC : VC < 0 := hg.2.2.2.2.2.2.2.1
  have hstart : a < GammaCe.inverseOutgoingChart n VC := hg.2.2.2.2.2.2.2.2.1
  obtain ⟨hr,hphi,hrBar,hphiBar,hrv,hrvBar,hrmatch,hphimatch,hrCenter⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
      hB0SOL hB0EXTPOS ha hVC hstart
  exact nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces (by omega) heps.1
    hVC hV0.1 hstart hr hphi hrBar hphiBar hrv hrvBar hrmatch hphimatch hrCenter

end CriticalCollapse.EpsChainA
