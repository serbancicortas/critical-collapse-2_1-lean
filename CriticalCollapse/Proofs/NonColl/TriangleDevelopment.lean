module

public import CriticalCollapse.Proofs.C3xK.CentreParity
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Proofs.NonColl.Family
public import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section

namespace CriticalCollapse.NonColl

open Set C3xK Gt36Q.Gluing

/-- Graph node BN-12 (BRANCH-NEGATIVE L.359–365, BNASM-CLOSE §6.2).
In the common model gauge, matching outgoing data and the two regular
centres yield a glued classical solution. Restricting to the closed
triangle preserves the field equations and the zero centre mass, up to
and including the top vertex. -/
theorem bn12_development_of_commonGauge
    {Λ rIn a b : ℝ} {d : ℝ → ℝ}
    {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hac : a < 2 * rIn) (hcb : 2 * rIn ≤ b)
    (hB : IsDoubleNullSolution 3 Λ (centreLeftPiece 0 a b) ΩB rB φB)
    (hF : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle a b) ΩF rF φF)
    (hCentreB : GluingRegularCentre Λ (centreLeftPiece 0 a b) ΩB rB)
    (hCentreF : GluingRegularCentre Λ (CentreExt.centreTriangle a b) ΩF rF)
    (hCone : ∀ v ∈ Icc a b,
      ΩB (a,v) = ΩF (a,v) ∧ rB (a,v) = rF (a,v) ∧ φB (a,v) = φF (a,v))
    (hData : ∀ p ∈ initialCone rIn, rB p = p.2 / 2 ∧ φB p = d (p.2 / 2)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩB (centreLeftPiece 0 a b) ∧
      EqOn r rB (centreLeftPiece 0 a b) ∧
      EqOn φ φB (centreLeftPiece 0 a b) ∧
      EqOn Ω ΩF (CentreExt.centreTriangle a b) ∧
      EqOn r rF (CentreExt.centreTriangle a b) ∧
      EqOn φ φF (CentreExt.centreTriangle a b) ∧
      IsDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ := by
  let B := centreLeftPiece 0 a b
  let F := CentreExt.centreTriangle a b
  let T := domainOfDependence rIn
  have hab := hac.trans_le hcb
  obtain ⟨G⟩ := bn09_triangular_geometry ha hab
  obtain ⟨Ω,r,φ,hΩB,hΩF,hrB,hrF,hφB,hφF,hΩ,hr,hφ⟩ :=
    bn09_gluing G hB hF hCentreB hCentreF
      (fun v hv => (hCone v hv).1) (fun v hv => (hCone v hv).2.1)
      (fun v hv => (hCone v hv).2.2)
  have hs := B0ChainA.glue_solution_of_field_agreement hB hF
    ⟨hΩB,hrB,hφB⟩ ⟨hΩF,hrF,hφF⟩ hΩ hr hφ
  have hT : T ⊆ B ∪ F := by
    intro p hp
    have hp' : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * rIn := hp
    by_cases he : p.1 ≤ a
    · exact Or.inl ⟨⟨hp'.1,hp'.2.1,hp'.2.2.trans hcb⟩,he⟩
    · exact Or.inr ⟨(lt_of_not_ge he).le,hp'.2.1,hp'.2.2.trans hcb⟩
  have hcut : 0 < 2 * rIn := ha.trans hac
  have hTU : UniqueDiffOn ℝ T := CentreExt.uniqueDiffOn_centreTriangle hcut
  have hMass {S : Set (ℝ × ℝ)} {ΩS rS : ℝ × ℝ → ℝ}
      (hS : S ⊆ B ∪ F) (hSU : UniqueDiffOn ℝ S)
      (eΩ : EqOn Ω ΩS S) (er : EqOn r rS S)
      {p : ℝ × ℝ} (hp : p ∈ T) (hpS : p ∈ S) :
      hawkingMass Λ T Ω r p = hawkingMass Λ S ΩS rS p := by
    have hd := (hr.differentiableOn (by norm_num)) p (hT hp)
    unfold hawkingMass
    rw [Model2.partialU_subset hT hTU hp hd, Model2.partialV_subset hT hTU hp hd,
      ← Model2.partialU_subset hS hSU hpS hd, ← Model2.partialV_subset hS hSU hpS hd,
      DoubleNull.partialU_congr er hpS, DoubleNull.partialV_congr er hpS, eΩ hpS, er hpS]
  have hRadius {S : Set (ℝ × ℝ)} {ΩS rS : ℝ × ℝ → ℝ}
      (hC : GluingRegularCentre Λ S ΩS rS) (e : EqOn r rS S)
      {p : ℝ × ℝ} (hp : p ∈ S) (hle : p.1 ≤ p.2) :
      0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine) := by
    rw [e hp]
    rcases hle.eq_or_lt with he | hlt
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hz := hC.radiusZero p.1 (ep ▸ hp)
      rw [ep,hz]
      exact ⟨le_rfl,by simp [centerLine]⟩
    · have hrp := hC.radiusPositive p hp hlt
      exact ⟨hrp.le,by simp [hrp.ne', centerLine, hlt.ne]⟩
  have hInitial : initialCone rIn ⊆ B := by
    intro p hp
    have hp' : p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * rIn := hp
    exact ⟨⟨hp'.1.ge,hp'.1.symm ▸ hp'.2.1,hp'.2.2.trans hcb⟩,hp'.1.trans_le ha.le⟩
  refine ⟨Ω,r,φ,hΩB,hrB,hφB,hΩF,hrF,hφF,?_⟩
  refine ⟨by linarith, Subset.rfl, ⟨univ,isOpen_univ,by simp⟩,
    fun _ _ _ hq _ _ => hq, ?_, Model2.isDoubleNullSolution_mono hs hT hTU, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * rIn := hp
    exact ⟨hp'.1.ge,hp'.1.symm ▸ hp'.2.1,hp'.2.2⟩
  · intro p hp
    have hle : p.1 ≤ p.2 := hp.2.1
    rcases hT hp with hpB | hpF
    · exact hRadius hCentreB hrB hpB hle
    · exact hRadius hCentreF hrF hpF hle
  · intro p hp hc
    have ep : p = (p.1,p.1) := Prod.ext rfl (show p.1 = p.2 from hc).symm
    rcases hT hp with hpB | hpF
    · rw [hMass subset_union_left hB.2.1 hΩB hrB hp hpB, ep]
      exact hCentreB.massZero p.1 (ep ▸ hpB)
    · rw [hMass subset_union_right hF.2.1 hΩF hrF hp hpF, ep]
      exact hCentreF.massZero p.1 (ep ▸ hpF)
  · intro p hp
    rw [hrB (hInitial hp),hφB (hInitial hp)]
    exact hData p hp

/-- Graph nodes BN-12 and BN-13 (BRANCH-NEGATIVE L.359–381).
A development on the entire triangle induces classical C³ radial data.
It is maximal, and landed same-data uniqueness precludes a maximal
competitor whose domain is a strict subset of the triangle. -/
theorem bn13_maximality_of_triangle
    {Λ rIn : ℝ} {d : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hDev : IsDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ) :
    ContDiffOn ℝ 3 d (Icc 0 rIn) ∧
    IsMaximalDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ ∧
    ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn d D Ω' r' φ' → D = domainOfDependence rIn := by
  refine ⟨?_, ⟨hDev, ?_⟩, ?_⟩
  · let p : ℝ → ℝ × ℝ := fun ρ => (0, 2 * ρ)
    have hp : MapsTo p (Icc 0 rIn) (initialCone rIn) := by
      intro ρ hρ
      exact ⟨rfl, mul_nonneg (by norm_num) hρ.1,
        mul_le_mul_of_nonneg_left hρ.2 (by norm_num)⟩
    have hφ := hDev.2.2.2.2.2.1.2.2.2.2.1
    apply (hφ.comp (show ContDiffOn ℝ 3 p (Icc 0 rIn) by dsimp [p]; fun_prop)
      (hp.mono_right hDev.2.2.2.2.1)).congr
    intro ρ hρ
    have hd := (hDev.2.2.2.2.2.2.2.2 (p ρ) (hp hρ)).2
    dsimp only [p, Prod.snd] at hd ⊢
    rw [show 2 * ρ / 2 = ρ by ring] at hd
    exact hd.symm
  · intro D Ω' r' φ' hOther hSub _ _ _
    exact Subset.antisymm hOther.2.1 hSub
  · intro D Ω' r' φ' hMax
    have hSub := hMax.1.2.1
    have hEq (p : ℝ × ℝ) (hp : p ∈ D) :=
      GtCore148.gt19_sameData hMax.1 hDev (show p ∈ D ∩ domainOfDependence rIn from
        ⟨hp,hSub hp⟩)
    exact (hMax.2 _ Ω r φ hDev hSub
      (fun p hp => congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (hEq p hp))
      (fun p hp => congrArg (fun x : ℝ × ℝ × ℝ => x.1) (hEq p hp))
      (fun p hp => congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hEq p hp))).symm

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(BNASM-CLOSE §6.4). Apply common-gauge gluing on the same family as
the full radial convergence input. The finite positive minimum of
the convergence and development thresholds serves all conclusions. -/
theorem mainNoncollapsingProposition_inParticularFamily_of_commonGauge
    {Λ rIn εconv εdev : ℝ} {d : ℝ → ℝ → ℝ} {d₀ a b : ℝ → ℝ}
    {ΩB rB φB ΩF rF φF : ℝ → ℝ × ℝ → ℝ}
    (hεconv : 0 < εconv) (hεdev : 0 < εdev)
    (hConvergenceOnCIn : ∃ C > 0,
      ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εconv,
        ContDiffOn ℝ 2 (d (-ε)) (Icc 0 rIn) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε)
    (hPieces : ∀ ε ∈ Ioo (0 : ℝ) εdev,
      let B := centreLeftPiece 0 (a ε) (b ε)
      let F := CentreExt.centreTriangle (a ε) (b ε)
      0 < a ε ∧ a ε < 2 * rIn ∧ 2 * rIn ≤ b ε ∧
      IsDoubleNullSolution 3 Λ B (ΩB ε) (rB ε) (φB ε) ∧
      IsDoubleNullSolution 3 Λ F (ΩF ε) (rF ε) (φF ε) ∧
      GluingRegularCentre Λ B (ΩB ε) (rB ε) ∧
      GluingRegularCentre Λ F (ΩF ε) (rF ε) ∧
      (∀ v ∈ Icc (a ε) (b ε),
        ΩB ε (a ε,v) = ΩF ε (a ε,v) ∧ rB ε (a ε,v) = rF ε (a ε,v) ∧
          φB ε (a ε,v) = φF ε (a ε,v)) ∧
      (∀ p ∈ initialCone rIn, rB ε p = p.2 / 2 ∧ φB ε p = d (-ε) (p.2 / 2))) :
    let εfam := min εconv εdev
    ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ), ContDiffOn ℝ 2 (d lam) (Icc 0 rIn)) ∧
    (∀ δ > 0, ∃ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
        iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| < δ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω r φ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω r φ →
        D = domainOfDependence rIn ∧ ¬ FormsSingularity rIn D ∧
        (∀ p ∈ domainOfDependence rIn, 0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)) ∧
        (∀ p ∈ domainOfDependence rIn, p ∈ centerLine → hawkingMass Λ D Ω r p = 0)) := by
  obtain ⟨C,hC,hd₀,hConv⟩ := hConvergenceOnCIn
  apply mainNoncollapsingProposition_inParticularFamily_of_inputs (lt_min hεconv hεdev)
    ⟨C,hC,hd₀,fun ε hε => hConv ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩⟩
  intro lam hlam
  have hε : -lam ∈ Ioo (0 : ℝ) εdev :=
    ⟨neg_pos.mpr hlam.2, (neg_lt.mpr hlam.1).trans_le (min_le_right _ _)⟩
  obtain ⟨ha,hac,hcb,hB,hF,hCB,hCF,hCone,hData⟩ := hPieces (-lam) hε
  obtain ⟨Ω,r,φ,_,_,_,_,_,_,hDev⟩ :=
    bn12_development_of_commonGauge ha hac hcb hB hF hCB hCF hCone hData
  rw [neg_neg] at hDev
  obtain ⟨_,hMax,hEvery⟩ := bn13_maximality_of_triangle hDev
  exact ⟨⟨domainOfDependence rIn,Ω,r,φ,hMax⟩,hEvery⟩

end CriticalCollapse.NonColl
