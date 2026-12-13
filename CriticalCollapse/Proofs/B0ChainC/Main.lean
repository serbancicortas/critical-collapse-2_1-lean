module

public import CriticalCollapse.Proofs.B0ChainC.NoTrap
public import CriticalCollapse.Proofs.B0ChainC.Regularity
public import CriticalCollapse.Proofs.B0ChainC.Boundary
public import CriticalCollapse.Model.IsLocallyNaked

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem

section
variable {n : ℕ} {Λ κ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hVflat hB0SOL hB0EXTPOS

/-- Graph node B0-MAIN (BRANCH-ZERO L.32-58, L.599-604): the six
source clauses for every positive branch cutoff of the same fixed background.
The complete SOL and EXTPOS conclusions remain open. DATA, DEV, MAX,
ALLMAX, BDRY, NOTRAP and all required regularity are derived internally.
No target radius or new background instance is selected in this theorem. -/
theorem b0Main_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let φ0 := initialScalar n uIn V0 r φ
    let D := gaugeD rIn vStar
    let Ωm := gaugeLapse n uIn V0 Ω2 r
    let rm := gaugeRadius n uIn V0 r
    let φm := gaugeScalar n uIn V0 r φ
    (0 < rIn ∧ ContDiffOn ℝ 3 φ0 (Icc 0 rIn)) ∧
    IsMaximalDevelopment 3 Λ rIn φ0 D Ωm rm φm ∧
    (∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φ0 D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' Ωm D ∧ EqOn r' rm D ∧ EqOn φ' φm D) ∧
    (D ≠ domainOfDependence rIn ∧ (∀ p ∈ D, 0 < partialV D rm p) ∧
      (centralSingularBoundary D).Nonempty) ∧
    ((vStar,vStar) ≠ (2 * rIn,2 * rIn) ∧
      centerEndpoint D = {(vStar,vStar)} ∧
      Geom.IsFirstSingularPoint rIn D (vStar,vStar) ∧
      closure D \ D = {(vStar,vStar)} ∪ centralSingularBoundary D ∧
      singularBoundary rIn D = ∅) ∧
    (ContDiffOn ℝ 3 Ωm D ∧ ContDiffOn ℝ 4 rm D ∧ ContDiffOn ℝ 3 φm D) := by
  intro rIn vStar φ0 D Ωm rm φm
  have hDev := b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  have hMax := b0Max_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  have hData := b0Data_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  obtain ⟨_,_,hCentre,hNe,hFirst,hDT,_,hCentral,_,_,hSingular,_,hSplit⟩ :=
    b0Bdry hG.2.2.1.1 hG.2.2.1.2.1 rfl
  exact ⟨⟨hDev.1,hData.2.1⟩,⟨hDev,hMax⟩,
    b0Allmax_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS,
    ⟨hDT,b0Notrap_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS,hCentral⟩,
    ⟨hNe,hCentre,hFirst,hSplit,hSingular⟩,
    b0ClassA5_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS⟩

/-- Graph node B0-MAIN (BRANCH-ZERO L.46-55): the zero
branch satisfies the formalized locally naked predicate, including every point of
the nontrivial outgoing boundary segment up to the outer cutoff. -/
theorem b0Main_locallyNaked_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsLocallyNaked rIn D (gaugeRadius n uIn V0 r) := by
  intro rIn D
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  obtain ⟨_,hbd,hcentre,_,_,hne,_⟩ := b0Bdry hG.2.2.1.1 hG.2.2.1.2.1 rfl
  change centerEndpoint D = _ at hcentre
  change closure D \ D = _ at hbd
  refine ⟨hne,b0Notrap_noTrappedCircle_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS,
    (gaugeF uIn r 0,gaugeF uIn r 0),?_,hG.2.2.1.2.1,?_⟩
  · rw [hcentre]
    exact mem_singleton _
  · intro v hv
    rw [hbd]
    exact ⟨rfl,hv.1.le,hv.2⟩

end

section
variable {n : ℕ} {Λ κ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hB0SOL hB0EXTPOS

/-- Graph node B0-MAIN (BRANCH-ZERO L.32-58, L.599-604), uniform
cutoff form: first fix the background fields, cone and width and their full
predecessor conclusions, then quantify over every positive cutoff. The six
conclusions are stated directly with the original order and same fields. -/
theorem b0Main_allCutoffs_of_inputs :
    ∀ Vflat ∈ Ioc 0 V0,
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let φ0 := initialScalar n uIn V0 r φ
    let D := gaugeD rIn vStar
    let Ωm := gaugeLapse n uIn V0 Ω2 r
    let rm := gaugeRadius n uIn V0 r
    let φm := gaugeScalar n uIn V0 r φ
    (0 < rIn ∧ ContDiffOn ℝ 3 φ0 (Icc 0 rIn)) ∧
    IsMaximalDevelopment 3 Λ rIn φ0 D Ωm rm φm ∧
    (∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φ0 D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' Ωm D ∧ EqOn r' rm D ∧ EqOn φ' φm D) ∧
    (D ≠ domainOfDependence rIn ∧ (∀ p ∈ D, 0 < partialV D rm p) ∧
      (centralSingularBoundary D).Nonempty) ∧
    ((vStar,vStar) ≠ (2 * rIn,2 * rIn) ∧
      centerEndpoint D = {(vStar,vStar)} ∧
      Geom.IsFirstSingularPoint rIn D (vStar,vStar) ∧
      closure D \ D = {(vStar,vStar)} ∪ centralSingularBoundary D ∧
      singularBoundary rIn D = ∅) ∧
    (ContDiffOn ℝ 3 Ωm D ∧ ContDiffOn ℝ 4 rm D ∧ ContDiffOn ℝ 3 φm D) := by
  intro Vflat hVflat
  exact b0Main_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS

end

end CriticalCollapse.B0ChainC
