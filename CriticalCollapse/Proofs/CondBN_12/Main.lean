module

public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_11
public import CriticalCollapse.Proofs.Skel.BN_21
public import CriticalCollapse.Proofs.Skel.BN_DEF
public import CriticalCollapse.Proofs.Skel.BN_12
import CriticalCollapse.Proofs.C3xK.CentreParity
import CriticalCollapse.Proofs.B0ChainA.SolutionPasting

@[expose] public section

namespace CriticalCollapse.Cond

open Set CentreExt

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Glue the two common-gauge solutions on the full triangle, then restrict to
the family radius. The audited target already supplies the margin, common-gauge
pieces, centre ordering and family trace. The four predecessor parameters
retain the fixed interface for instantiation. -/
theorem BN_12_of_skel (h_BN_10 : Skel.BN_10) (h_BN_11 : Skel.BN_11)
    (h_BN_21 : Skel.BN_21) (h_BN_DEF : Skel.BN_DEF) : Skel.BN_12 := by
  intro n hn Λ hΛ CE hCE κ₁ uIn huIn V₀ hV₀ V₆ hV₆ Ωb rb VSharp rIn εFam hεFam
    K Ω r φ T X family hFamily ε hε t cut G I Gi g gi H Hi ρ₀ Wc W₀ WEnd B F ΩB rB φB
    hWc hWc₀ hW₀ hEnd hB hRCB hData ΩF rF φF PF ΩFm rFm φFm hF hRCF hSeam D
  have hrIn : 0 < rIn := by linarith only [hWc, hWc₀, hW₀]
  have hWcEnd : Wc < WEnd := hWc₀.trans (hW₀.trans hEnd)
  obtain ⟨geometry⟩ := C3xK.bn09_triangular_geometry hWc hWcEnd
  obtain ⟨ΩS, rS, φS, eΩB, eΩF, erB, erF, eφB, eφF, hΩS, hrS, hφS⟩ :=
    C3xK.bn09_gluing geometry hB hF hRCB hRCF
      (fun W hW => (hSeam W hW).1)
      (fun W hW => (hSeam W hW).2.1)
      (fun W hW => (hSeam W hW).2.2)
  have hSolution := B0ChainA.glue_solution_of_field_agreement hB hF
    ⟨eΩB, erB, eφB⟩ ⟨eΩF, erF, eφF⟩ hΩS hrS hφS
  have hCover : D ⊆ B ∪ F := by
    intro p hp
    have hTop : p.2 ≤ WEnd := hp.2.2.trans hEnd.le
    rcases le_total p.1 Wc with hLeft | hRight
    · exact Or.inl ⟨⟨hp.1, hp.2.1, hTop⟩, hLeft⟩
    · exact Or.inr ⟨hRight, hp.2.1, hTop⟩
  have hUnique : UniqueDiffOn ℝ D := uniqueDiffOn_centreTriangle (by positivity)
  have hCentre {S : Set (ℝ × ℝ)} {Ω' r' : ℝ × ℝ → ℝ}
      (hSub : S ⊆ B ∪ F) (hUniqueS : UniqueDiffOn ℝ S)
      (hRegular : Gt36Q.Gluing.GluingRegularCentre Λ S Ω' r')
      (eΩ : EqOn ΩS Ω' S) (er : EqOn rS r' S) {p : ℝ × ℝ} (hp : p ∈ D) (hpS : p ∈ S) :
      (0 ≤ rS p ∧ (rS p = 0 ↔ p ∈ centerLine)) ∧
        (p ∈ centerLine → hawkingMass Λ D ΩS rS p = 0) := by
    rcases (show p.1 ≤ p.2 from hp.2.1).eq_or_lt with he | hlt
    · have ep : p = (p.1, p.1) := Prod.ext rfl he.symm
      have hZero : rS p = 0 := by
        rw [er hpS, ep]
        exact hRegular.radiusZero p.1 (ep ▸ hpS)
      refine ⟨⟨hZero.ge, fun _ => he, fun _ => hZero⟩, fun _ => ?_⟩
      have hd := hrS.differentiableOn (by norm_num) p (hCover hp)
      have hMass : hawkingMass Λ D ΩS rS p = hawkingMass Λ S Ω' r' p := by
        unfold hawkingMass
        rw [Model2.partialU_subset hCover hUnique hp hd,
          Model2.partialV_subset hCover hUnique hp hd,
          ← Model2.partialU_subset hSub hUniqueS hpS hd,
          ← Model2.partialV_subset hSub hUniqueS hpS hd,
          DoubleNull.partialU_congr er hpS, DoubleNull.partialV_congr er hpS, eΩ hpS, er hpS]
      rw [hMass, ep]
      exact hRegular.massZero p.1 (ep ▸ hpS)
    · have hPos : 0 < rS p := (er hpS).symm ▸ hRegular.radiusPositive p hpS hlt
      exact ⟨⟨hPos.le, fun hz => (hPos.ne' hz).elim, fun hc => (hlt.ne hc).elim⟩,
        fun hc => (hlt.ne hc).elim⟩
  have hRegular (p : ℝ × ℝ) (hp : p ∈ D) :
      (0 ≤ rS p ∧ (rS p = 0 ↔ p ∈ centerLine)) ∧
        (p ∈ centerLine → hawkingMass Λ D ΩS rS p = 0) := by
    rcases hCover hp with hpB | hpF
    · exact hCentre subset_union_left hB.2.1 hRCB eΩB erB hp hpB
    · exact hCentre subset_union_right hF.2.1 hRCF eΩF erF hp hpF
  refine ⟨ΩS, rS, φS, eΩB.mono inter_subset_right, erB.mono inter_subset_right,
    eφB.mono inter_subset_right, eΩF.mono inter_subset_right, erF.mono inter_subset_right,
    eφF.mono inter_subset_right, hrIn, Subset.rfl, ⟨univ, isOpen_univ, by simp [D]⟩,
    (fun _ _ _ hq _ _ => hq), ?_, Model2.isDoubleNullSolution_mono hSolution hCover hUnique,
    (fun p hp => (hRegular p hp).1), (fun p hp => (hRegular p hp).2), ?_⟩
  · intro p hp
    exact ⟨hp.1.ge, hp.1.symm ▸ hp.2.1, hp.2.2⟩
  · intro p hp
    have hpB : p ∈ B := ⟨⟨hp.1.ge, hp.1.symm ▸ hp.2.1, hp.2.2.trans hEnd.le⟩,
      hp.1.trans_le hWc.le⟩
    have hW : p.2 ∈ Icc 0 (2 * rIn) := hp.2
    have hρ : p.2 / 2 ∈ Icc 0 rIn := ⟨by linarith only [hW.1], by linarith only [hW.2]⟩
    rw [erB hpB, eφB hpB, show p = (0, p.2) from Prod.ext hp.1 rfl]
    exact ⟨(hData p.2 hW).1, (hData p.2 hW).2.trans ((hFamily ε hε) hρ).symm⟩

end CriticalCollapse.Cond
