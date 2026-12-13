module

public import CriticalCollapse.Proofs.B0ChainA.ActualPasting
public import CriticalCollapse.Proofs.B0x287.Covering

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainC

open Set B0 B0x287 Elem B0ChainA

/-- Graph node B0-SOL / B0-EXTPOS (431-435):
retain the actual exterior field identities through the curved-domain pasting.
This helper repeats the source centre transport while reusing the proved
pasting theorem; it does not assume any positivity or gauge proof step. -/
theorem b0Sol_withBoth_of_negativeData {n : ℕ} (hn : 1 ≤ n) {uIn V0 Λ : ℝ}
    (_huIn : uIn < 0) (hV0 : 0 < V0)
    {Ωm rm φm Ωp rp φp : ℝ × ℝ → ℝ}
    (hm : IsDoubleNullSolution 3 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} Ωm rm φm)
    (hp : IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ωp rp φp)
    (hφ : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j] φm (u,0) =
        (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φp (u,0))
    (hl : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j]
        (fun p => Real.log (Ωm p)) (u,0) =
      (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun p => Real.log (Ωp p)) (u,0))
    (hr : ∀ j : ℕ, j ≤ 4 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j] rm (u,0) =
        (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] rp (u,0))
    (hnegativeData :
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωm) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rm (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φm (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rm (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} Ωm rm (u,b0VGamma n u) = 0 ∧
        φm (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} rm (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω Ωm {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} ∧
       EqOn r rm {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} ∧
       EqOn φ φm {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}) ∧
      (EqOn Ω Ωp (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn r rp (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn φ φp (Ico uIn 0 ×ˢ Icc 0 V0)) ∧
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2 := by
  obtain ⟨Ω,r,φ,heM,heP,hsol⟩ := b0Sol_paste_actual_domain hn _huIn hV0 hm hp hφ hl hr
  let Dm := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let P := b0P n uIn V0
  have hsub : Dm ⊆ P := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV0.le⟩
  have map : MapsTo (toUV n) (b0D uIn) Dm := by
    intro p hp
    have hh : toUV n p ∈ toUV n '' b0D uIn := mem_image_of_mem _ hp
    rw [toUV_image_b0D hn] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.le⟩
  have eU : EqOn (partialU P r) (partialU Dm rm) Dm := by
    intro p hp
    exact (Model2.partialU_subset hsub hm.2.1 hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (DoubleNull.partialU_congr heM.2.1 hp)
  have eV : EqOn (partialV P r) (partialV Dm rm) Dm := by
    intro p hp
    exact (Model2.partialV_subset hsub hm.2.1 hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (DoubleNull.partialV_congr heM.2.1 hp)
  refine ⟨Ω,r,φ,heM,heP,hsol,?_,?_⟩
  · intro k
    obtain ⟨hO,hR,hφ⟩ := hnegativeData.1 k
    refine ⟨hO.congr ?_,hR.congr ?_,hφ.congr ?_⟩
    · intro p hp
      unfold paperLapse
      rw [heM.1 (map hp)]
    · exact fun p hp => heM.2.1 (map hp)
    · exact fun p hp => heM.2.2 (map hp)
  · intro u hu
    have hDm : (u,b0VGamma n u) ∈ Dm :=
      ⟨hu.1,hu.2,le_rfl,(b0Vchart_neg (n := n) hu.2).le⟩
    obtain ⟨hR,hM,hφ,hV⟩ := hnegativeData.2 u hu
    refine ⟨(heM.2.1 hDm).trans hR,?_,(heM.2.2 hDm).trans hφ,?_⟩
    · change hawkingMass Λ P Ω r _ = 0
      unfold hawkingMass
      rw [heM.1 hDm,heM.2.1 hDm,eU hDm,eV hDm]
      exact hM
    · change partialV P r _ / _ = _
      rw [eV hDm]
      exact hV

end CriticalCollapse.B0ChainC
