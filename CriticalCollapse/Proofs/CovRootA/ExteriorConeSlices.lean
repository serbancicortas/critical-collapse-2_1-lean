module

public import CriticalCollapse.Proofs.CovRootA.SolutionClosure
public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.CovRootA
open Set B0

/-- Graph nodes COV-RESTRICT-BG and COV-RESTRICT-DERIVED
: the exterior
mixed equation differentiates each transverse cone jet as a u slice,
including its top classical order. Only the mixed source needs the extra
regularity, as supplied by the field equations. -/
theorem exteriorConeJet_hasDerivWithinAt {uIn V0 : ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0) {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (regionExt uIn V0))
    (hUV : ContDiffOn ℝ k
      (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) f))
      (regionExt uIn V0))
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k + 1) {u : ℝ} (hu : u ∈ Ico uIn 0) :
    HasDerivWithinAt (fun t => (partialV (regionExt uIn V0))^[j] f (t, 0))
      ((partialV (regionExt uIn V0))^[j - 1]
        (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) f)) (u, 0))
      (Ico uIn 0) u := by
  let Q : B0.Hyp51.Rectangle :=
    ⟨Ico uIn 0, Icc 0 V0, ordConnected_Ico, ordConnected_Icc,
      ⟨uIn, ⟨le_rfl, huIn⟩, uIn / 2, by constructor <;> linarith, by linarith⟩,
      ⟨0, ⟨le_rfl, hV0.le⟩, V0, ⟨hV0.le, le_rfl⟩, hV0.ne⟩⟩
  have hQ : Q.domain = regionExt uIn V0 := by
    ext p
    simp only [Q, B0.Hyp51.Rectangle.domain, mem_prod, mem_Ico, mem_Icc,
      regionExt, mem_ofPred_eq]
    tauto
  have hfQ : ContDiffOn ℝ (k + 1 : ℕ) f Q.domain := hQ ▸ hf
  have hUVQ : ContDiffOn ℝ k
      (partialU Q.domain (partialV Q.domain f)) Q.domain := hQ ▸ hUV
  have hh := B0.Hyp51.mixed_exists Q hk hfQ hUVQ (fun _ _ => rfl)
    (j - 1) (by omega) (u, 0) (by rw [hQ]; exact ⟨hu.1, hu.2, le_rfl, hV0.le⟩)
  simpa only [B0.Hyp51.v, hQ, show j - 1 + 1 = j by omega] using hh

end CriticalCollapse.CovRootA
