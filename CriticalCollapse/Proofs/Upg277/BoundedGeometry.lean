module

public import CriticalCollapse.Proofs.Upg277.LowGeometryEnvelope
public import CriticalCollapse.Proofs.CextO2.BaseBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt BdBondi CextO2 CtxHol

/-- Graph node C3-UPG(iv), low numerical envelope:
the HOL base cap increases with its numerical scale, on the actual domain. -/
theorem c3Upg_holBaseSize_mono {K L a s : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 ≤ a) (has : a ≤ s) :
    holBaseSize K a L ≤ holBaseSize K s L := by
  have hs := ha.trans has
  have hwa : 0 ≤ lapseBound K a L := by unfold lapseBound; positivity
  have hws : 0 ≤ lapseBound K s L := by unfold lapseBound; positivity
  have hga : 0 ≤ geometryBound K a L := by unfold geometryBound lapseBound; positivity
  have hgs : 0 ≤ geometryBound K s L := by unfold geometryBound lapseBound; positivity
  unfold holBaseSize
  rw [abs_of_nonneg hwa,abs_of_nonneg hws,abs_of_nonneg hga,abs_of_nonneg hgs,
    abs_of_nonneg (mul_nonneg ha hK),abs_of_nonneg (mul_nonneg hs hK)]
  have hw : lapseBound K a L ≤ lapseBound K s L := by unfold lapseBound; gcongr
  have hg := c3Upg_geometryBound_mono hK hL has
  gcongr

/-- Graph node C3-UPG(iv), numerical cap enlargement (619–622):
a larger low cap preserves every HOL base bound on the same rectangle. -/
theorem c3Upg_baseBounds_mono {Λ r0 k k' : ℝ} {Q : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hb : BaseBounds Λ r0 k Q Ω r φ) (hk : k ≤ k') :
    BaseBounds Λ r0 k' Q Ω r φ := by
  obtain ⟨h1,hL,hr,hp,hw,hr1,hr2,hr0,he⟩ := hb
  have hm := ENNReal.ofReal_le_ofReal hk
  exact ⟨h1.trans hk,hL.trans hk,hr,hp.trans hm,hw.trans hm,
    hr1.trans hm,hr2.trans hm,hr0.trans hm,he.trans hm⟩

end CriticalCollapse.Upg277
