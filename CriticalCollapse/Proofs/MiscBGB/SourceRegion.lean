module

public import CriticalCollapse.Proofs.MiscBGB.ParameterRestriction
public import CriticalCollapse.Section4.RegionII

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Ri211

/-- BG-STRIP source domain adapter (STRIP-UNIQ section 2.3(d)):
the enlarged region lies in the actual union of the two source regions.
This uses their definitions, without assuming a domain-transfer identity. -/
theorem bgStrip_subset_sourceUnion {c Lambda uIn K : ℝ} (hc : 0 < c ^ 2) (hK : 0 < K) :
    regionK (c ^ 2) K uIn ⊆ regionI c Lambda uIn ∪ regionII c Lambda uIn := by
  intro p hp
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
    ring
  have hv0 : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  by_cases h : p.2 ≤ -((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2) * |p.1| ^ (c ^ 2 + 2))
  · apply Or.inl
    rw [Ria279.regionI_eq_regionK hc]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, h⟩
  · apply Or.inr
    exact ⟨hp.1, hp.2.1, by simpa only [hexp] using (le_of_not_ge h), hv0⟩

end CriticalCollapse.MiscBGB
