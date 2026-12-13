module

public import CriticalCollapse.Proofs.RrChainE.SourceRayGeometry
public import CriticalCollapse.Proofs.CovRootA.JetRestriction
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.B0ChainA.CurveSolution

@[expose] public section
namespace CriticalCollapse.Remainder
open Set B0 Elem

/-- EXTE-CLOSE §6.1 and arXiv v1 L.1749. The incoming scalar row of the
physical B0 table extends to the zero edge on the original physical
domain. A second restriction to the incoming strip preserves the row and
the original coefficient, including at the two ends of the seam. -/
theorem exterior_boot_background_incoming_scalar
    (n : ℕ) (hn : 4 ≤ n) {Λ a₀ a b V₀ lo A : ℝ}
    (hΛ : Λ < 0) (hV₀ : 0 < V₀) (ha : a₀ ≤ a) (hab : a < b)
    (hb : b < 0) (hlo : lo < 0)
    (hCone : b0K n Λ*|a₀|^(b0c n^2+1) < 1) {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a₀ V₀) Ω r φ)
    (hStrip : Icc a b ×ˢ Icc lo 0 ⊆ b0P n a₀ V₀)
    (hRegionII : ∀ p ∈ toUV n '' B0.regionII n Λ a₀,
      abs (partialU (toUV n '' B0.regionII n Λ a₀) φ p-b0c n/|p.1|) ≤
        A*|p.1|^(1-b0alpha n)) :
    ∀ u ∈ Icc a b,
      abs (partialU (Icc a b ×ˢ Icc lo 0) φ (u,0)-b0c n/|u|) ≤
        A*|u|^(1-b0alpha n) := by
  let R := toUV n '' B0.regionII n Λ a₀
  let P := b0P n a₀ V₀
  have ha₀ : a₀ < 0 := ha.trans_lt (hab.trans hb)
  have hInside : B0.regionII n Λ a₀ ⊆ b0D a₀ := by
    rw [← regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ ha₀ hCone)]
    exact subset_union_right
  have hRP : R ⊆ P := by
    rintro p ⟨x,hx,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := hInside hx
    exact ⟨h₁,h₂.trans_lt h₃,(b0Vchart_le_iff (by omega : 1 ≤ n)
      (h₂.trans_lt h₃) h₃).mpr h₂,(b0Vchart_neg (n := n) h₃).le.trans hV₀.le⟩
  have hCP : coneC0minus a₀ ⊆ P := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans_eq hp.2.2.symm,
      hp.2.2.trans_le hV₀.le⟩
  have hC : ContinuousOn (partialU P φ) P :=
    (DoubleNull.contDiffOn_partialU (n := 2)
      (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hRdiff : UniqueDiffOn ℝ R := (B0x287.s1Region_domain hn hΛ).unique
  have hLead : ∀ p ∈ R, abs (partialU P φ p-b0c n/|p.1|) ≤ A*|p.1|^(1-b0alpha n) := by
    intro p hp
    rw [← Model2.partialU_subset hRP hRdiff hp
      (hSol.2.2.2.2.1.differentiableOn (by norm_num) p (hRP hp))]
    exact hRegionII p hp
  intro u hu
  have hPoint : (u,0) ∈ Icc a b ×ˢ Icc lo 0 := ⟨hu,hlo.le,le_rfl⟩
  rw [Model2.partialU_subset hStrip
    ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hlo)) hPoint
    (hSol.2.2.2.2.1.differentiableOn (by norm_num) _ (hStrip hPoint))]
  exact RrChainE.rm61omega_asymptoticAtEdge (by omega : 1 ≤ n) hΛ
    ⟨ha.trans hu.1,hu.2.trans_lt hb⟩ ⟨hC.mono (union_subset hRP hCP), hLead⟩

end CriticalCollapse.Remainder
