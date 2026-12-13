module

public import CriticalCollapse.Proofs.Pers259.RepairedConsequences

@[expose] public section
namespace CriticalCollapse.Cxo269
open Set CentreExt CextO CextO2 BdBondi
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-nonempty, consumed by GT-CT-CEXT-O
: the repaired MAIN-threshold export supplies a
positive finite initial interval. The internal cap `M+1` makes its MAIN
threshold positive even for a zero source norm cap. -/
theorem gtCtPersL_jNonempty_qualitative {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) :
    ∃ s ∈ Ioo 0 a, ∀ τ ∈ Ioc 0 s, truncatedTopTwo α τ Ω r φ < ⊤ := by
  have hM : 0 ≤ M := YClass.yNorm_nonneg.trans hNorm
  have hδ : 0 < Core239.deltaStar Λ α (5/2*(M+1)) :=
    Core239.deltaStar_pos hα (by linarith only [hM])
  have hv : 0 < Rho254.vStar Λ α (M+1) (min R 1) := by
    unfold Rho254.vStar Rho254.v0
    exact lt_min (mul_pos (by norm_num) hδ)
      (mul_pos (by norm_num) (lt_min hdev.1 (by norm_num)))
  let s := min (a/2) (Rho254.vStar Λ α (M+1) (min R 1)/2)
  have hs : 0 < s := lt_min (by linarith only [ha]) (by positivity)
  have hsa : s < a := (min_le_left _ _).trans_lt (by linarith only [ha])
  refine ⟨s,⟨hs,hsa⟩,?_⟩
  intro τ hτ
  exact Pers259.Repaired.gtCtPersL_jNonempty hΛ ha hdev hfill hb hd
    (hNorm.trans (by linarith)) hα haR τ ⟨hτ.1,hτ.2.trans_lt hsa⟩
    (hτ.2.trans (min_le_right _ _))

end CriticalCollapse.Cxo269
