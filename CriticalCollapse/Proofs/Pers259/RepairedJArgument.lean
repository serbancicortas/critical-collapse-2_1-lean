module

public import CriticalCollapse.Proofs.Pers259.JClosed
public import CriticalCollapse.Proofs.Pers259.RepairedJOpen
public import CriticalCollapse.Proofs.Pers259.JNonempty

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-argument: with
PERS-L's uniform bound on J as its sole predecessor input, J equals the full open interval
and retains that same bound. Nonemptiness, monotonicity, closedness and openness are proved
from the source development and datum. -/
theorem gtCtPersL_jArgument_of_uniformBound {Λ R a α K M C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) (hC : 0 ≤ C)
    (hbound : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) :
    {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} = Ioo 0 a ∧
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C := by
  let J : Set ℝ := {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤}
  have hmono := gtCtPersL_truncatedTopTwo_mono (α := α) hdev hfill
  obtain ⟨s,hs,hsmall⟩ := gtCtPersL_jNonempty_qualitative hΛ ha hdev hfill hb hd hNorm hα haR
  have hne : J.Nonempty := ⟨s,hs,hsmall s ⟨hs.1,le_rfl⟩⟩
  have hbdd : BddAbove J := ⟨a,fun τ hτ => hτ.1.2.le⟩
  have hs0 : 0 < sSup J := hs.1.trans_le (le_csSup hbdd ⟨hs,hsmall s ⟨hs.1,le_rfl⟩⟩)
  have hsa : sSup J ≤ a := csSup_le hne (fun _ hτ => hτ.1.2.le)
  have heq : sSup J = a := by
    by_contra h
    have hlt : sSup J < a := lt_of_le_of_ne hsa h
    have hclosed := (gtCtPersL_jClosed_of_uniformBound hdev hfill hα.1 hC hbound).2.2 ⟨hs0,hlt⟩
    obtain ⟨t,ht,hft⟩ := gtCtPersL_jOpen hΛ ha hdev hfill hb hd hNorm hα haR
      (sSup J) ⟨hs0,hlt⟩ hclosed.1
    have htJ : t ∈ J := ⟨⟨hs0.trans ht.1,ht.2⟩,hft⟩
    exact (not_lt_of_ge (le_csSup hbdd htJ)) ht.1
  have hfinite : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ := by
    intro τ hτ
    have hτsup : τ < sSup J := by rw [heq]; exact hτ.2
    obtain ⟨t,ht,hτt⟩ := exists_lt_of_lt_csSup hne hτsup
    exact (hmono hτ ht.1 hτt.le).trans_lt ht.2
  refine ⟨Set.ext (fun τ => ⟨fun h => h.1,fun h => ⟨h,hfinite τ h⟩⟩),?_⟩
  exact fun τ hτ => hbound τ hτ (hfinite τ hτ)

end CriticalCollapse.Pers259.Repaired
