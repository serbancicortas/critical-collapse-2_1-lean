module

public import CriticalCollapse.Proofs.Cext280.Extension
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.Cext280
open Set CentreExt BdBondi

/-- Graph node GT-CT-CEXT: the PERS hypotheses at a missing centre point
0<a<2R yield a strict classical C2 development extension containing
that point and agreeing with D, and consequently D is not maximal.
The conclusion is stated directly in the node's clause order. -/
theorem gtCtCext {Λ R α a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a < 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : YClass.MemY α R d)
    (ho : (a,a) ∉ D) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ) :
    (∃ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ R d D' Ω' r' φ' ∧ D ⊂ D' ∧ (a,a) ∈ D' ∧
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D) ∧
    ¬IsMaximalDevelopment 2 Λ R d D Ω r φ := by
  obtain ⟨D',Ω',r',φ',hdev',hproper,hp,eΩ,er,eφ⟩ :=
    gtCtCext_extension hΛ hα ha haR hdev hd ho hfill hb
  refine ⟨⟨D',Ω',r',φ',hdev',hproper,hp,eΩ,er,eφ⟩,?_⟩
  intro hmax
  have hEq := hmax.2 D' Ω' r' φ' hdev' hproper.le eΩ.symm er.symm eφ.symm
  exact ho (hEq ▸ hp)

end CriticalCollapse.Cext280
