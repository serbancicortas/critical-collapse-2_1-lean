module

public import CriticalCollapse.Proofs.Cext206.JFar
public import CriticalCollapse.Proofs.CextO3.JOpenGlue

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open: finite
CTX-VC restart triangles suffice for openness. The actual far rectangle
is proved finite from source data, K and the old norm, with no extra
analytic far-piece premise. -/
theorem gtCtPersL_jOpen_of_restart {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hrestart : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ η ε : ℝ, 0 < η ∧ η ≤ τ ∧ 0 < ε ∧ τ+ε < a ∧
        topTwo α (rhoTDomain (centreTriangle (τ-η) (τ+ε)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ := by
  apply gtCtPersL_jOpen_of_piece_inputs hdev hfill hα.1
  intro τ hτ hfin
  obtain ⟨η,ε,hη,hητ,hε,hend,hr⟩ := hrestart τ hτ hfin
  refine ⟨η,ε,ε,hη,hητ,hε,le_rfl,hend,?_,hr⟩
  have he : jOpenFarCap τ η ε ε = jOpenFar τ η ε := by
    rw [jOpenFarCap_eq_rectangle hη.le le_rfl]
    rfl
  rw [he]
  exact jOpenFar_topTwo_finite hdev hfill hb hd hNorm hα hM haR hτ hη hητ hε hend hfin

end CriticalCollapse.Cext206
