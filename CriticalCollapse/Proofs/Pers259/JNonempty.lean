module

public import CriticalCollapse.Proofs.Pers259.InitialCore
public import CriticalCollapse.Proofs.Pers259.InitialIdentification

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 BdBondi DoubleNull CtxGs187 Ctx202 Loc4 ReadyD179 Pers251 ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-nonempty (qualitative
consumer): the actual finite-top₂ set J contains a positive initial interval. CORE's
finite-Z₂ solution is identified in the normalized gauge, and the exactly linear model
initial radius supplies the non-circular third gauge jet via CTX-GC(a).
This helper does not yet identify its endpoint with the source's v_*(M)/2. -/
theorem gtCtPersL_jNonempty_qualitative {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) :
    ∃ s ∈ Ioo 0 a, ∀ τ ∈ Ioc 0 s, truncatedTopTwo α τ Ω r φ < ⊤ := by
  obtain ⟨δ,F,Y,hδ,hY,hdata,hZ⟩ := gtCtPersL_initial_core hΛ hα hdev.1 hd hNorm
  have hK := gtCtPersL_jOpen_K_pos ha hdev hfill hb
  let ℓ := min (a/2) (min 1 (δ/(2*K)))
  have hℓ : 0 < ℓ := lt_min (by positivity) (lt_min (by norm_num) (div_pos hδ (by positivity)))
  have hℓa : ℓ < a := (min_le_left _ _).trans_lt (by linarith only [ha])
  have hℓ1 : ℓ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hℓδ : ℓ ≤ δ/(2*K) := (min_le_right _ _).trans (min_le_right _ _)
  have hℓR : ℓ ≤ 2*R := hℓa.le.trans haR
  have hsub : centreTriangle 0 ℓ ⊆ lowerRegion a D := truncatedTriangle_subset_lowerRegion hdev hfill hℓa
  have hsub' : centreTriangle 0 (0+ℓ) ⊆ lowerRegion a D := by simpa only [zero_add] using hsub
  have hwidth : cnConeLength r 0 ℓ ≤ δ :=
    (gtCtPersL_jOpen_cnConeLength_bounds hdev hb hℓ hsub').2.trans
      (by simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2*K)).mp hℓδ)
  have hz := gtCtPersL_initial_zTwoCn_of_core hΛ hdev hℓ hℓR hsub hY hdata hZ hwidth
  have hm : holderSemi1 (α-1/2) (Icc 0 (0+ℓ))
      (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc 0 (0+ℓ))) < ⊤ := by
    simp only [zero_add]
    rw [(ctxStrip_coneRadiusEdge hdev le_rfl hℓ hℓR (α-1/2)).2.2]
    exact ENNReal.zero_lt_top
  have hg := gtCtPersL_jOpen_gauge_third_holder_of_modelCone hΛ ha.le hK hα hdev hb hℓ hℓ1 hsub' hz hm
  have ht := gtCtPersL_jOpen_modelTopTwo_of_cnFinite hα hdev hℓ hsub' hg hz
  have ht' : truncatedTopTwo α ℓ Ω r φ < ⊤ := by simpa only [zero_add,truncatedTopTwo] using ht
  refine ⟨ℓ,⟨hℓ,hℓa⟩,?_⟩
  intro τ hτ
  exact (gtCtPersL_truncatedTopTwo_mono hdev hfill ⟨hτ.1,hτ.2.trans_lt hℓa⟩
    ⟨hℓ,hℓa⟩ hτ.2).trans_lt ht'

end CriticalCollapse.Pers259
