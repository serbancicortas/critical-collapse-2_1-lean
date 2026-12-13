module

public import CriticalCollapse.Proofs.Near256.OneBase
public import CriticalCollapse.Proofs.Near256.OneStep

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 BdBondi ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, level one:
a uniform persistence cap, fixed before Λ, the development and all
truncation times. The actual source base, STRIP, NEAR, GLUE and finite
iteration are all discharged internally. -/
theorem ctxPers_levelOne_uniform (K M a L α : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C_P1 : ℝ, 0 ≤ C_P1 ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      ∀ τ ∈ Ioo 0 a, truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C_P1 := by
  obtain ⟨c,C_T,hc,hCT,hnear⟩ := ctxNear_levelOne K M a L α hK hM ha hα
  let k := kappaWitness K |geometryBound K a L| L
  have hk : 1 ≤ k := le_max_left _ _
  have hd := ctxNear_deltaM1_pos hα hk
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨ε,hε,hεa,hwN,hwB⟩ := ctxPers_one_width hKpos ha hc hd
  obtain ⟨b,hb,hbase⟩ := ctxPers_oneBase K M a L α ε hK hM ha hα hwB
  obtain ⟨A,hA,hstep⟩ := ctxPers_oneStep_of_near K M a L ε α C_T hKpos hM ha hε hεa hα hCT.le (by
    intro Λ R τ d D Ω r φ hΛ hL haR hτ hτa hdev hd hNorm hfill hb
    exact hnear Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb hwN)
  let P := restartBound A A b (Nat.ceil (a/ε))
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hP : 0 ≤ P := restartBound_nonneg hA0 hA0 hb _
  refine ⟨P,hP,?_⟩
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd
  exact ctxPers_levelOne_of_iteration_inputs a α ε A A b hα.1 hα.2 hε hA hA0 hb hdev hfill
    (hbase Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd)
    (fun τ hτ hlarge => hstep Λ R τ d D Ω r φ hΛ hL haR hlarge hτ.2 hdev hd hNorm hfill hbnd)

end CriticalCollapse.Near256
