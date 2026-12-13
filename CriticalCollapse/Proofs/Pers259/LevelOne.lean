module

public import CriticalCollapse.Proofs.Near256.OneUniform

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 CextO3 BdBondi DoubleNull
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, level one: the
source one-step coefficients and fixed-number-of-restarts bound hold uniformly on every truncation.
All constants precede the solution. The base, far/near estimates, level-one finiteness and discrete induction are discharged. -/
theorem gtCtPersL_levelOne (K M a L α : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ ε C_S C_T : ℝ, 0 < ε ∧ 3*ε ≤ a ∧ 0 ≤ C_S ∧ 0 ≤ C_T ∧
      let A₁ := 6*(C_S+C_T*(1+C_S))
      let A₂ := 6*(1+C_S+C_T*(1+C_S))
      let B := A₁*(1+M)
      let b := C_T*(1+M)
      1 ≤ A₂ ∧
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
        YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
        (∀ τ ∈ Ioo 0 a, τ ≤ 3*ε →
          truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal b) ∧
        (∀ τ ∈ Ioo 0 a, 3*ε < τ →
          truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal B+
            ENNReal.ofReal A₂*truncatedTopOne α (τ-ε) Ω r φ) ∧
        (∀ τ ∈ Ioo 0 a,
          truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal
            (A₂^(Nat.ceil (a/ε))*b+B*∑ j ∈ Finset.range (Nat.ceil (a/ε)), A₂^j)) := by
  obtain ⟨c,T,hc,hT,hnear⟩ := Near256.ctxNear_levelOne K M a L α hK hM ha hα
  let k := CtxSmall3.kappaWitness K |geometryBound K a L| L
  have hk : 1 ≤ k := le_max_left _ _
  have hd := Near256.ctxNear_deltaM1_pos hα hk
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨ε,hε,hεa,hwN,hwB⟩ := Near256.ctxPers_one_width hKpos ha hc hd
  obtain ⟨b₀,hb₀,hbase⟩ := Near256.ctxPers_oneBase K M a L α ε hK hM ha hα hwB
  obtain ⟨A,hA,hstep⟩ := Near256.ctxPers_oneStep_of_near K M a L ε α T hKpos hM ha hε hεa hα hT.le (by
    intro Λ R τ d D Ω r φ hΛ hL haR hτ hτa hdev hd hNorm hfill hb
    exact hnear Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb hwN)
  let B := A
  obtain ⟨S,_,hS,_,_⟩ := CtxStrip190.ctxStrip K M a L ε α hKpos ha hε hεa hα.1 hα.2
  have hS0 : 0 ≤ S := hS.le
  let C_S := max S (max A B)
  let C_T := max 1 (max T b₀)
  have hCS : 0 ≤ C_S := hS0.trans (le_max_left _ _)
  have hCT : 0 ≤ C_T := zero_le_one.trans (le_max_left _ _)
  have hCSA : A ≤ C_S := (le_max_left _ _).trans (le_max_right _ _)
  have hCSB : B ≤ C_S := (le_max_right _ _).trans (le_max_right _ _)
  have hCTb : b₀ ≤ C_T := (le_max_right _ _).trans (le_max_right _ _)
  let A₁ := 6*(C_S+C_T*(1+C_S))
  let A₂ := 6*(1+C_S+C_T*(1+C_S))
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 1 ≤ A₂ := by dsimp [A₂]; nlinarith [mul_nonneg hCT (by linarith : 0 ≤ 1+C_S)]
  have hAA : A ≤ A₂ := by
    have hh : 0 ≤ C_T*(1+C_S) := mul_nonneg hCT (by linarith only [hCS])
    dsimp [A₂]
    linarith only [hCSA,hCS,hh]
  have hBB : B ≤ A₁*(1+M) := by
    have hh : 0 ≤ C_T*(1+C_S) := mul_nonneg hCT (by linarith only [hCS])
    have hBA : B ≤ A₁ := by dsimp [A₁]; linarith only [hCSB,hCS,hh]
    exact hBA.trans (by nlinarith only [mul_nonneg hA₁ hM])
  have hbb : b₀ ≤ C_T*(1+M) := hCTb.trans (by nlinarith only [mul_nonneg hCT hM])
  refine ⟨ε,C_S,C_T,hε,(by linarith only [hεa]),hCS,hCT,hA₂,?_⟩
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
  have hbase' : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε →
      truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal (C_T*(1+M)) := by
    intro τ hτ hτ3
    exact (hbase Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb τ hτ hτ3).trans
      (ENNReal.ofReal_le_ofReal hbb)
  have hstep' : ∀ τ ∈ Ioo 0 a, 3*ε < τ →
      truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal (A₁*(1+M))+
        ENNReal.ofReal A₂*truncatedTopOne α (τ-ε) Ω r φ := by
    intro τ hτ hτ3
    exact (hstep Λ R τ d D Ω r φ hΛ hL haR hτ3 hτ.2 hdev hd hNorm hfill hb).trans
      (add_le_add (ENNReal.ofReal_le_ofReal hBB)
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hAA) (by positivity)))
  refine ⟨hbase',hstep',?_⟩
  have hbound := ctxPers_levelOne_of_iteration_inputs a α ε A₂ (A₁*(1+M)) (C_T*(1+M))
    hα.1 hα.2 hε hA₂ (mul_nonneg hA₁ (by linarith only [hM]))
    (mul_nonneg hCT (by linarith only [hM])) hdev hfill hbase' hstep'
  intro τ hτ
  simpa only [restartBound_eq] using hbound τ hτ

end CriticalCollapse.Pers259
