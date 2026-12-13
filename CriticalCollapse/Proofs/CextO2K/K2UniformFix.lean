module

public import CriticalCollapse.Proofs.CextO2.K2Uniform

@[expose] public section

namespace CriticalCollapse.CextO2K

open Set CentreExt CextO BdBondi DoubleNull CriticalCollapse.CextO2
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#K2-uniform, binder-audited form:
for every tau in J and every local centre vertex c in [0,tau), the actual
centre-normalized trace has its C2 norm bounded by C(K)(1+T2(tau)). The
nonnegativity of `M` is derived from `hNorm` and is not a hypothesis. -/
theorem gtCtPersL_k2Uniform (K M a L : ℝ) (ha : 0 < a) :
    0 ≤ centreTraceConstant K M a L ∧
    ∀ (Λ R α : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → 1/2 < α → α < 1 → |Λ| = L →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      ∀ τ ∈ Ioo 0 a,
      topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
        (pullbackRhoT r) (pullbackRhoT φ) < ⊤ →
      ∀ c : ℝ, 0 ≤ c → c < τ →
      let Q := centreTriangle c τ
      let f := C3Gauge.loc4GaugeMap Q r c
      let fi := Function.invFunOn f (Icc c τ)
      let J := f '' Icc c τ
      ContDiffOn ℝ 2 ((fun t => φ (t,t)) ∘ fi) J ∧
      gaugeC2Norm J ((fun t => φ (t,t)) ∘ fi) ≤ centreTraceConstant K M a L *
        (1+(topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
          (pullbackRhoT r) (pullbackRhoT φ)).toReal) := by
  have hC : 0 ≤ centreTraceConstant K M a L := by
    dsimp [centreTraceConstant]; positivity
  refine ⟨hC, ?_⟩
  intro Λ R α d D Ω r φ hΛ0 hα0 hα1 hΛ hdev hd hNorm hfill hb τ hτ hfin c hc0 hcτ
  have hM : 0 ≤ M := YClass.yNorm_nonneg.trans hNorm
  exact (CriticalCollapse.CextO2.gtCtPersL_k2Uniform K M a L ha hM).2
    Λ R α d D Ω r φ hΛ0 hα0 hα1 hΛ hdev hd hNorm hfill hb τ hτ hfin c hc0 hcτ

/-- Graph node GT-CT-PERS-L#K2-uniform, binder-audited form:
the second source inequality uses the predecessor's uniform C_P2 bound; the
local trace bound is independent of the restart vertex c. -/
theorem gtCtPersL_k2Uniform_of_uniformBound
    {K M a L Λ R α C_P2 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hΛ : Λ < 0) (hα0 : 1/2 < α) (hα1 : α < 1)
    (hL : |Λ| = L) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hCP : 0 ≤ C_P2) {τ c : ℝ} (hτ : τ ∈ Ioo 0 a) (hc0 : 0 ≤ c) (hcτ : c < τ)
    (hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C_P2) :
    let Q := centreTriangle c τ
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f (Icc c τ)
    let J := f '' Icc c τ
    ContDiffOn ℝ 2 ((fun t => φ (t,t)) ∘ fi) J ∧
    gaugeC2Norm J ((fun t => φ (t,t)) ∘ fi) ≤ centreTraceConstant K M a L*(1+C_P2) :=
  CriticalCollapse.CextO2.gtCtPersL_k2Uniform_of_uniformBound ha
    (YClass.yNorm_nonneg.trans hNorm) hΛ hα0 hα1 hL hdev hd hNorm hfill hb hCP hτ hc0 hcτ hTop

end CriticalCollapse.CextO2K
