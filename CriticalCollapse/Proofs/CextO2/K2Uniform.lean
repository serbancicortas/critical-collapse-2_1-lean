module

public import CriticalCollapse.Proofs.CextO2.CentreTrace
public import CriticalCollapse.Proofs.CextO2.InverseJets

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO BdBondi DoubleNull
open scoped ENNReal

/-- A uniform coefficient for the local centre-trace C2 norm,
. The source shorthand C(K) permits dependence on
(K,M,a,alpha,|Lambda|); this explicit choice is independent of alpha,
the development, tau, and the shrinking restart interval. -/
noncomputable def centreTraceConstant (K M a L : ℝ) : ℝ :=
  |M|+|a*K|+K^2/2+K^2/4+|geometryBound K a L| *K^4/4

/-- Graph node GT-CT-PERS-L#K2-uniform:
for every tau in J and every local centre vertex c in [0,tau), the actual
centre-normalized trace has its C2 norm bounded by C(K)(1+T2(tau)).
The coefficient is fixed before all fields, tau and c, so it remains
uniform as the restart distance tau-c tends to zero. -/
theorem gtCtPersL_k2Uniform (K M a L : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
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
  refine ⟨by dsimp [centreTraceConstant]; positivity,?_⟩
  intro Λ R α d D Ω r φ _hΛ _hα0 _hα1 hΛ hdev hd hNorm hfill hb τ hτ hfin c hc0 hcτ
  dsimp only
  let I := Icc c τ
  let Q := centreTriangle c τ
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let J := f '' I
  let C := (topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
    (pullbackRhoT r) (pullbackRhoT φ)).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_toReal hfin.ne]
  have hmodel := gtCtPersL_modelCentreTrace_jets hdev hfill hb hd hNorm hτ hc0 hcτ hC hTop
  have hK1 := ctxPersStep0_one_le_K hdev ha.le hb
  have hK : 0 < K := by linarith
  have hV : 0 ≤ M+a*K := by positivity
  have hsub : Q ⊆ lowerRegion a D := by
    intro p hp
    exact truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 ⟨hc0.trans hp.1,hp.2.1,hp.2.2⟩
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcτ
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  have hDiff : IsIncrDiffeoOn 3 f fi I J := (C3Gauge.loc4Gauge_diffeomorphism hcτ hsQ hcQ).1
  have hg := ctxPersStep0_localGauge_jets hdev hb hcτ hsub
  have hfirst : ∀ x ∈ I, 2/K ≤ derivWithin f I x := fun x hx => (hg.2.2.1 x hx).2.1
  have hsecond : ∀ x ∈ I, |iteratedDerivWithin 2 f I x| ≤ 2*|geometryBound K a (|Λ|)| := by
    intro x hx
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using (hg.2.2.2 x hx).2
  have hreg := (inverseGauge_comp_jets hDiff hK (abs_nonneg _) hV hC hfirst hsecond hmodel.1 hmodel.2).1
  have hn := inverseGauge_comp_c2Norm hDiff hK (abs_nonneg _) hV hC hfirst hsecond hmodel.1 hmodel.2
  rw [hΛ] at hn
  refine ⟨hreg,hn.trans ?_⟩
  let P := |M|+|a*K|+K^2/2+|geometryBound K a L| *K^4/4
  let B := K^2/4
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV' : M+a*K ≤ |M|+|a*K| := add_le_add (le_abs_self _) (le_abs_self _)
  have hlin : M+a*K+K^2/2+C*K^2/4+|geometryBound K a L| *K^4/4 ≤ P+B*C := by
    dsimp [P,B]
    nlinarith
  apply hlin.trans
  change P+B*C ≤ centreTraceConstant K M a L*(1+C)
  have he : centreTraceConstant K M a L = P+B := by dsimp [centreTraceConstant,P,B]; ring
  rw [he]
  nlinarith [mul_nonneg hP hC]

/-- Graph node GT-CT-PERS-L#K2-uniform:
the second source inequality uses the predecessor's uniform C_P2 bound.
The actual local trace bound is independent of the restart vertex c. -/
theorem gtCtPersL_k2Uniform_of_uniformBound
    {K M a L Λ R α C_P2 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hΛ : Λ < 0) (hα0 : 1/2 < α) (hα1 : α < 1)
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
    gaugeC2Norm J ((fun t => φ (t,t)) ∘ fi) ≤ centreTraceConstant K M a L*(1+C_P2) := by
  have hfin := hTop.trans_lt (ENNReal.ofReal_lt_top)
  obtain ⟨hC,hall⟩ := gtCtPersL_k2Uniform K M a L ha hM
  obtain ⟨hreg,hn⟩ := hall Λ R α d D Ω r φ hΛ hα0 hα1 hL hdev hd hNorm hfill hb τ hτ hfin c hc0 hcτ
  refine ⟨hreg,hn.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add le_rfl
  simpa only [ENNReal.toReal_ofReal hCP] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hTop

end CriticalCollapse.CextO2
