module

public import CriticalCollapse.Proofs.Pers259.InitialTwoCap
public import CriticalCollapse.Proofs.Near256.OneUniform
public import CriticalCollapse.Proofs.Near256.Conversion
public import CriticalCollapse.Proofs.Near256.ConeHolder
public import CriticalCollapse.Proofs.Near256.AbsorptionWidth
public import CriticalCollapse.Proofs.Cext206.UniformTwo
public import CriticalCollapse.Proofs.Cext206.ConeTwo
public import CriticalCollapse.Proofs.Pers251.ZTwoTransfer

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 BdBondi DoubleNull ZClass CtxGs187 Ctx202 CtxSmall3
open Flat Loc4 Loc4b ReadyD179 Znorm186 GtCt14 Loc4Tame157 Cext206 Near256 Pers251
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, level-two base: on J,
small initial triangles have a uniform top₂ bound. Width and bound are fixed before the
development and fields. Initial model radius jets vanish, the cone Y norm comes from the
data, and the GC(c) top-order term is absorbed using MT2(a,b). -/
theorem gtCtPersL_baseTwo_on_J (K M a L α : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ w b : ℝ, 0 < w ∧ 0 ≤ b ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      τ ∈ Ioo 0 a → τ ≤ w → truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal b := by
  obtain ⟨P,hP,hcap⟩ := ctxPers_levelOne_uniform K M a L α hK hM ha hα
  obtain ⟨w₀,z₁,hw₀,hw₀1,_,hTwo⟩ :=
    ctxNear_uniform_normalized_levelTwo K M a α L P hK hM ha.le hP hα
  obtain ⟨c,C,_,hC,hGC⟩ := Gc229.ctxGc_gaugeConversion K a L α (by linarith only [hK]) ha.le hα.1 hα.2
  obtain ⟨hCa,hCM⟩ := Mt2Fix201.ab2_constants_nonneg hα.1
  have hCA : 0 < cA α := by
    have hp : 0 < 1-α := by linarith only [hα.2]
    unfold cA
    positivity
  let A := 2*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)
  have hA : 0 < A := by dsimp [A]; positivity
  let k := kappaWitness K |geometryBound K a L| L
  have hk : 0 ≤ k := zero_le_one.trans (le_max_left _ _)
  let C₀ := 128*M+1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨wabs,hwabs,habs⟩ := ctxNear_absorption_width hC (show 0 < 2*A by positivity)
    (show 0 < 1-(α-1/2) by linarith only [hα.2])
  let B₁ := 2*A*C+15*k^5+2
  let B₂ := 2*B₁+30*k^5
  let b := C*(1+B₂+B₁+2*C*(3+B₂+1*(1+B₂+B₁)))*(1+C₀)
  have hb0 : 0 ≤ b := by dsimp [b,B₂,B₁]; positivity
  refine ⟨min w₀ wabs,b,lt_min hw₀ hwabs,hb0,?_⟩
  intro Λ R τ d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb hτ hτw hfin
  have hτw₀ := hτw.trans (min_le_left _ _)
  have hτabs := hτw.trans (min_le_right _ _)
  have hτ1 : τ ≤ 1 := hτw₀.trans hw₀1
  have hsub : centreTriangle 0 (0+τ) ⊆ lowerRegion a D := by
    simpa only [zero_add] using truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hQD : centreTriangle 0 (0+τ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hTop := hcap Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb τ hτ
  have hTop' : modelTopOne α (centreTriangle 0 (0+τ)) Ω r φ ≤ ENNReal.ofReal P := by
    simpa only [zero_add,modelTopOne,truncatedTopOne] using hTop
  have hfin' : modelTopTwo α (centreTriangle 0 (0+τ)) Ω r φ < ⊤ := by
    simpa only [zero_add,modelTopTwo,truncatedTopTwo] using hfin
  obtain ⟨hMa,hMb,_⟩ := hTwo Λ R d D Ω r φ 0 τ hΛ hL hdev hb hd hNorm hτ.1 hτw₀ hsub hTop' hfin'
  obtain ⟨_,htri,_,_⟩ := ctxGc_normalizedClass hΛ hdev hτ.1 hsub
  have hE : rhoTDomain (cnNullDomain r 0 τ) = deltaJ 0 (cnConeLength r 0 τ) := by
    rw [htri]; exact C3Gauge.loc4Gauge_deltaJ _ _
  have hZe := gtCtPersL_jOpen_zTwoCn_eq α Ω r φ 0 τ
  rw [hE] at hZe
  have hTe : topCn Ω r φ 0 τ = topTripleNorm 2 (deltaJ 0 (cnConeLength r 0 τ)) (cnTriple Ω r φ 0 τ) :=
    congrArg (fun S => topTripleNorm 2 S (cnTriple Ω r φ 0 τ)) hE
  rw [← hZe,ctxNear_coneTrace_eq hdev hτ.1 hQD] at hMa
  rw [← hZe,← hTe,hL] at hMb
  have hz := (Gc229.ctxGc_d_levelTwo_forward hΛ hα hdev hτ.1 hsub hfin').1
  have hmem := (ctxGc_normalizedCone_memY_of_topTwo hΛ hα hdev hτ.1 hsub hfin').1
  let Scn := (fC2Norm 0 (cnConeLength r 0 τ) (fun t => cnField r 0 τ φ (t,t))+
    etaJ 0 (cnConeLength r 0 τ) α 2 (fun t => cnField r 0 τ φ (t,t)))+(zTwoCn α Ω r φ 0 τ).toReal
  have hF0 := fC2Norm_nonneg 0 (cnConeLength r 0 τ) (fun t => cnField r 0 τ φ (t,t))
  have hη0 : 0 ≤ etaJ 0 (cnConeLength r 0 τ) α 2 (fun t => cnField r 0 τ φ (t,t)) := ENNReal.toReal_nonneg
  have hScn : 0 ≤ Scn := add_nonneg (add_nonneg hF0 hη0) ENNReal.toReal_nonneg
  have hzScn : (zTwoCn α Ω r φ 0 τ).toReal ≤ Scn := le_add_of_nonneg_left (add_nonneg hF0 hη0)
  obtain ⟨⟨_,_,_,hΨ⟩,⟨_,hB⟩,⟨_,hcY⟩,_⟩ := hGC Λ R d D Ω r φ 0 τ hΛ hL hdev hb hτ.1 hτ1 hsub
  have hSup := fun v hv => Gc226.coneBar_third_le_topCn hΛ hdev hτ.1 hsub v hv
  have hU := Gc217.supNorm1_le_of_bound hSup
  have hV := (ctxNear_coneBar_third_holder hα.1.le hΛ hdev hτ.1 hsub).trans
    (le_add_self : zTwoCn α Ω r φ 0 τ ≤ 1+ENNReal.ofReal (topCn Ω r φ 0 τ)+zTwoCn α Ω r φ 0 τ)
  have hrad := ctxStrip_coneRadiusEdge hdev le_rfl hτ.1 (hτ.2.le.trans haR) (α-1/2)
  have hseg : coneYSize α τ (modelConeData φ 0)+
      supNorm1 (Icc 0 τ) (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc 0 τ))+
      holderSemi1 (α-1/2) (Icc 0 τ) (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc 0 τ)) ≤
      ENNReal.ofReal C₀ * 1 := by
    rw [hrad.2.1,hrad.2.2,add_zero,add_zero,mul_one]
    exact (gtCtPersL_initial_two_cap hdev hα hd hNorm hτ.1 hτ1 (hτ.2.le.trans haR)).trans
      (ENNReal.ofReal_le_ofReal (by dsimp [C₀]; linarith))
  have hc' : ENNReal.ofReal (YClass.yNorm α (cnConeLength r 0 τ) (cnConeData r φ 0 τ)) ≤
      ENNReal.ofReal C*(1+coneYSize α τ (modelConeData φ 0)+
        supNorm1 (Icc 0 (0+τ)) (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc 0 (0+τ))))+
      ENNReal.ofReal C*ENNReal.ofReal (τ^(1-(α-1/2))*topCn Ω r φ 0 τ) := by
    rw [← coneYSize_eq hmem]
    exact hcY
  have hθ : A*C*τ^(1-(α-1/2))*2 ≤ 1/2 := by
    have hh := habs τ hτ.1.le hτabs
    nlinarith only [hh]
  simp only [zero_add] at hΨ hB hc' hU hV
  have hconv := ctxNear_levelTwo_conversion (tc := topCn Ω r φ 0 τ) hC hC₀ (by norm_num : (0:ℝ) < 1) hA hk
    (Real.rpow_nonneg hτ.1.le _) (topTripleNorm_nonneg _ _ _) hScn
    hz.ne hzScn (le_rfl : (1:ℝ≥0∞) ≤ 1) hseg hc' hMa hMb hθ hU (by simpa only [ENNReal.ofReal_one,one_mul] using hV) hΨ hB
  simpa only [zero_add,modelTopTwo,truncatedTopTwo,b,B₂,B₁,mul_one] using hconv

end CriticalCollapse.Pers259
