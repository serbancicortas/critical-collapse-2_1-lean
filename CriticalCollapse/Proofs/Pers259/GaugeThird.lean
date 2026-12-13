module

public import CriticalCollapse.Proofs.Pers259.BarredCone
public import CriticalCollapse.Proofs.Pers259.ModelCone
public import CriticalCollapse.Proofs.Gc229.Root

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 BdBondi DoubleNull ZClass CtxGs187 Ctx202
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O3: classical
C³ regularity on a compact cone interval gives finite supremum of the third within derivative. -/
theorem third_supNorm1_finite {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    supNorm1 (Icc a b) (iteratedDerivWithin 3 f (Icc a b)) < ⊤ := by
  have hc := hf.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) (uniqueDiffOn_Icc hab)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply (Gc217.supNorm1_le_of_bound (B := B) ?_).trans_lt ENNReal.ofReal_lt_top
  intro x hx
  simpa only [Real.norm_eq_abs] using hB x hx

/-- Graph node GT-CT-PERS-L#J-open, O3:
CTX-GC(a) gives the gauge third Hölder jet from the known model cone jet and finite barred Z₂.
Neither model top₂ on the restart triangle nor a prior third gauge bound is assumed. -/
theorem gtCtPersL_jOpen_gauge_third_holder_of_modelCone {Λ R a α K u ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hK : 0 < K) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u (u+ℓ) ⊆ lowerRegion a D)
    (hz : zTwoCn α Ω r φ u ℓ < ⊤)
    (hm : holderSemi1 (α-1/2) (Icc u (u+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u (u+ℓ))) < ⊤) :
    holderSemi1 (α-1/2) (Icc u (u+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u ℓ) (Icc u (u+ℓ))) < ⊤ := by
  have hmc : ContDiffOn ℝ 3 (fun v => r (u,v)) (Icc u (u+ℓ)) :=
    hdev.2.2.2.2.2.1.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv => (hsub ⟨le_rfl,hv.1,hv.2⟩).2.2.2)
  have hms := third_supNorm1_finite (by linarith : u < u+ℓ) hmc
  have hbc := (Gc217.coneGauge_first_identity hΛ hdev hℓ hsub).2.2.1
  have hδ := (ctxGc_normalizedClass hΛ hdev hℓ hsub).1
  have hbs := third_supNorm1_finite (by linarith : u < u+cnConeLength r u ℓ) hbc
  have hbh := gtCtPersL_jOpen_barred_cone_third_holder hΛ hα hdev hℓ hsub hz
  obtain ⟨c,C,_,_,hGC⟩ := Gc229.ctxGc_gaugeConversion K a |Λ| α hK ha hα.1 hα.2
  have hA := (hGC Λ R d D Ω r φ u ℓ hΛ rfl hdev hb hℓ hℓ1 hsub).1.2.2.2
  have hsum1 := ENNReal.add_lt_top.mpr ⟨(show (1:ℝ≥0∞) < ⊤ by norm_num),hms⟩
  have hsum2 := ENNReal.add_lt_top.mpr ⟨hsum1,hm⟩
  have hsum3 := ENNReal.add_lt_top.mpr ⟨hsum2,hbs⟩
  have hsum4 := ENNReal.add_lt_top.mpr ⟨hsum3,hbh⟩
  have hRhs := ENNReal.mul_lt_top (a := ENNReal.ofReal C) ENNReal.ofReal_lt_top hsum4
  exact (le_add_self.trans hA).trans_lt hRhs

/-- Graph node GT-CT-PERS-L#J-open, O3: the actual
restart gauge has a finite third Hölder jet, from old/far model cone control and finite Z₂
of the CTX-VC competitor after uniqueness. -/
theorem gtCtPersL_jOpen_gauge_third_holder {Λ R a α K M τ u b ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hu : 0 ≤ u) (huτ : u < τ) (hτb : τ < b) (hba : b < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓb : u+ℓ ≤ b)
    (hz : zTwoCn α Ω r φ u ℓ < ⊤) :
    holderSemi1 (α-1/2) (Icc u (u+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u ℓ) (Icc u (u+ℓ))) < ⊤ := by
  have ha : 0 < a := hτ.1.trans hτ.2
  have hK := Pers251.gtCtPersL_jOpen_K_pos ha hdev hfill hb
  have hsub : centreTriangle u (u+ℓ) ⊆ lowerRegion a D := fun p hp =>
    truncatedTriangle_subset_lowerRegion hdev hfill hba ⟨hu.trans hp.1,hp.2.1,hp.2.2.trans hℓb⟩
  apply gtCtPersL_jOpen_gauge_third_holder_of_modelCone hΛ ha.le hK hα hdev hb hℓ hℓ1 hsub hz
  have hm := gtCtPersL_jOpen_model_cone_third_holder hdev hfill hb hd hNorm hα haR
    hτ hu huτ hτb hba hfin
  have hfull : ContDiffOn ℝ 3 (fun v => r (u,v)) (Icc u b) :=
    hdev.2.2.2.2.2.1.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv => (truncatedTriangle_subset_lowerRegion hdev hfill hba ⟨hu,hv.1,hv.2⟩).2.2.2)
  exact (holderSemi1_mono_congr (Icc_subset_Icc le_rfl hℓb)
    (fun v hv => iteratedWithin_subset (Icc_subset_Icc le_rfl hℓb)
      (uniqueDiffOn_Icc (by linarith : u < u+ℓ)) (uniqueDiffOn_Icc (by linarith : u < b)) 3 hfull hv)
    (α-1/2)).trans_lt hm

end CriticalCollapse.Pers259
