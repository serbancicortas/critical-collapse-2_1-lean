module

public import CriticalCollapse.Proofs.Cxt273.ConeLapseHolder
public import CriticalCollapse.Proofs.CextO2.ConeHolder
public import CriticalCollapse.Proofs.Cext206.HolderOne

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass ZClass CextO2 Cext206 BdBondi
open scoped ENNReal

/-- Graph node GT-CT-CEXT#stage2, initial constraint calculus
: the second log-lapse jet is Holder
whenever the second scalar jet is, using only within-edge C2 calculus. -/
theorem second_lapse_holder {a b β : ℝ} {f w : ℝ → ℝ}
    (hab : a < b) (hβ : β ≤ 1) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hF : holderSemi1 β (Icc a b) (iteratedDerivWithin 2 f (Icc a b)) < ⊤)
    (hfirst : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = x*(derivWithin f (Icc a b) x)^2) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin 2 w (Icc a b)) < ⊤ := by
  let I := Icc a b
  let p := derivWithin f I
  let q := iteratedDerivWithin 2 f I
  have hp : ContDiffOn ℝ 1 p I := hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hq : ContinuousOn q I := hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
  have hA : ContDiffOn ℝ 1 (fun x => (p x)^2) I := hp.pow 2
  have hB : ContDiffOn ℝ 1 (fun x => 2*x*p x) I := (contDiffOn_const.mul contDiffOn_id).mul hp
  have hprod := ctxGc_holder_mul_finite isCompact_Icc hB.continuousOn hq
    (ctxGc_c1_holder_finite hab hβ hB) hF
  have hsum := ctxGc_holder_add_finite (ctxGc_c1_holder_finite hab hβ hA) hprod
  have he : holderSemi1 β I (iteratedDerivWithin 2 w I) =
      holderSemi1 β I (fun x => (p x)^2+(2*x*p x)*q x) := by
    unfold holderSemi1
    refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
    rw [coneConstraint_second hab hf hfirst hx,coneConstraint_second hab hf hfirst hy]
  rw [he]
  exact hsum

/-- Graph node GT-CT-CEXT#stage2, all initial-cone HOL inputs
: Y data give finite scalar second and radius third
Holder jets on every away cone edge; the lapse input follows from the
constraint. No lower-region bound beyond v=a is needed. -/
theorem gtCtCext_stage2_cone {Λ R α v0 v1 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY α R d)
    (hα : 1/2 < α ∧ α < 1) (hv0 : 0 < v0) (hv : v0 < v1) (hvR : v1 ≤ 2*R) :
    holderSemi1 α (Icc v0 v1) (iteratedDerivWithin 2 (fun v => φ (0,v)) (Icc v0 v1)) < ⊤ ∧
    holderSemi1 (α-1/2) (Icc v0 v1) (iteratedDerivWithin 2 (fun v => Real.log (Ω (0,v))) (Icc v0 v1)) < ⊤ ∧
    holderSemi1 (α-1/2) (Icc v0 v1) (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc v0 v1)) < ⊤ := by
  let I := Icc v0 v1
  let f := fun v => φ (0,v)
  let w := fun v => Real.log (Ω (0,v))
  have hI := uniqueDiffOn_Icc hv
  have hcone : ∀ v ∈ I, (0,v) ∈ D := fun v hv' => hdev.2.2.2.2.1
    ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩
  have hf : ContDiffOn ℝ 2 f I := hdev.2.2.2.2.2.1.2.2.2.2.1.comp
    (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hF := ((ctxStrip_coneScalarEdge hdev hd (le_refl (yNorm α R d))
    (by linarith [hα.1]) hα.2.le yNorm_nonneg hv0 le_rfl hv hvR).2).trans_lt ENNReal.ofReal_lt_top
  have hFβ := Cxt273.holder1_lower_finite (by linarith [hα.1] : 0 ≤ α-1/2)
    (by linarith : α-1/2 ≤ α) hα.2.le hF
  have hω := hdev.2.2.2.2.2.1.2.2.1.log
    (fun p hp => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hp).ne')
  have hfirst : ∀ t ∈ I, derivWithin w I t = t*(derivWithin f I t)^2 := by
    intro t ht
    have hwv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht) (hω.of_le (by norm_num)) ht hcone
    have hpv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht)
      (hdev.2.2.2.2.2.1.2.2.2.2.1.of_le (by norm_num)) ht hcone
    rw [← hwv,ctxPersP1_coneLogLapse hdev ⟨hv0.le.trans ht.1,ht.2.trans hvR⟩,hpv]
  have hW := second_lapse_holder hv (by linarith [hα.2] : α-1/2 ≤ 1) hf hFβ hfirst
  have hR := (ctxStrip_coneRadiusEdge hdev hv0.le hv hvR (α-1/2)).2.2
  exact ⟨hF,hW,by rw [hR]; exact ENNReal.zero_lt_top⟩

end CriticalCollapse.Upg277
