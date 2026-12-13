module

public import CriticalCollapse.Proofs.Cext206.GaugeScalar
public import CriticalCollapse.Proofs.Cext206.GaugeLog

@[expose] public section
namespace CriticalCollapse.Cext206.Gauge3
open Set DoubleNull Loc4b GC3
open scoped ENNReal

variable {G Gi : ℝ → ℝ} {u₁ ℓ c : ℝ} {I' : Set ℝ} {Db D : Set (ℝ × ℝ)}

/-- Graph node CTX-GC(b,d): finite third
radius and second log-lapse β seminorms transfer through the source C³
gauge when its third derivative is β-Hölder. The exact logarithmic
gauge terms and every within-domain derivative are included. -/
theorem ctxGc_geometryTwo_of_convex {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG : IsIncrDiffeoOn 3 G Gi (Icc u₁ (u₁ + ℓ)) I')
    (hc : ∀ x ∈ Icc u₁ (u₁ + ℓ), c ≤ derivWithin G (Icc u₁ (u₁ + ℓ)) x ∧
      derivWithin G (Icc u₁ (u₁ + ℓ)) x ≤ c⁻¹)
    (hconvDb : Convex ℝ Db) (hcptDb : IsCompact Db) (hudDb : UniqueDiffOn ℝ Db)
    (hord : ∀ p ∈ Db, p.1 ≤ p.2) (hudD : UniqueDiffOn ℝ D)
    (hsub : Db ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' Db)
    {Ω2 r Ω2b rb : ℝ × ℝ → ℝ}
    (hr : ∀ q ∈ Db, r (G q.1, G q.2) = rb q)
    (hΩ : ∀ q ∈ Db, Ω2 (G q.1, G q.2) =
      Ω2b q / (derivWithin G (Icc u₁ (u₁ + ℓ)) q.1 * derivWithin G (Icc u₁ (u₁ + ℓ)) q.2))
    (hG3 : ZClass.holderSemi1 β (Icc u₁ (u₁ + ℓ))
      (iteratedDerivWithin 3 G (Icc u₁ (u₁ + ℓ))) < ⊤)
    (hrC3 : ContDiffOn ℝ (3 : ℕ) r D) (hΩC2 : ContDiffOn ℝ (2 : ℕ) Ω2 D)
    (hΩpos : ∀ p ∈ D, 0 < Ω2 p)
    (hr3 : Loc4b.c3xHolderDerivativeSize 3 β (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT r) < ⊤)
    (hω2 : Loc4b.c3xHolderDerivativeSize 2 β (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT (fun p => Real.log (Ω2 p))) < ⊤) :
    Loc4b.c3xHolderDerivativeSize 3 β (CentreExt.rhoTDomain Db)
        (CentreExt.pullbackRhoT rb) < ⊤ ∧
      Loc4b.c3xHolderDerivativeSize 2 β (CentreExt.rhoTDomain Db)
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2b p))) < ⊤ := by
  set I := Icc u₁ (u₁ + ℓ) with hIdef
  set S := CentreExt.rhoTDomain Db with hSdef
  set T := CentreExt.rhoTDomain D with hTdef
  have hc0 := ctxGc_c_pos hG hc
  have hS : UniqueDiffOn ℝ S := CentreExt.uniqueDiffOn_rhoTDomain hudDb
  have hT : UniqueDiffOn ℝ T := CentreExt.uniqueDiffOn_rhoTDomain hudD
  have hconv : Convex ℝ S := rhoTDomain_convex hconvDb
  have hcpt : IsCompact S := rhoTDomain_compact hcptDb
  obtain ⟨hcoord, hρ, hmap⟩ := setting_facts hsub himg hord
  have hP := goodPred_holder hcpt hβ1
  have hI := hG.uniqueDiffOn
  have hline : ∀ s : ℝ, |s| ≤ 1 → ∀ q ∈ S, q.2 + s * q.1 ∈ I :=
    fun s hs q hq => line_mem hG.ordConnected hcoord hρ hs hq
  -- `G‴(t ± ρ)` is `β`-Hölder on `S`
  have htop : ∀ s : ℝ, |s| ≤ 1 →
      ZClass.holderSemi β S (fun q => iteratedDerivWithin 3 G I (q.2 + s * q.1)) < ⊤ := by
    intro s hs
    refine lt_of_le_of_lt (ZClass.holderSemi_le_ofReal
      (C := (ZClass.holderSemi1 β I (iteratedDerivWithin 3 G I)).toReal * 2 ^ β) ?_)
      ENNReal.ofReal_lt_top
    intro x hx y hy _
    have h1 := ZClass.abs_sub_le_holderSemi1 hG3.ne (hline s hs x hx) (hline s hs y hy)
    have h2 : |(x.2 + s * x.1) - (y.2 + s * y.1)| ^ β ≤ (2 * ZClass.zDist x y) ^ β :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_line_sub_le hs x y) hβ0
    rw [Real.mul_rpow (by norm_num) (ZClass.zDist_nonneg _ _)] at h2
    calc _ ≤ _ := h1
      _ ≤ (ZClass.holderSemi1 β I (iteratedDerivWithin 3 G I)).toReal *
          (2 ^ β * ZClass.zDist x y ^ β) := by gcongr
      _ = _ := by ring
  have hψ := psi_cls hP hS hconv hcpt hI hcoord hG.contDiffOn htop
  -- order-0 composition: the Lipschitz bound of the diagonal map
  have h0 : ∀ f, ContinuousOn f T → ZClass.holderSemi β T f < ⊤ →
      ZClass.holderSemi β S (f ∘ fun q => ((Loc4b.diagonalGaugeRhoT G q).1,
        (Loc4b.diagonalGaugeRhoT G q).2)) < ⊤ := by
    intro f _ hf
    exact lt_of_le_of_lt (Loc4b.c3xGC_holderSemi_comp_lipschitz hβ0 (inv_nonneg.2 hc0.le)
      hmap (fun x hx y hy => (ctxGc_diagonalGeometry hc0 hG hc (hcoord x hx)
        (hcoord y hy) (hρ x hx)).1) hf) ENNReal.ofReal_lt_top
  constructor
  · -- `r̄ = r ∘ (G × G)`
    have hfT : Cls T (fun f => ZClass.holderSemi β T f < ⊤) 3 (CentreExt.pullbackRhoT r) :=
      (cls_iff_forall hT 3 _ (CentreExt.contDiffOn_pullbackRhoT hrC3)).2
        ((holderSize_lt_top_iff _ _ _ _).1 hr3)
    have hcomp := cls_comp hP hS hconv hcpt hmap h0 hψ.1 hψ.2 hfT
    have hbar : Cls S (fun f => ZClass.holderSemi β S f < ⊤) 3 (CentreExt.pullbackRhoT rb) :=
      cls_congr hP hcomp fun q hq => (Loc4b.c3xGC_pullback_field hr hq).symm
    exact (holderSize_lt_top_iff _ _ _ _).2 ((cls_iff_forall hS 3 _ hbar.contDiffOn).1 hbar)
  · -- `ω̄ = ω ∘ (G × G) + log G′(u) + log G′(v)`
    have hψ1 := hψ.1.down hP hS hconv hcpt
    have hψ2 := hψ.2.down hP hS hconv hcpt
    have hlogT : ContDiffOn ℝ (2 : ℕ) (fun p => Real.log (Ω2 p)) D :=
      hΩC2.log fun p hp => (hΩpos p hp).ne'
    have hfT : Cls T (fun f => ZClass.holderSemi β T f < ⊤) 2
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2 p))) :=
      (cls_iff_forall hT 2 _ (CentreExt.contDiffOn_pullbackRhoT hlogT)).2
        ((holderSize_lt_top_iff _ _ _ _).1 hω2)
    have hcomp := cls_comp hP hS hconv hcpt hmap h0 hψ1 hψ2 hfT
    have hdG : DifferentiableOn ℝ G I := hG.contDiffOn.differentiableOn (by norm_num)
    have hGm := cls_lift hP hS hconv hcpt hI (hline (-1) (by simp)) 3 G hG.contDiffOn
      (htop (-1) (by simp))
    have hGp := cls_lift hP hS hconv hcpt hI (hline 1 (by simp)) 3 G hG.contDiffOn
      (htop 1 (by simp))
    have em : EqOn (pd S false fun q => G (q.2 + (-1) * q.1))
        (fun q => derivWithin G I (CentreExt.rhoTInv q).1) S := by
      intro q hq
      rw [pd_lift hS (hline (-1) (by simp)) hdG false hq]
      have a2 : q.2 + (-1) * q.1 = q.2 - q.1 := by ring
      simp only [Bool.false_eq_true, ite_false, one_mul, a2]
      rfl
    have ep : EqOn (pd S false fun q => G (q.2 + 1 * q.1))
        (fun q => derivWithin G I (CentreExt.rhoTInv q).2) S := by
      intro q hq
      rw [pd_lift hS (hline 1 (by simp)) hdG false hq]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      rfl
    have hlm := cls_log hP hS hconv hcpt (cls_congr hP (hGm.pd false) em)
      fun q hq => hG.derivWithin_pos (by norm_num) (hcoord q hq).1
    have hlp := cls_log hP hS hconv hcpt (cls_congr hP (hGp.pd false) ep)
      fun q hq => hG.derivWithin_pos (by norm_num) (hcoord q hq).2
    have hΩposDb : ∀ p ∈ Db, 0 < Ω2 (G p.1, G p.2) := fun p hp =>
      hΩpos _ (by rw [himg]; exact mem_image_of_mem _ hp)
    have hbar : Cls S (fun f => ZClass.holderSemi β S f < ⊤) 2
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2b p))) := by
      refine cls_congr hP (cls_add hP hS hcomp (cls_add hP hS hlm hlp)) fun q hq => ?_
      have := ctxGc_logOmega2_pullback hG hsub hΩ hΩposDb hq
      simp only [Pi.add_apply, Function.comp_apply, CentreExt.pullbackRhoT_apply] at this ⊢
      exact this.symm
    exact (holderSize_lt_top_iff _ _ _ _).2 ((cls_iff_forall hS 2 _ hbar.contDiffOn).1 hbar)

end CriticalCollapse.Cext206.Gauge3
