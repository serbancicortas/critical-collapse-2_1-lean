module

public import CriticalCollapse.Proofs.Cext206.GaugePairs

@[expose] public section
namespace CriticalCollapse.Cext206.Gauge3
open Set DoubleNull Loc4b GC3
open scoped ENNReal

/-- Graph node CTX-GC: the source two-sided
positive gauge slopes force the comparison constant to be positive. -/
theorem ctxGc_c_pos {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹) : 0 < c := by
  obtain ⟨x,hx,-⟩ := hG.nontrivial
  have hpos := hG.derivWithin_pos (by norm_num) hx
  by_contra h'
  have h : c ≤ 0 := le_of_not_gt h'
  have h1 := (hc x hx).2
  have h2 : c⁻¹ ≤ 0 := inv_nonpos.mpr h
  linarith

/-- Graph node CTX-GC: a source C³ local
gauge has Lipschitz second derivative on its closed interval. -/
theorem ctxGc_second_lipschitz {G Gi : ℝ → ℝ} {a b : ℝ} {I' : Set ℝ}
    (hG : IsIncrDiffeoOn 3 G Gi (Icc a b) I') :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |iteratedDerivWithin 2 G (Icc a b) x-iteratedDerivWithin 2 G (Icc a b) y| ≤ L*|x-y| := by
  have hreg : ContDiffOn ℝ 1 (iteratedDerivWithin 2 G (Icc a b)) (Icc a b) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hG.uniqueDiffOn).mp hG.contDiffOn).2
  obtain ⟨L,hL⟩ := hreg.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  exact ⟨L,L.coe_nonneg,fun x hx y hy => by
    simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy⟩

variable {G Gi : ℝ → ℝ} {u₁ ℓ c : ℝ} {I' : Set ℝ} {Db D : Set (ℝ × ℝ)}

/-- Graph node CTX-GC(b,d): finite scalar
second-order weighted size transfers through the actual C³ gauge on a
compact convex source domain. The weighted-pair subdivision is proved
at this regularity; a C⁴ extension is not required. -/
theorem ctxGc_scalarTwo_of_convex {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hG : IsIncrDiffeoOn 3 G Gi (Icc u₁ (u₁ + ℓ)) I')
    (hc : ∀ x ∈ Icc u₁ (u₁ + ℓ), c ≤ derivWithin G (Icc u₁ (u₁ + ℓ)) x ∧
      derivWithin G (Icc u₁ (u₁ + ℓ)) x ≤ c⁻¹)
    (hconvDb : Convex ℝ Db) (hcptDb : IsCompact Db) (hudDb : UniqueDiffOn ℝ Db)
    (hord : ∀ p ∈ Db, p.1 ≤ p.2) (hudD : UniqueDiffOn ℝ D)
    (hsub : Db ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' Db)
    {φ φb : ℝ × ℝ → ℝ} (hφ : ∀ q ∈ Db, φ (G q.1, G q.2) = φb q)
    (hφC2 : ContDiffOn ℝ (2 : ℕ) φ D)
    (hφ2 : Loc4b.c3xWeightedDerivativeSize 2 α (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT φ) < ⊤) :
    Loc4b.c3xWeightedDerivativeSize 2 α (CentreExt.rhoTDomain Db)
      (CentreExt.pullbackRhoT φb) < ⊤ := by
  set I := Icc u₁ (u₁ + ℓ) with hIdef
  set S := CentreExt.rhoTDomain Db with hSdef
  set T := CentreExt.rhoTDomain D with hTdef
  have hc0 := ctxGc_c_pos hG hc
  have hS : UniqueDiffOn ℝ S := CentreExt.uniqueDiffOn_rhoTDomain hudDb
  have hT : UniqueDiffOn ℝ T := CentreExt.uniqueDiffOn_rhoTDomain hudD
  have hconv : Convex ℝ S := rhoTDomain_convex hconvDb
  have hcpt : IsCompact S := rhoTDomain_compact hcptDb
  obtain ⟨hcoord, hρ, hmap⟩ := setting_facts hsub himg hord
  have hP := goodPred_z hcpt hα1
  -- the components of the diagonal map are in the order-2 class
  obtain ⟨L, hL0, hL⟩ := ctxGc_second_lipschitz hG
  have hψ := psi_cls hP hS hconv hcpt hG.uniqueDiffOn hcoord
    (show ContDiffOn ℝ (2 : ℕ) G I from hG.contDiffOn.of_le (by norm_cast))
    (fun s hs => hP.lip _ (2 * L) fun x hx y hy => by
      have hx' : x.2 + s * x.1 ∈ I := by
        rcases abs_le.1 hs with ⟨h1, h2⟩
        exact (hG.ordConnected.out (hcoord x hx).1 (hcoord x hx).2) ⟨by nlinarith [hρ x hx],
          by nlinarith [hρ x hx]⟩
      have hy' : y.2 + s * y.1 ∈ I := by
        rcases abs_le.1 hs with ⟨h1, h2⟩
        exact (hG.ordConnected.out (hcoord y hy).1 (hcoord y hy).2) ⟨by nlinarith [hρ y hy],
          by nlinarith [hρ y hy]⟩
      have := hL _ hx' _ hy'
      calc _ ≤ L * |(x.2 + s * x.1) - (y.2 + s * y.1)| := this
        _ ≤ L * (2 * ZClass.zDist x y) := by gcongr; exact abs_line_sub_le hs x y
        _ = 2 * L * ZClass.zDist x y := by ring)
  -- order-0 composition: the weighted chaining
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / c ^ 2)
  have hN' : 2 ≤ c ^ 2 * (N : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).1 hN
    linarith
  have h0 : ∀ f, ContinuousOn f T → ZClass.zSemi α T f < ⊤ →
      ZClass.zSemi α S (f ∘ fun q => ((Loc4b.diagonalGaugeRhoT G q).1,
        (Loc4b.diagonalGaugeRhoT G q).2)) < ⊤ := by
    intro f _ hf
    exact lt_of_le_of_lt (ctxGc_zSemi_diagonal_comp hc0 hα hG hc hconv hcoord hρ N hN'
      hmap hf) (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  -- the unbarred field is in the class on `T`
  have hfT : Cls T (fun f => ZClass.zSemi α T f < ⊤) 2 (CentreExt.pullbackRhoT φ) :=
    (cls_iff_forall hT 2 _ (CentreExt.contDiffOn_pullbackRhoT hφC2)).2
      ((weightedSize_lt_top_iff _ _ _ _).1 hφ2)
  have hcomp := cls_comp hP hS hconv hcpt hmap h0 hψ.1 hψ.2 hfT
  have hbar : Cls S (fun f => ZClass.zSemi α S f < ⊤) 2 (CentreExt.pullbackRhoT φb) :=
    cls_congr hP hcomp fun q hq => (Loc4b.c3xGC_pullback_field hφ hq).symm
  exact (weightedSize_lt_top_iff _ _ _ _).2
    ((cls_iff_forall hS 2 _ hbar.contDiffOn).1 hbar)

end CriticalCollapse.Cext206.Gauge3
