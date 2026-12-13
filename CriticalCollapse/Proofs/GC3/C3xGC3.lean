module

public import CriticalCollapse.Proofs.GC3.Cls
public import CriticalCollapse.Proofs.GC2.C3xGC2

/-!
# C3X-GC, clauses (ii) and (iii)

Clause (i) is `Loc4b.c3xGC_preservesC3`. Here, for the diagonal map `(u,v) ↦ (G u, G v)` with
`G` an increasing `C⁴` diffeomorphism of `I = [u₁, u₁+ℓ]`, `G(u₁) = u₁`, `c ≤ G′ ≤ c⁻¹`, and the
GT-32 field laws on a barred domain `Db ⊆ I × I` with image `D`:

* (ii) `⟨φ⟩₃ < ∞ ⟹ ⟨φ̄⟩₃ < ∞` if `G‴` is Lipschitz (`c3xGC_clauseII`);
* (iii) `[∂⁴r]_β, [∂³ω]_β < ∞ ⟹ [∂⁴r̄]_β, [∂³ω̄]_β < ∞` if `[G⁗]_β < ∞`, `ω = log Ω²`
  (`c3xGC_clauseIII`).

The sizes are the C3-X carriers `Loc4b.c3xWeightedDerivativeSize` and
`Loc4b.c3xHolderDerivativeSize` of the `(ρ,t)` pullbacks.

Proof: the inductive Faà di Bruno / Hölder product calculus `GC3.Cls`
(`Cls.lean`), applied with the two finiteness predicates `[·]_β < ∞` and `⟨·⟩ < ∞`; the order-0
composition step is the Lipschitz bound of the diagonal map (`Loc4b.c3xGC_holderSemi_comp_lipschitz`)
and, for the weighted part, the source's chaining in `⌈2c⁻²⌉` steps on the convex domain
(`GC2.c3xGC2_zSemi_diagonal_comp`). The gauge terms `log G′(t∓ρ)` of `ω̄`
(`Loc4b.c3xGC_logOmega2_pullback`) are handled by the `log`/lift closure of `Cls`.

The general theorems (`c3xGC_clauseII_of_convex`, `c3xGC_clauseIII_of_convex`) take a compact
convex barred domain with unique within-derivatives in `{u ≤ v}` whose image has unique
within-derivatives; the node theorems specialise to the source's closed centre triangles
`Δ(a,b) = {a ≤ u ≤ v ≤ b}`, whose image is the centre triangle `Δ(G a, G b)`.
-/

@[expose] public section

namespace CriticalCollapse
namespace GC3

open Set DoubleNull
open Loc4b (pd)
open scoped ENNReal

/-! ### The two finiteness predicates -/

/-- Graph node C3X-GC, helper: `[·]_β < ∞` is a `GoodPred` on a compact set for
`β ≤ 1`. -/
theorem goodPred_holder {S : Set (ℝ × ℝ)} (hcpt : IsCompact S) {β : ℝ} (hβ1 : β ≤ 1) :
    GoodPred S (fun f => ZClass.holderSemi β S f < ⊤) where
  dom2 f₁ f₂ g K hK h1 h2 hdom := by
    refine lt_of_le_of_lt (ZClass.holderSemi_le_ofReal (C := K *
      ((ZClass.holderSemi β S f₁).toReal + (ZClass.holderSemi β S f₂).toReal)) ?_)
      ENNReal.ofReal_lt_top
    intro x hx y hy _
    have a1 := ZClass.abs_sub_le_holderSemi h1.ne hx hy
    have a2 := ZClass.abs_sub_le_holderSemi h2.ne hx hy
    calc |g x - g y| ≤ K * (|f₁ x - f₁ y| + |f₂ x - f₂ y|) := hdom x hx y hy
      _ ≤ K * ((ZClass.holderSemi β S f₁).toReal * ZClass.zDist x y ^ β +
          (ZClass.holderSemi β S f₂).toReal * ZClass.zDist x y ^ β) := by gcongr
      _ = _ := by ring
  lip g L hL := by
    obtain ⟨d, hd⟩ := exists_zDist_le_of_compact hcpt
    refine lt_of_le_of_lt (CentreExt.holderSemi_le_of_lipschitz hβ1 (le_max_right L 0)
      (fun x hx y hy => (hd x hx y hy).1) (fun x hx y hy => ?_)) ENNReal.ofReal_lt_top
    exact (hL x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ZClass.zDist_nonneg _ _))

/-- Graph node C3X-GC, helper: `⟨·⟩ = [·]_β + [·]_w < ∞` is a `GoodPred` on a
compact set for `1/2 ≤ α ≤ 1`. -/
theorem goodPred_z {S : Set (ℝ × ℝ)} (hcpt : IsCompact S) {α : ℝ} (hα1 : α ≤ 1) :
    GoodPred S (fun f => ZClass.zSemi α S f < ⊤) where
  dom2 f₁ f₂ g K hK h1 h2 hdom := by
    have hH := (goodPred_holder hcpt (β := α - 1 / 2) (by linarith)).dom2 f₁ f₂ g K hK
      (lt_of_le_of_lt le_self_add h1) (lt_of_le_of_lt le_self_add h2) hdom
    have hW1 : ZClass.weightedSemi α S f₁ < ⊤ := lt_of_le_of_lt le_add_self h1
    have hW2 : ZClass.weightedSemi α S f₂ < ⊤ := lt_of_le_of_lt le_add_self h2
    refine ENNReal.add_lt_top.2 ⟨hH, lt_of_le_of_lt (ZClass.weightedSemi_le_ofReal (C := K *
      ((ZClass.weightedSemi α S f₁).toReal + (ZClass.weightedSemi α S f₂).toReal)) ?_)
      ENNReal.ofReal_lt_top⟩
    intro x hx y hy hpos hle
    have hx0 : 0 ≤ x.1 := by linarith
    have hw0 : 0 ≤ x.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    have a1 := ZClass.weighted_le_weightedSemi hW1.ne hx hy hpos hle
    have a2 := ZClass.weighted_le_weightedSemi hW2.ne hx hy hpos hle
    calc x.1 ^ (1 / 2 : ℝ) * |g x - g y|
        ≤ x.1 ^ (1 / 2 : ℝ) * (K * (|f₁ x - f₁ y| + |f₂ x - f₂ y|)) :=
          mul_le_mul_of_nonneg_left (hdom x hx y hy) hw0
      _ = K * (x.1 ^ (1 / 2 : ℝ) * |f₁ x - f₁ y| + x.1 ^ (1 / 2 : ℝ) * |f₂ x - f₂ y|) := by
          ring
      _ ≤ K * ((ZClass.weightedSemi α S f₁).toReal * ZClass.zDist x y ^ α +
          (ZClass.weightedSemi α S f₂).toReal * ZClass.zDist x y ^ α) := by gcongr
      _ = _ := by ring
  lip g L hL := by
    have hH := (goodPred_holder hcpt (β := α - 1 / 2) (by linarith)).lip g L hL
    obtain ⟨d, hd⟩ := exists_zDist_le_of_compact hcpt
    refine ENNReal.add_lt_top.2 ⟨hH, lt_of_le_of_lt
      (CentreExt.weightedSemi_le_of_lipschitz hα1 (le_max_right L 0)
        (fun x hx y hy => (hd x hx y hy).1) (fun x hx => (le_abs_self _).trans (hd x hx x hx).2)
        (fun x hx y hy => ?_)) ENNReal.ofReal_lt_top⟩
    exact (hL x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ZClass.zDist_nonneg _ _))

/-! ### Carriers versus termwise finiteness -/

theorem holderSize_lt_top_iff (j : ℕ) (β : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Loc4b.c3xHolderDerivativeSize j β Ω f < ⊤ ↔
      ∀ d : Fin j → Bool,
        ZClass.holderSemi β Ω ((List.ofFn d).foldr (fun b g => pd Ω b g) f) < ⊤ := by
  unfold Loc4b.c3xHolderDerivativeSize
  constructor
  · intro h d
    exact lt_of_le_of_lt (le_iSup (fun e : Fin j → Bool =>
      ZClass.holderSemi β Ω ((List.ofFn e).foldr (fun b g => pd Ω b g) f)) d) h
  · intro h
    exact lt_top_iff_ne_top.mpr (iSup_ne_top (fun d : Fin j → Bool => (h d).ne))

theorem weightedSize_lt_top_iff (j : ℕ) (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Loc4b.c3xWeightedDerivativeSize j α Ω f < ⊤ ↔
      ∀ d : Fin j → Bool,
        ZClass.zSemi α Ω ((List.ofFn d).foldr (fun b g => pd Ω b g) f) < ⊤ := by
  unfold Loc4b.c3xWeightedDerivativeSize
  constructor
  · intro h d
    exact lt_of_le_of_lt (le_iSup (fun e : Fin j → Bool =>
      ZClass.zSemi α Ω ((List.ofFn e).foldr (fun b g => pd Ω b g) f)) d) h
  · intro h
    exact lt_top_iff_ne_top.mpr (iSup_ne_top (fun d : Fin j → Bool => (h d).ne))

/-! ### Geometry of the setting -/

theorem rhoTDomain_convex {Db : Set (ℝ × ℝ)} (h : Convex ℝ Db) :
    Convex ℝ (CentreExt.rhoTDomain Db) := by
  have := h.linear_preimage CentreExt.rhoTInvLinear.toLinearMap
  have he : (CentreExt.rhoTInvLinear.toLinearMap : ℝ × ℝ → ℝ × ℝ) = CentreExt.rhoTInv := by
    rw [ContinuousLinearMap.coe_coe, CentreExt.coe_rhoTInvLinear]
  rwa [he] at this

theorem rhoTDomain_compact {Db : Set (ℝ × ℝ)} (h : IsCompact Db) :
    IsCompact (CentreExt.rhoTDomain Db) := by
  rw [CentreExt.rhoTDomain_eq_image]
  exact h.image (by unfold CentreExt.rhoTMap; fun_prop)

theorem abs_line_sub_le {s : ℝ} (hs : |s| ≤ 1) (x y : ℝ × ℝ) :
    |(x.2 + s * x.1) - (y.2 + s * y.1)| ≤ 2 * ZClass.zDist x y := by
  have e : (x.2 + s * x.1) - (y.2 + s * y.1) = (x.2 - y.2) + s * (x.1 - y.1) := by ring
  rw [e]
  have h1 := ZClass.abs_fst_sub_le_zDist x y
  have h2 := ZClass.abs_snd_sub_le_zDist x y
  calc |(x.2 - y.2) + s * (x.1 - y.1)| ≤ |x.2 - y.2| + |s| * |x.1 - y.1| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ZClass.zDist x y + 1 * ZClass.zDist x y := by
        gcongr
    _ = 2 * ZClass.zDist x y := by ring

theorem gauge_c_pos {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ} (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹) : 0 < c := by
  obtain ⟨x, hx, -⟩ := hG.nontrivial
  have hpos := hG.derivWithin_pos (by norm_num) hx
  by_contra h'
  have h : c ≤ 0 := le_of_not_gt h'
  have h1 := (hc x hx).2
  have h2 : c⁻¹ ≤ 0 := inv_nonpos.mpr h
  linarith

/-- Graph node C3X-GC, helper: both `(ρ,t)` components of the diagonal map lie
in the order-`j` class, given `G ∈ C^j(I)` and the predicate for `G^{(j)}(t ± ρ)`. -/
theorem psi_cls {S : Set (ℝ × ℝ)} {P : (ℝ × ℝ → ℝ) → Prop} (hP : GoodPred S P)
    (hS : UniqueDiffOn ℝ S) (hconv : Convex ℝ S) (hcpt : IsCompact S)
    {G : ℝ → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) {j : ℕ}
    (hGj : ContDiffOn ℝ j G I)
    (htop : ∀ s : ℝ, |s| ≤ 1 → P (fun q => iteratedDerivWithin j G I (q.2 + s * q.1))) :
    Cls S P j (fun q => (Loc4b.diagonalGaugeRhoT G q).1) ∧
      Cls S P j (fun q => (Loc4b.diagonalGaugeRhoT G q).2) := by
  have hp := cls_lift hP hS hconv hcpt hI (s := 1)
    (fun q hq => by simpa using (hcoord q hq).2) j G hGj (htop 1 (by simp))
  have hm := cls_lift hP hS hconv hcpt hI (s := -1)
    (fun q hq => by simpa [sub_eq_add_neg] using (hcoord q hq).1) j G hGj (htop (-1) (by simp))
  have hp' := cls_const_mul hP hS hconv hcpt (1 / 2) hp
  have hm1 := cls_const_mul hP hS hconv hcpt (-1 / 2) hm
  have hm2 := cls_const_mul hP hS hconv hcpt (1 / 2) hm
  have a1 : ∀ q : ℝ × ℝ, q.2 + 1 * q.1 = q.2 + q.1 := fun q => by ring
  have a2 : ∀ q : ℝ × ℝ, q.2 + (-1) * q.1 = q.2 - q.1 := fun q => by ring
  constructor
  · refine cls_congr hP (cls_add hP hS hp' hm1) fun q _ => ?_
    simp only [Pi.add_apply, Loc4b.diagonalGaugeRhoT, a1, a2]
    ring
  · refine cls_congr hP (cls_add hP hS hp' hm2) fun q _ => ?_
    simp only [Pi.add_apply, Loc4b.diagonalGaugeRhoT, a1, a2]
    ring

/-! ### The general clauses on a convex barred domain -/

section general

variable {G Gi : ℝ → ℝ} {u₁ ℓ c : ℝ} {I' : Set ℝ} {Db D : Set (ℝ × ℝ)}

/-- Graph node C3X-GC, the common geometric consequences of the setting:
`S = (ρ,t)(Db)` is compact, convex, with unique within-derivatives, in `{ρ ≥ 0}`; the diagonal
map sends it into `T = (ρ,t)(D)`; the pulled-back barred field is the pulled-back field composed
with the diagonal map. -/
theorem setting_facts (hsub : Db ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' Db) (hord : ∀ p ∈ Db, p.1 ≤ p.2) :
    (∀ q ∈ CentreExt.rhoTDomain Db,
        q.2 - q.1 ∈ Icc u₁ (u₁ + ℓ) ∧ q.2 + q.1 ∈ Icc u₁ (u₁ + ℓ)) ∧
      (∀ q ∈ CentreExt.rhoTDomain Db, 0 ≤ q.1) ∧
      MapsTo (Loc4b.diagonalGaugeRhoT G) (CentreExt.rhoTDomain Db)
        (CentreExt.rhoTDomain D) := by
  refine ⟨fun q hq => hsub hq, fun q hq => ?_, fun q hq => ?_⟩
  · have := hord _ hq
    simp only [CentreExt.rhoTInv] at this
    linarith
  · rw [himg, Loc4b.c3xGC_rhoTDomain_image]
    exact mem_image_of_mem _ hq

/-- Graph node C3X-GC, clause (ii) on a compact convex barred domain
`Db ⊆ {u ≤ v}` with unique within-derivatives whose image `D` has unique within-derivatives:
if `G‴` is Lipschitz on `I`, `φ ∈ C³(D)` and `⟨φ⟩₃ < ∞` (on the `(ρ,t)` pullback), then
`⟨φ̄⟩₃ < ∞`. -/
theorem c3xGC_clauseII_of_convex {α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hG : IsIncrDiffeoOn 4 G Gi (Icc u₁ (u₁ + ℓ)) I')
    (hc : ∀ x ∈ Icc u₁ (u₁ + ℓ), c ≤ derivWithin G (Icc u₁ (u₁ + ℓ)) x ∧
      derivWithin G (Icc u₁ (u₁ + ℓ)) x ≤ c⁻¹)
    (hconvDb : Convex ℝ Db) (hcptDb : IsCompact Db) (hudDb : UniqueDiffOn ℝ Db)
    (hord : ∀ p ∈ Db, p.1 ≤ p.2) (hudD : UniqueDiffOn ℝ D)
    (hsub : Db ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' Db)
    {φ φb : ℝ × ℝ → ℝ} (hφ : ∀ q ∈ Db, φ (G q.1, G q.2) = φb q)
    (hG3 : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc u₁ (u₁ + ℓ), ∀ y ∈ Icc u₁ (u₁ + ℓ),
      |iteratedDerivWithin 3 G (Icc u₁ (u₁ + ℓ)) x -
        iteratedDerivWithin 3 G (Icc u₁ (u₁ + ℓ)) y| ≤ L * |x - y|)
    (hφC3 : ContDiffOn ℝ (3 : ℕ) φ D)
    (hφ3 : Loc4b.c3xWeightedDerivativeSize 3 α (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT φ) < ⊤) :
    Loc4b.c3xWeightedDerivativeSize 3 α (CentreExt.rhoTDomain Db)
      (CentreExt.pullbackRhoT φb) < ⊤ := by
  set I := Icc u₁ (u₁ + ℓ) with hIdef
  set S := CentreExt.rhoTDomain Db with hSdef
  set T := CentreExt.rhoTDomain D with hTdef
  have hc0 := gauge_c_pos hG hc
  have hS : UniqueDiffOn ℝ S := CentreExt.uniqueDiffOn_rhoTDomain hudDb
  have hT : UniqueDiffOn ℝ T := CentreExt.uniqueDiffOn_rhoTDomain hudD
  have hconv : Convex ℝ S := rhoTDomain_convex hconvDb
  have hcpt : IsCompact S := rhoTDomain_compact hcptDb
  obtain ⟨hcoord, hρ, hmap⟩ := setting_facts hsub himg hord
  have hP := goodPred_z hcpt hα1
  -- the components of the diagonal map are in the order-3 class
  obtain ⟨L, hL0, hL⟩ := hG3
  have hψ := psi_cls hP hS hconv hcpt hG.uniqueDiffOn hcoord
    (show ContDiffOn ℝ (3 : ℕ) G I from hG.contDiffOn.of_le (by norm_cast))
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
    exact lt_of_le_of_lt (GC2.c3xGC2_zSemi_diagonal_comp hc0 hα hG hc hconv hcoord hρ N hN'
      hmap hf) (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  -- the unbarred field is in the class on `T`
  have hfT : Cls T (fun f => ZClass.zSemi α T f < ⊤) 3 (CentreExt.pullbackRhoT φ) :=
    (cls_iff_forall hT 3 _ (CentreExt.contDiffOn_pullbackRhoT hφC3)).2
      ((weightedSize_lt_top_iff _ _ _ _).1 hφ3)
  have hcomp := cls_comp hP hS hconv hcpt hmap h0 hψ.1 hψ.2 hfT
  have hbar : Cls S (fun f => ZClass.zSemi α S f < ⊤) 3 (CentreExt.pullbackRhoT φb) :=
    cls_congr hP hcomp fun q hq => (Loc4b.c3xGC_pullback_field hφ hq).symm
  exact (weightedSize_lt_top_iff _ _ _ _).2
    ((cls_iff_forall hS 3 _ hbar.contDiffOn).1 hbar)

theorem line_mem {S : Set (ℝ × ℝ)} {I : Set ℝ} (hI : I.OrdConnected)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (hρ : ∀ q ∈ S, 0 ≤ q.1)
    {s : ℝ} (hs : |s| ≤ 1) {q : ℝ × ℝ} (hq : q ∈ S) : q.2 + s * q.1 ∈ I := by
  rcases abs_le.1 hs with ⟨h1, h2⟩
  exact (hI.out (hcoord q hq).1 (hcoord q hq).2) ⟨by nlinarith [hρ q hq], by nlinarith [hρ q hq]⟩

/-- Graph node C3X-GC, clause (iii) on a compact convex barred domain
`Db ⊆ {u ≤ v}` with unique within-derivatives whose image `D` has unique within-derivatives:
if `[G⁗]_β < ∞` on `I`, `r ∈ C⁴(D)`, `Ω² ∈ C³(D)`, `Ω² > 0` on `D` (so that `ω = log Ω²` is
defined), `[∂⁴r]_β < ∞` and `[∂³ω]_β < ∞` (on the `(ρ,t)` pullbacks), then `[∂⁴r̄]_β < ∞` and
`[∂³ω̄]_β < ∞`. -/
theorem c3xGC_clauseIII_of_convex {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG : IsIncrDiffeoOn 4 G Gi (Icc u₁ (u₁ + ℓ)) I')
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
    (hG4 : ZClass.holderSemi1 β (Icc u₁ (u₁ + ℓ))
      (iteratedDerivWithin 4 G (Icc u₁ (u₁ + ℓ))) < ⊤)
    (hrC4 : ContDiffOn ℝ (4 : ℕ) r D) (hΩC3 : ContDiffOn ℝ (3 : ℕ) Ω2 D)
    (hΩpos : ∀ p ∈ D, 0 < Ω2 p)
    (hr4 : Loc4b.c3xHolderDerivativeSize 4 β (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT r) < ⊤)
    (hω3 : Loc4b.c3xHolderDerivativeSize 3 β (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT (fun p => Real.log (Ω2 p))) < ⊤) :
    Loc4b.c3xHolderDerivativeSize 4 β (CentreExt.rhoTDomain Db)
        (CentreExt.pullbackRhoT rb) < ⊤ ∧
      Loc4b.c3xHolderDerivativeSize 3 β (CentreExt.rhoTDomain Db)
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2b p))) < ⊤ := by
  set I := Icc u₁ (u₁ + ℓ) with hIdef
  set S := CentreExt.rhoTDomain Db with hSdef
  set T := CentreExt.rhoTDomain D with hTdef
  have hc0 := gauge_c_pos hG hc
  have hS : UniqueDiffOn ℝ S := CentreExt.uniqueDiffOn_rhoTDomain hudDb
  have hT : UniqueDiffOn ℝ T := CentreExt.uniqueDiffOn_rhoTDomain hudD
  have hconv : Convex ℝ S := rhoTDomain_convex hconvDb
  have hcpt : IsCompact S := rhoTDomain_compact hcptDb
  obtain ⟨hcoord, hρ, hmap⟩ := setting_facts hsub himg hord
  have hP := goodPred_holder hcpt hβ1
  have hI := hG.uniqueDiffOn
  have hline : ∀ s : ℝ, |s| ≤ 1 → ∀ q ∈ S, q.2 + s * q.1 ∈ I :=
    fun s hs q hq => line_mem hG.ordConnected hcoord hρ hs hq
  -- `G⁗(t ± ρ)` is `β`-Hölder on `S`
  have htop : ∀ s : ℝ, |s| ≤ 1 →
      ZClass.holderSemi β S (fun q => iteratedDerivWithin 4 G I (q.2 + s * q.1)) < ⊤ := by
    intro s hs
    refine lt_of_le_of_lt (ZClass.holderSemi_le_ofReal
      (C := (ZClass.holderSemi1 β I (iteratedDerivWithin 4 G I)).toReal * 2 ^ β) ?_)
      ENNReal.ofReal_lt_top
    intro x hx y hy _
    have h1 := ZClass.abs_sub_le_holderSemi1 hG4.ne (hline s hs x hx) (hline s hs y hy)
    have h2 : |(x.2 + s * x.1) - (y.2 + s * y.1)| ^ β ≤ (2 * ZClass.zDist x y) ^ β :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_line_sub_le hs x y) hβ0
    rw [Real.mul_rpow (by norm_num) (ZClass.zDist_nonneg _ _)] at h2
    calc _ ≤ _ := h1
      _ ≤ (ZClass.holderSemi1 β I (iteratedDerivWithin 4 G I)).toReal *
          (2 ^ β * ZClass.zDist x y ^ β) := by gcongr
      _ = _ := by ring
  have hψ := psi_cls hP hS hconv hcpt hI hcoord hG.contDiffOn htop
  -- order-0 composition: the Lipschitz bound of the diagonal map
  have h0 : ∀ f, ContinuousOn f T → ZClass.holderSemi β T f < ⊤ →
      ZClass.holderSemi β S (f ∘ fun q => ((Loc4b.diagonalGaugeRhoT G q).1,
        (Loc4b.diagonalGaugeRhoT G q).2)) < ⊤ := by
    intro f _ hf
    exact lt_of_le_of_lt (Loc4b.c3xGC_holderSemi_comp_lipschitz hβ0 (inv_nonneg.2 hc0.le)
      hmap (fun x hx y hy => (Loc4b.c3xGC_diagonalGeometry hc0 hG hc (hcoord x hx)
        (hcoord y hy) (hρ x hx)).1) hf) ENNReal.ofReal_lt_top
  constructor
  · -- `r̄ = r ∘ (G × G)`
    have hfT : Cls T (fun f => ZClass.holderSemi β T f < ⊤) 4 (CentreExt.pullbackRhoT r) :=
      (cls_iff_forall hT 4 _ (CentreExt.contDiffOn_pullbackRhoT hrC4)).2
        ((holderSize_lt_top_iff _ _ _ _).1 hr4)
    have hcomp := cls_comp hP hS hconv hcpt hmap h0 hψ.1 hψ.2 hfT
    have hbar : Cls S (fun f => ZClass.holderSemi β S f < ⊤) 4 (CentreExt.pullbackRhoT rb) :=
      cls_congr hP hcomp fun q hq => (Loc4b.c3xGC_pullback_field hr hq).symm
    exact (holderSize_lt_top_iff _ _ _ _).2 ((cls_iff_forall hS 4 _ hbar.contDiffOn).1 hbar)
  · -- `ω̄ = ω ∘ (G × G) + log G′(u) + log G′(v)`
    have hψ1 := hψ.1.down hP hS hconv hcpt
    have hψ2 := hψ.2.down hP hS hconv hcpt
    have hlogT : ContDiffOn ℝ (3 : ℕ) (fun p => Real.log (Ω2 p)) D :=
      hΩC3.log fun p hp => (hΩpos p hp).ne'
    have hfT : Cls T (fun f => ZClass.holderSemi β T f < ⊤) 3
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2 p))) :=
      (cls_iff_forall hT 3 _ (CentreExt.contDiffOn_pullbackRhoT hlogT)).2
        ((holderSize_lt_top_iff _ _ _ _).1 hω3)
    have hcomp := cls_comp hP hS hconv hcpt hmap h0 hψ1 hψ2 hfT
    have hdG : DifferentiableOn ℝ G I := hG.contDiffOn.differentiableOn (by norm_num)
    have hGm := cls_lift hP hS hconv hcpt hI (hline (-1) (by simp)) 4 G hG.contDiffOn
      (htop (-1) (by simp))
    have hGp := cls_lift hP hS hconv hcpt hI (hline 1 (by simp)) 4 G hG.contDiffOn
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
    have hbar : Cls S (fun f => ZClass.holderSemi β S f < ⊤) 3
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2b p))) := by
      refine cls_congr hP (cls_add hP hS hcomp (cls_add hP hS hlm hlp)) fun q hq => ?_
      have := Loc4b.c3xGC_logOmega2_pullback hG hsub hΩ hΩposDb hq
      simp only [Pi.add_apply, Function.comp_apply, CentreExt.pullbackRhoT_apply] at this ⊢
      exact this.symm
    exact (holderSize_lt_top_iff _ _ _ _).2 ((cls_iff_forall hS 3 _ hbar.contDiffOn).1 hbar)

end general

/-! ### The node theorems on the source's closed centre triangles -/

/-- Graph node C3X-GC, domain helper: the image of the closed centre triangle
`Δ(a,b) ⊆ I × I` under `(u,v) ↦ (G u, G v)` is the centre triangle `Δ(G a, G b)`. -/
theorem image_centreTriangle {G Gi : ℝ → ℝ} {I I' : Set ℝ} (hG : IsIncrDiffeoOn 4 G Gi I I')
    {a b : ℝ} (hab : a < b) (hsub : CentreExt.centreTriangle a b ⊆ I ×ˢ I) :
    (fun q => (G q.1, G q.2)) '' CentreExt.centreTriangle a b =
      CentreExt.centreTriangle (G a) (G b) := by
  have hab' : (a, b) ∈ CentreExt.centreTriangle a b := ⟨le_rfl, hab.le, le_rfl⟩
  have ha : a ∈ I := (hsub hab').1
  have hb : b ∈ I := (hsub hab').2
  have hIcc : Icc a b ⊆ I := hG.ordConnected.out ha hb
  have hmono := hG.strictMonoOn
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    have hq1 : q.1 ∈ I := hIcc ⟨h1, h2.trans h3⟩
    have hq2 : q.2 ∈ I := hIcc ⟨h1.trans h2, h3⟩
    exact ⟨hmono.monotoneOn ha hq1 h1, hmono.monotoneOn hq1 hq2 h2,
      hmono.monotoneOn hq2 hb h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hcont : ContinuousOn G (Icc a b) := hG.contDiffOn.continuousOn.mono hIcc
    obtain ⟨x1, hx1, hGx1⟩ := intermediate_value_Icc hab.le hcont ⟨h1, h2.trans h3⟩
    obtain ⟨x2, hx2, hGx2⟩ := intermediate_value_Icc hab.le hcont ⟨h1.trans h2, h3⟩
    have hx12 : x1 ≤ x2 := by
      by_contra hlt
      have := hmono (hIcc hx2) (hIcc hx1) (lt_of_not_ge hlt)
      rw [hGx1, hGx2] at this
      linarith
    exact ⟨(x1, x2), ⟨hx1.1, hx12, hx2.2⟩, by simp [hGx1, hGx2]⟩

/-- Graph node C3X-GC, domain helper: the closed centre triangle `Δ(a,b)` (`a < b`) and its
image satisfy the domain hypotheses of the general clauses. -/
theorem centreTriangle_facts {G Gi : ℝ → ℝ} {I I' : Set ℝ} (hG : IsIncrDiffeoOn 4 G Gi I I')
    {a b : ℝ} (hab : a < b) (hsub : CentreExt.centreTriangle a b ⊆ I ×ˢ I) :
    Convex ℝ (CentreExt.centreTriangle a b) ∧ IsCompact (CentreExt.centreTriangle a b) ∧
      UniqueDiffOn ℝ (CentreExt.centreTriangle a b) ∧
      (∀ p ∈ CentreExt.centreTriangle a b, p.1 ≤ p.2) ∧
      UniqueDiffOn ℝ ((fun q => (G q.1, G q.2)) '' CentreExt.centreTriangle a b) := by
  refine ⟨CentreExt.convex_centreTriangle a b, ?_, CentreExt.uniqueDiffOn_centreTriangle hab,
    fun p hp => hp.2.1, ?_⟩
  · have he : CentreExt.centreTriangle a b =
        {p : ℝ × ℝ | a ≤ p.1} ∩ ({p | p.1 ≤ p.2} ∩ {p | p.2 ≤ b}) := by
      ext p; simp [CentreExt.centreTriangle]
    have hcl : IsClosed (CentreExt.centreTriangle a b) := by
      rw [he]
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
    refine ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := a) (b := b))).of_isClosed_subset
      hcl ?_
    intro p hp
    exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  · have hab' : (a, b) ∈ CentreExt.centreTriangle a b := ⟨le_rfl, hab.le, le_rfl⟩
    rw [image_centreTriangle hG hab hsub]
    exact CentreExt.uniqueDiffOn_centreTriangle
      (hG.strictMonoOn (hsub hab').1 (hsub hab').2 hab)

/-- Graph node C3X-GC (clause (ii); proof L.470–472): let `G` be an
increasing `C⁴` diffeomorphism of `I = [u₁, u₁+ℓ]` onto an interval `I'` with `G(u₁) = u₁` and
`c ≤ G′ ≤ c⁻¹`; let the barred domain be the closed centre triangle `Δ(a,b) ⊆ I × I` (`a < b`),
`D = (G × G)(Δ(a,b))`, and `φ(G u, G v) = φ̄(u,v)`. If `G‴` is Lipschitz on `I`, `φ ∈ C³(D)` and
`⟨φ⟩₃ < ∞ (ρ,t)`, `α ∈ (1/2,1)`), then `⟨φ̄⟩₃ < ∞`. -/
theorem c3xGC_clauseII {G Gi : ℝ → ℝ} {u₁ ℓ c : ℝ} {I' : Set ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc u₁ (u₁ + ℓ)) I')
    (_hG0 : G u₁ = u₁)
    (hc : ∀ x ∈ Icc u₁ (u₁ + ℓ), c ≤ derivWithin G (Icc u₁ (u₁ + ℓ)) x ∧
      derivWithin G (Icc u₁ (u₁ + ℓ)) x ≤ c⁻¹)
    {a b : ℝ} (hab : a < b) {D : Set (ℝ × ℝ)}
    (hsub : CentreExt.centreTriangle a b ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' CentreExt.centreTriangle a b)
    {φ φb : ℝ × ℝ → ℝ} (hφ : ∀ q ∈ CentreExt.centreTriangle a b, φ (G q.1, G q.2) = φb q)
    {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1)
    (hG3 : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc u₁ (u₁ + ℓ), ∀ y ∈ Icc u₁ (u₁ + ℓ),
      |iteratedDerivWithin 3 G (Icc u₁ (u₁ + ℓ)) x -
        iteratedDerivWithin 3 G (Icc u₁ (u₁ + ℓ)) y| ≤ L * |x - y|)
    (hφC3 : ContDiffOn ℝ (3 : ℕ) φ D)
    (hφ3 : Loc4b.c3xWeightedDerivativeSize 3 α (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT φ) < ⊤) :
    Loc4b.c3xWeightedDerivativeSize 3 α
      (CentreExt.rhoTDomain (CentreExt.centreTriangle a b)) (CentreExt.pullbackRhoT φb) < ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := centreTriangle_facts hG hab hsub
  exact c3xGC_clauseII_of_convex hα.le hα1.le hG hc h1 h2 h3 h4 (himg ▸ h5) hsub himg hφ hG3
    hφC3 hφ3

/-- Graph node C3X-GC (clause (iii); proof L.470–474): in the setting of
clause (i) on the closed centre triangle `Δ(a,b) ⊆ I × I` (`a < b`), with `β = α - 1/2`,
`α ∈ (1/2,1)`: if `[G⁗]_β < ∞` on `I`, `r ∈ C⁴(D)`, `Ω² ∈ C³(D)` with `Ω² > 0` (so that
`ω = log Ω²`), `[∂⁴r]_β < ∞` and `[∂³ω]_β < ∞`, then `[∂⁴r̄]_β < ∞` and `[∂³ω̄]_β < ∞`
(unweighted, as in Caveat F-6). -/
theorem c3xGC_clauseIII {G Gi : ℝ → ℝ} {u₁ ℓ c : ℝ} {I' : Set ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc u₁ (u₁ + ℓ)) I')
    (_hG0 : G u₁ = u₁)
    (hc : ∀ x ∈ Icc u₁ (u₁ + ℓ), c ≤ derivWithin G (Icc u₁ (u₁ + ℓ)) x ∧
      derivWithin G (Icc u₁ (u₁ + ℓ)) x ≤ c⁻¹)
    {a b : ℝ} (hab : a < b) {D : Set (ℝ × ℝ)}
    (hsub : CentreExt.centreTriangle a b ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' CentreExt.centreTriangle a b)
    {Ω2 r Ω2b rb : ℝ × ℝ → ℝ}
    (hr : ∀ q ∈ CentreExt.centreTriangle a b, r (G q.1, G q.2) = rb q)
    (hΩ : ∀ q ∈ CentreExt.centreTriangle a b, Ω2 (G q.1, G q.2) =
      Ω2b q / (derivWithin G (Icc u₁ (u₁ + ℓ)) q.1 * derivWithin G (Icc u₁ (u₁ + ℓ)) q.2))
    {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1)
    (hG4 : ZClass.holderSemi1 (α - 1 / 2) (Icc u₁ (u₁ + ℓ))
      (iteratedDerivWithin 4 G (Icc u₁ (u₁ + ℓ))) < ⊤)
    (hrC4 : ContDiffOn ℝ (4 : ℕ) r D) (hΩC3 : ContDiffOn ℝ (3 : ℕ) Ω2 D)
    (hΩpos : ∀ p ∈ D, 0 < Ω2 p)
    (hr4 : Loc4b.c3xHolderDerivativeSize 4 (α - 1 / 2) (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT r) < ⊤)
    (hω3 : Loc4b.c3xHolderDerivativeSize 3 (α - 1 / 2) (CentreExt.rhoTDomain D)
      (CentreExt.pullbackRhoT (fun p => Real.log (Ω2 p))) < ⊤) :
    Loc4b.c3xHolderDerivativeSize 4 (α - 1 / 2)
        (CentreExt.rhoTDomain (CentreExt.centreTriangle a b)) (CentreExt.pullbackRhoT rb) < ⊤ ∧
      Loc4b.c3xHolderDerivativeSize 3 (α - 1 / 2)
        (CentreExt.rhoTDomain (CentreExt.centreTriangle a b))
        (CentreExt.pullbackRhoT (fun p => Real.log (Ω2b p))) < ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := centreTriangle_facts hG hab hsub
  exact c3xGC_clauseIII_of_convex (by linarith) (by linarith) hG hc h1 h2 h3 h4 (himg ▸ h5)
    hsub himg hr hΩ hG4 hrC4 hΩC3 hΩpos hr4 hω3

end GC3
end CriticalCollapse
