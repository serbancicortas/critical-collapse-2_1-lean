module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.GoursatEstimates

@[expose] public section

/-!
# Existence and uniqueness of the fixed point of the Goursat map (Banach)

Graph node GT-10#bielecki-contraction ( GT-10 (iii),
L.338-350; edge EXT:banach-fixed-point, L.346-350). The Bielecki-weighted sup norm on `Q` is
realised by conjugating `Φ` with the pointwise weight
`(X, A, B) ↦ (Θ X, e^{-L|v-v₀|} A, Θ B)`, which turns the weighted norm
`max(Θ sup|X|, sup e^{-L|v-v₀|}|A|, Θ sup|B|)` into the sup norm of `C(Q, E × E × E)`. The
ball `𝔅` becomes a closed subset, the conjugated map is a contraction with constant `1/2` on it,
and `ContractingWith.fixedPoint` gives the unique fixed point in the ball.
-/

namespace CriticalCollapse
namespace Goursat

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Norms on `E × E × E` -/

omit [NormedSpace ℝ E] in
lemma norm3_le {W : E × E × E} {c : ℝ} (h1 : ‖W.1‖ ≤ c) (h2 : ‖W.2.1‖ ≤ c)
    (h3 : ‖W.2.2‖ ≤ c) : ‖W‖ ≤ c :=
  norm_prod_le_iff.mpr ⟨h1, norm_prod_le_iff.mpr ⟨h2, h3⟩⟩

omit [NormedSpace ℝ E] in
lemma norm3_comps (W : E × E × E) : ‖W.1‖ ≤ ‖W‖ ∧ ‖W.2.1‖ ≤ ‖W‖ ∧ ‖W.2.2‖ ≤ ‖W‖ :=
  ⟨norm_fst_le W, (norm_fst_le W.2).trans (norm_snd_le W), (norm_snd_le W.2).trans (norm_snd_le W)⟩

/-! ### Projection onto the rectangle -/

/-- The nearest-point projection of `ℝ²` onto `Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁`. -/
noncomputable def projQ (u₀ u₁ v₀ v₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((projIcc (u₀ ⊓ u₁) (u₀ ⊔ u₁) inf_le_sup p.1 : ℝ),
   (projIcc (v₀ ⊓ v₁) (v₀ ⊔ v₁) inf_le_sup p.2 : ℝ))

lemma projQ_mem (u₀ u₁ v₀ v₁ : ℝ) (p : ℝ × ℝ) :
    projQ u₀ u₁ v₀ v₁ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ :=
  ⟨(projIcc (u₀ ⊓ u₁) (u₀ ⊔ u₁) inf_le_sup p.1).2, (projIcc (v₀ ⊓ v₁) (v₀ ⊔ v₁) inf_le_sup p.2).2⟩

lemma projQ_of_mem {u₀ u₁ v₀ v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :
    projQ u₀ u₁ v₀ v₁ p = p := by
  unfold projQ
  rw [projIcc_of_mem _ hp.1, projIcc_of_mem _ hp.2]

lemma continuous_projQ (u₀ u₁ v₀ v₁ : ℝ) : Continuous (projQ u₀ u₁ v₀ v₁) := by
  unfold projQ
  exact (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

lemma projQ_projQ (u₀ u₁ v₀ v₁ : ℝ) (p : ℝ × ℝ) :
    projQ u₀ u₁ v₀ v₁ (projQ u₀ u₁ v₀ v₁ p) = projQ u₀ u₁ v₀ v₁ p :=
  projQ_of_mem (projQ_mem u₀ u₁ v₀ v₁ p)

/-! ### The Bielecki weight -/

/-- The weight `(X, A, B) ↦ (Θ X, e^{-L|v-v₀|} A, Θ B)` at the point `q = (u, v)`. -/
noncomputable def bwt (L Θ v₀ : ℝ) (q : ℝ × ℝ) (W : E × E × E) : E × E × E :=
  (Θ • W.1, Real.exp (-(L * |q.2 - v₀|)) • W.2.1, Θ • W.2.2)

/-- The inverse weight. -/
noncomputable def bunwt (L Θ v₀ : ℝ) (q : ℝ × ℝ) (W : E × E × E) : E × E × E :=
  (Θ⁻¹ • W.1, Real.exp (L * |q.2 - v₀|) • W.2.1, Θ⁻¹ • W.2.2)

lemma bunwt_bwt {L Θ v₀ : ℝ} (hΘ : Θ ≠ 0) (q : ℝ × ℝ) (W : E × E × E) :
    bunwt L Θ v₀ q (bwt L Θ v₀ q W) = W := by
  obtain ⟨X, A, B⟩ := W
  simp only [bunwt, bwt, smul_smul, inv_mul_cancel₀ hΘ, one_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero]

lemma bwt_bunwt {L Θ v₀ : ℝ} (hΘ : Θ ≠ 0) (q : ℝ × ℝ) (W : E × E × E) :
    bwt L Θ v₀ q (bunwt L Θ v₀ q W) = W := by
  obtain ⟨X, A, B⟩ := W
  simp only [bunwt, bwt, smul_smul, mul_inv_cancel₀ hΘ, one_smul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]

lemma continuous_bwt (L Θ v₀ : ℝ) :
    Continuous fun x : (ℝ × ℝ) × (E × E × E) => bwt L Θ v₀ x.1 x.2 := by
  unfold bwt; fun_prop

lemma continuous_bunwt (L Θ v₀ : ℝ) :
    Continuous fun x : (ℝ × ℝ) × (E × E × E) => bunwt L Θ v₀ x.1 x.2 := by
  unfold bunwt; fun_prop

/-- The unweighted function on `ℝ²` attached to a weighted function on `Q`, extended to `ℝ²`
through the projection onto `Q`. -/
noncomputable def toY (u₀ u₁ v₀ v₁ L Θ : ℝ) (Z : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ → E × E × E)
    (p : ℝ × ℝ) : E × E × E :=
  bunwt L Θ v₀ (projQ u₀ u₁ v₀ v₁ p) (Z ⟨projQ u₀ u₁ v₀ v₁ p, projQ_mem u₀ u₁ v₀ v₁ p⟩)

lemma toY_of_mem {u₀ u₁ v₀ v₁ L Θ : ℝ} (Z : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ → E × E × E) {p : ℝ × ℝ}
    (hp : p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) : toY u₀ u₁ v₀ v₁ L Θ Z p = bunwt L Θ v₀ p (Z ⟨p, hp⟩) := by
  unfold toY
  have := projQ_of_mem hp
  congr 2
  exact Subtype.ext this

lemma toY_projQ {u₀ u₁ v₀ v₁ L Θ : ℝ} (Z : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ → E × E × E) (p : ℝ × ℝ) :
    toY u₀ u₁ v₀ v₁ L Θ Z (projQ u₀ u₁ v₀ v₁ p) = toY u₀ u₁ v₀ v₁ L Θ Z p := by
  simp only [toY, projQ_projQ]

lemma continuous_toY {u₀ u₁ v₀ v₁ L Θ : ℝ} {Z : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ → E × E × E}
    (hZ : Continuous Z) : Continuous (toY u₀ u₁ v₀ v₁ L Θ Z) := by
  unfold toY
  have hp := continuous_projQ u₀ u₁ v₀ v₁
  have h2 : Continuous fun p : ℝ × ℝ =>
      Z ⟨projQ u₀ u₁ v₀ v₁ p, projQ_mem u₀ u₁ v₀ v₁ p⟩ :=
    hZ.comp (hp.subtype_mk _)
  exact (continuous_bunwt L Θ v₀).comp (hp.prodMk h2)

/-! ### Continuity and locality of the Goursat map -/

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- `Φ(Y)` is continuous on `Q` when the integrand `G ∘ Y` is continuous and the data are
`C¹` on the edges. -/
lemma goursatMap_continuousOn {u₀ u₁ v₀ v₁ D : ℝ} {XB XB' XL XL' : ℝ → E}
    {G : E × E × E → E} (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    {Y : ℝ × ℝ → E × E × E} (hH : Continuous fun p => G (Y p)) :
    ContinuousOn (goursatMap u₀ v₀ XB XB' XL XL' G Y) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  have hXB : ContinuousOn XB (uIcc u₀ u₁) := fun u hu => (hdat.derivB u hu).continuousWithinAt
  have hXL : ContinuousOn XL (uIcc v₀ v₁) := fun v hv => (hdat.derivL v hv).continuousWithinAt
  have m1 : MapsTo Prod.fst (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) (uIcc u₀ u₁) := fun p hp => hp.1
  have m2 : MapsTo Prod.snd (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) (uIcc v₀ v₁) := fun p hp => hp.2
  have hinner : Continuous fun z : (ℝ × ℝ) × ℝ => ∫ y in v₀..z.1.2, G (Y (z.2, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (z : (ℝ × ℝ) × ℝ) (y : ℝ) => G (Y (z.2, y))) (hH.comp (by fun_prop)) (by fun_prop)
  have hdouble : Continuous fun p : ℝ × ℝ => ∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p x => ∫ y in v₀..p.2, G (Y (x, y))) hinner continuous_fst
  have hA : Continuous fun p : ℝ × ℝ => ∫ y in v₀..p.2, G (Y (p.1, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p y => G (Y (p.1, y))) (hH.comp (by fun_prop)) continuous_snd
  have hB : Continuous fun p : ℝ × ℝ => ∫ x in u₀..p.1, G (Y (x, p.2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p x => G (Y (x, p.2))) (hH.comp (by fun_prop)) continuous_fst
  unfold goursatMap
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
  · exact (((hXB.comp continuousOn_fst m1).add (hXL.comp continuousOn_snd m2)).sub
      continuousOn_const).add hdouble.continuousOn
  · exact (hdat.contB'.comp continuousOn_fst m1).add hA.continuousOn
  · exact (hdat.contL'.comp continuousOn_snd m2).add hB.continuousOn

omit [CompleteSpace E] in
/-- `Φ(Y)` on `Q` depends only on the values of `Y` on `Q`. -/
lemma goursatMap_congr {u₀ u₁ v₀ v₁ : ℝ} {XB XB' XL XL' : ℝ → E} {G : E × E × E → E}
    {Y Y' : ℝ × ℝ → E × E × E} (h : ∀ q ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, Y q = Y' q) {p : ℝ × ℝ}
    (hp : p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :
    goursatMap u₀ v₀ XB XB' XL XL' G Y p = goursatMap u₀ v₀ XB XB' XL XL' G Y' p := by
  have hsub : ∀ x ∈ uIcc u₀ p.1, ∀ y ∈ uIcc v₀ p.2, (x, y) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ :=
    fun x hx y hy => ⟨mem_uIcc_of_mem_uIcc_left hp.1 hx, mem_uIcc_of_mem_uIcc_left hp.2 hy⟩
  unfold goursatMap
  have e1 : (∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y (x, y))) =
      ∫ x in u₀..p.1, ∫ y in v₀..p.2, G (Y' (x, y)) :=
    intervalIntegral.integral_congr fun x hx => intervalIntegral.integral_congr fun y hy => by
      simp only [h (x, y) (hsub x hx y hy)]
  have e2 : (∫ y in v₀..p.2, G (Y (p.1, y))) = ∫ y in v₀..p.2, G (Y' (p.1, y)) :=
    intervalIntegral.integral_congr fun y hy => by
      simp only [h (p.1, y) (hsub p.1 right_mem_uIcc y hy)]
  have e3 : (∫ x in u₀..p.1, G (Y (x, p.2))) = ∫ x in u₀..p.1, G (Y' (x, p.2)) :=
    intervalIntegral.integral_congr fun x hx => by
      simp only [h (x, p.2) (hsub x hx p.2 right_mem_uIcc)]
  rw [e1, e2, e3]

/-! ### The fixed point -/

/-- **Existence and uniqueness of the fixed point of `Φ` in the ball** (GT-10 (iii), Banach).
For `|u₁ - u₀| ≤ a_*(η, K, D, b)` there is a continuous `Y = (X, A, B)` in the ball `𝔅` with
`Φ(Y) = Y` on `Q`; any `Y'` continuous on `Q`, in `𝔅` and fixed by `Φ` on `Q` agrees with `Y`
on `Q`. -/
theorem goursat_fixedPoint {u₀ u₁ v₀ v₁ η K D bb : ℝ} {XB XB' XL XL' : ℝ → E}
    {G : E × E × E → E} (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    (hG : GoursatStructure v₀ v₁ XL XL' η K G) (hη : 0 ≤ η) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hbb : |v₁ - v₀| ≤ bb) (ha : |u₁ - u₀| ≤ aStarCore η K D bb) :
    ∃ Y : ℝ × ℝ → E × E × E, Continuous Y ∧
      (∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' η t (Y p)) ∧
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb) Y ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, goursatMap u₀ v₀ XB XB' XL XL' G Y p = Y p) ∧
      ∀ Y' : ℝ × ℝ → E × E × E, ContinuousOn Y' (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) →
        InGoursatBall u₀ u₁ v₀ v₁ XL XL' η (gL K) (gM K D bb) Y' →
        (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, goursatMap u₀ v₀ XB XB' XL XL' G Y' p = Y' p) →
        ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, Y' p = Y p := by
  have hb0 : 0 ≤ bb := (abs_nonneg _).trans hbb
  set Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hQ_def
  set L := gL K
  set M := gM K D bb
  set Θ := gTheta K D bb
  have hT : 0 < Θ := gTheta_pos hK hD hb0
  have hΘ : Θ ≠ 0 := hT.ne'
  have : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_uIcc.prod isCompact_uIcc)
  -- the closed ball in weighted coordinates
  let S : Set C(Q, E × E × E) :=
    {Z | InGoursatBall u₀ u₁ v₀ v₁ XL XL' η L M (toY u₀ u₁ v₀ v₁ L Θ Z)}
  have hS_closed : IsClosed S := by
    have : S = ⋂ p ∈ Q, {Z : C(Q, E × E × E) |
        XBCond XL XL' η p.2 (toY u₀ u₁ v₀ v₁ L Θ Z p) ∧
        Real.exp (-(L * |p.2 - v₀|)) * ‖(toY u₀ u₁ v₀ v₁ L Θ Z p).2.1‖ ≤ M} := by
      ext Z
      simp only [S, InGoursatBall, Set.mem_iInter, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [this]
    refine isClosed_biInter fun p _ => ?_
    have hc : Continuous fun Z : C(Q, E × E × E) => toY u₀ u₁ v₀ v₁ L Θ Z p := by
      unfold toY
      exact (continuous_bunwt L Θ v₀).comp (continuous_const.prodMk
        (continuous_eval_const _))
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_le (f := fun Z : C(Q, E × E × E) => ‖(toY u₀ u₁ v₀ v₁ L Θ Z p).1 - XL p.2‖)
        (hc.fst.sub continuous_const).norm continuous_const
    · exact isClosed_le
        (f := fun Z : C(Q, E × E × E) => ‖(toY u₀ u₁ v₀ v₁ L Θ Z p).2.2 - XL' p.2‖)
        (hc.snd.snd.sub continuous_const).norm continuous_const
    · exact isClosed_le (f := fun Z : C(Q, E × E × E) =>
          Real.exp (-(L * |p.2 - v₀|)) * ‖(toY u₀ u₁ v₀ v₁ L Θ Z p).2.1‖)
        (continuous_const.mul hc.snd.fst.norm) continuous_const
  -- every value of `toY Z` for `Z ∈ S` lies in the `(X, B)` part of the ball
  have hrangeS : ∀ Z ∈ S, ∀ p, ∃ t ∈ uIcc v₀ v₁, XBCond XL XL' η t (toY u₀ u₁ v₀ v₁ L Θ Z p) := by
    intro Z hZ p
    refine ⟨(projQ u₀ u₁ v₀ v₁ p).2, (projQ_mem u₀ u₁ v₀ v₁ p).2, ?_⟩
    have := (hZ (projQ u₀ u₁ v₀ v₁ p) (projQ_mem u₀ u₁ v₀ v₁ p)).1
    rwa [toY_projQ] at this
  -- the conjugated map
  have hcontΨ : ∀ Z ∈ S, Continuous fun q : Q =>
      bwt L Θ v₀ q.1 (goursatMap u₀ v₀ XB XB' XL XL' G (toY u₀ u₁ v₀ v₁ L Θ Z) q.1) := by
    intro Z hZ
    have hH := continuous_comp_of_range hG (continuous_toY Z.continuous) (hrangeS Z hZ)
    have h1 := goursatMap_continuousOn hdat hH
    have h2 : Continuous fun q : Q =>
        goursatMap u₀ v₀ XB XB' XL XL' G (toY u₀ u₁ v₀ v₁ L Θ Z) q.1 :=
      h1.domRestrict
    exact (continuous_bwt L Θ v₀).comp (continuous_subtype_val.prodMk h2)
  let Ψ0 : S → C(Q, E × E × E) := fun Z =>
    ⟨fun q => bwt L Θ v₀ q.1 (goursatMap u₀ v₀ XB XB' XL XL' G (toY u₀ u₁ v₀ v₁ L Θ Z) q.1),
      hcontΨ Z.1 Z.2⟩
  have hΨ0_toY : ∀ (Z : S) p, p ∈ Q → toY u₀ u₁ v₀ v₁ L Θ (Ψ0 Z) p =
      goursatMap u₀ v₀ XB XB' XL XL' G (toY u₀ u₁ v₀ v₁ L Θ Z) p := by
    intro Z p hp
    rw [toY_of_mem _ hp]
    exact bunwt_bwt hΘ p _
  have hΨS : ∀ Z : S, Ψ0 Z ∈ S := by
    intro Z p hp
    rw [hΨ0_toY Z p hp]
    exact goursatMap_inBall hdat hG hK hD hbb ha Z.2 p hp
  let Ψ : S → S := fun Z => ⟨Ψ0 Z, hΨS Z⟩
  -- contraction
  have hlip : ∀ Z₁ Z₂ : S, dist (Ψ Z₁) (Ψ Z₂) ≤ (2⁻¹ : NNReal) * dist Z₁ Z₂ := by
    intro Z₁ Z₂
    set ν := dist Z₁ Z₂
    set Y₁ := toY u₀ u₁ v₀ v₁ L Θ (Z₁.1 : Q → E × E × E)
    set Y₂ := toY u₀ u₁ v₀ v₁ L Θ (Z₂.1 : Q → E × E × E)
    have hν : 0 ≤ ν := dist_nonneg
    have hdiff : ∀ p ∈ Q,
        Θ * ‖(Y₁ p).1 - (Y₂ p).1‖ ≤ ν ∧
        Real.exp (-(L * |p.2 - v₀|)) * ‖(Y₁ p).2.1 - (Y₂ p).2.1‖ ≤ ν ∧
        Θ * ‖(Y₁ p).2.2 - (Y₂ p).2.2‖ ≤ ν := by
      intro p hp
      have hd : ‖(Z₁.1 ⟨p, hp⟩) - (Z₂.1 ⟨p, hp⟩)‖ ≤ ν := by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist (f := Z₁.1) (g := Z₂.1) ⟨p, hp⟩).trans
          (le_of_eq rfl)
      obtain ⟨c1, c2, c3⟩ := norm3_comps (Z₁.1 ⟨p, hp⟩ - Z₂.1 ⟨p, hp⟩)
      simp only [Y₁, Y₂]
      rw [toY_of_mem _ hp, toY_of_mem _ hp]
      simp only [bunwt, Prod.fst_sub, Prod.snd_sub] at c1 c2 c3 ⊢
      rw [← smul_sub, ← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hT,
        abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-(L * |p.2 - v₀|)) * Real.exp (L * |p.2 - v₀|) = 1 := by
        rw [← Real.exp_add]; simp
      refine ⟨?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_inv_cancel₀ hΘ, one_mul]; exact c1.trans hd
      · rw [← mul_assoc, he, one_mul]; exact c2.trans hd
      · rw [← mul_assoc, mul_inv_cancel₀ hΘ, one_mul]; exact c3.trans hd
    have hcon := goursatMap_contract hG hK hD hbb ha (continuous_toY Z₁.1.continuous)
      (continuous_toY Z₂.1.continuous) (hrangeS Z₁.1 Z₁.2) (hrangeS Z₂.1 Z₂.2) Z₁.2 Z₂.2 hν
      hdiff (XB := XB) (XB' := XB')
    have : dist (Ψ0 Z₁) (Ψ0 Z₂) ≤ ν / 2 := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro q
      obtain ⟨d1, d2, d3⟩ := hcon q.1 q.2
      rw [dist_eq_norm]
      simp only [Ψ0, ContinuousMap.coe_mk]
      apply norm3_le
      · simp only [bwt, Prod.fst_sub]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hT]; exact d1
      · simp only [bwt, Prod.fst_sub, Prod.snd_sub]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact d2
      · simp only [bwt, Prod.snd_sub]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hT]; exact d3
    calc dist (Ψ Z₁) (Ψ Z₂) = dist (Ψ0 Z₁) (Ψ0 Z₂) := rfl
      _ ≤ ν / 2 := this
      _ = (2⁻¹ : NNReal) * ν := by push_cast; ring
  have hΨc : ContractingWith (2⁻¹ : NNReal) Ψ :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul hlip⟩
  have : CompleteSpace S := @IsClosed.completeSpace_coe _ _ _ S hS_closed
  -- a point of the ball: `(X^L(v), 0, (X^L)'(v))`
  have hXL : ContinuousOn XL (uIcc v₀ v₁) := fun v hv => (hdat.derivL v hv).continuousWithinAt
  have hZ0c : Continuous fun q : Q => bwt L Θ v₀ q.1 (XL q.1.2, (0 : E), XL' q.1.2) := by
    have h1 : Continuous fun q : Q => XL q.1.2 :=
      hXL.domRestrict.comp
        (f := fun q : Q => (⟨q.1.2, q.2.2⟩ : uIcc v₀ v₁)) (by fun_prop)
    have h2 : Continuous fun q : Q => XL' q.1.2 :=
      hdat.contL'.domRestrict.comp
        (f := fun q : Q => (⟨q.1.2, q.2.2⟩ : uIcc v₀ v₁)) (by fun_prop)
    exact (continuous_bwt L Θ v₀).comp (continuous_subtype_val.prodMk
      (h1.prodMk (continuous_const.prodMk h2)))
  have hZ0S : (⟨_, hZ0c⟩ : C(Q, E × E × E)) ∈ S := by
    intro p hp
    rw [toY_of_mem _ hp]
    simp only [ContinuousMap.coe_mk]
    rw [bunwt_bwt hΘ]
    refine ⟨⟨by simp [hη], by simp [hη]⟩, ?_⟩
    simp only [norm_zero, mul_zero]
    exact (gM_pos hK hD hb0).le
  have : Nonempty S := ⟨⟨_, hZ0S⟩⟩
  set Zs := ContractingWith.fixedPoint Ψ hΨc with hZs
  have hfix : Ψ Zs = Zs := ContractingWith.fixedPoint_isFixedPt hΨc
  refine ⟨toY u₀ u₁ v₀ v₁ L Θ Zs.1, continuous_toY Zs.1.continuous, hrangeS Zs.1 Zs.2, Zs.2,
    ?_, ?_⟩
  · -- fixed point property on `Q`
    intro p hp
    rw [← hΨ0_toY Zs p hp]
    have : Ψ0 Zs = Zs.1 := congrArg Subtype.val hfix
    rw [this]
  · -- uniqueness in the ball
    intro Y' hY'c hY'b hY'f p hp
    have hc' : Continuous fun q : Q => bwt L Θ v₀ q.1 (Y' q.1) :=
      (continuous_bwt L Θ v₀).comp (continuous_subtype_val.prodMk
        hY'c.domRestrict)
    set Z' : C(Q, E × E × E) := ⟨_, hc'⟩
    have hZ'Y : ∀ q ∈ Q, toY u₀ u₁ v₀ v₁ L Θ Z' q = Y' q := by
      intro q hq
      rw [toY_of_mem _ hq]
      exact bunwt_bwt hΘ q _
    have hZ'S : Z' ∈ S := by
      intro q hq
      rw [hZ'Y q hq]
      exact hY'b q hq
    have hZ'fix : Function.IsFixedPt Ψ ⟨Z', hZ'S⟩ := by
      apply Subtype.ext
      ext1 q
      change bwt L Θ v₀ q.1 (goursatMap u₀ v₀ XB XB' XL XL' G (toY u₀ u₁ v₀ v₁ L Θ Z') q.1) =
        bwt L Θ v₀ q.1 (Y' q.1)
      rw [goursatMap_congr hZ'Y q.2, hY'f q.1 q.2]
    have heq := ContractingWith.fixedPoint_unique hΨc hZ'fix
    rw [← hZ'Y p hp, show Z' = Zs.1 from congrArg Subtype.val heq]

end Goursat
end CriticalCollapse
