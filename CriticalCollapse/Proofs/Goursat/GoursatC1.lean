module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.GoursatFixedPoint

@[expose] public section

/-!
# A fixed point of the Goursat map is a `C¹` solution

Graph node GT-10#bielecki-contraction ( GT-10 (i), L.326:
"A fixed point gives `X ∈ C¹` with `∂_u X = A` and `∂_v X = B`. This is the fundamental theorem
of calculus, applied twice"). For a continuous `Y = (X, A, B)` with continuous integrand
`F = G ∘ Y` and `Φ(Y) = Y` on `Q`:

* `X` is `C¹` on `Q`, with Fréchet derivative within `Q` equal to `(h, k) ↦ h A + k B`;
* `∂_u B = F` along `u`-slices and `∂_v A = F` along `v`-slices (the wave system in the
  `C¹` sense of GT-17 step 1, L.614);
* `X` takes the data: `X(u₀, v) = X^L(v)` and `X(u, v₀) = X^B(u)`.

The proof extends `X`, `A`, `B` from `Q` to `ℝ²` by the same integral formulas (data extended by
integrating their derivative composed with the projection onto the edge), shows that the extension
of `X` has continuous partial derivatives everywhere (Fubini for the `v`-derivative of the double
integral), and applies `hasStrictFDerivAt_uncurry_coprod`.
-/

namespace CriticalCollapse
namespace Goursat

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Projection of `ℝ` onto `uIcc a b`. -/
noncomputable def projI (a b x : ℝ) : ℝ := (projIcc (a ⊓ b) (a ⊔ b) inf_le_sup x : ℝ)

lemma projI_mem (a b x : ℝ) : projI a b x ∈ uIcc a b := (projIcc (a ⊓ b) (a ⊔ b) inf_le_sup x).2

lemma projI_of_mem {a b x : ℝ} (hx : x ∈ uIcc a b) : projI a b x = x := by
  unfold projI; rw [projIcc_of_mem _ hx]

lemma continuous_projI (a b : ℝ) : Continuous (projI a b) :=
  continuous_subtype_val.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma continuous_comp_projI {a b : ℝ} {g : ℝ → E} (hg : ContinuousOn g (uIcc a b)) :
    Continuous fun x => g (projI a b x) :=
  hg.comp_continuous (continuous_projI a b) (projI_mem a b)

/-- Extension of edge data `X_d` (with derivative `X_d'` on `uIcc a b`) to all of `ℝ`:
`x ↦ X_d(a) + ∫_a^x X_d'(π x')`. -/
noncomputable def dataExt (a b : ℝ) (Xd Xd' : ℝ → E) (x : ℝ) : E :=
  Xd a + ∫ y in a..x, Xd' (projI a b y)

lemma dataExt_hasDerivAt {a b : ℝ} {Xd Xd' : ℝ → E} (hc : ContinuousOn Xd' (uIcc a b)) (x : ℝ) :
    HasDerivAt (dataExt a b Xd Xd') (Xd' (projI a b x)) x := by
  unfold dataExt
  exact ((continuous_comp_projI hc).integral_hasStrictDerivAt a x).hasDerivAt.const_add _

lemma dataExt_eq {a b : ℝ} {Xd Xd' : ℝ → E}
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt Xd (Xd' x) (uIcc a b) x)
    (hc : ContinuousOn Xd' (uIcc a b)) {x : ℝ} (hx : x ∈ uIcc a b) :
    dataExt a b Xd Xd' x = Xd x := by
  unfold dataExt
  have hsub : uIcc a x ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc hx
  have hint : ∫ y in a..x, Xd' (projI a b y) = Xd x - Xd a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    · exact fun y hy => ((hd y (hsub hy)).continuousWithinAt).mono hsub
    · intro y hy
      have hyI : y ∈ Ioo (min a b) (max a b) := by
        rcases le_total a x with h | h
        · rw [min_eq_left h, max_eq_right h] at hy
          rw [uIcc_of_le h] at hsub
          have hb := hsub ⟨le_refl a, h⟩
          have hxb := hsub ⟨h, le_refl x⟩
          rcases le_total a b with h' | h'
          · rw [uIcc_of_le h'] at hxb
            rw [min_eq_left h', max_eq_right h']; exact ⟨hy.1, lt_of_lt_of_le hy.2 hxb.2⟩
          · rw [uIcc_of_ge h'] at hxb
            rw [min_eq_right h', max_eq_left h']; exact ⟨lt_of_le_of_lt hxb.1 (by
              linarith [hy.1, hxb.2]), by linarith [hy.2, hxb.2]⟩
        · rw [min_eq_right h, max_eq_left h] at hy
          rw [uIcc_of_ge h] at hsub
          have hxb := hsub ⟨le_refl x, h⟩
          rcases le_total a b with h' | h'
          · rw [uIcc_of_le h'] at hxb
            rw [min_eq_left h', max_eq_right h']
            exact ⟨by linarith [hy.1, hxb.1], by linarith [hy.2, hxb.2]⟩
          · rw [uIcc_of_ge h'] at hxb
            rw [min_eq_right h', max_eq_left h']
            exact ⟨by linarith [hy.1, hxb.1], hy.2⟩
      have hyab : y ∈ uIcc a b := Ioo_subset_Icc_self hyI
      have hnhds : uIcc a b ∈ nhds y := by
        rw [uIcc]
        exact Icc_mem_nhds hyI.1 hyI.2
      have := ((hd y hyab).hasDerivAt hnhds).hasDerivWithinAt (s := Ioi y)
      rwa [projI_of_mem hyab]
    · exact (continuous_comp_projI hc).intervalIntegrable _ _
  rw [hint]; abel

section solution

variable {u₀ u₁ v₀ v₁ D : ℝ} {XB XB' XL XL' : ℝ → E} {H : ℝ × ℝ → E}

/-- Global extension of the `X` component: `X^B_e(u) + X^L_e(v) - X^L(v₀) + ∬ H`. -/
noncomputable def solXg (u₀ u₁ v₀ v₁ : ℝ) (XB XB' XL XL' : ℝ → E) (H : ℝ × ℝ → E)
    (p : ℝ × ℝ) : E :=
  dataExt u₀ u₁ XB XB' p.1 + dataExt v₀ v₁ XL XL' p.2 - XL v₀ +
    ∫ x in u₀..p.1, ∫ y in v₀..p.2, H (x, y)

/-- Global extension of the `A` component: `(X^B)'(π u) + ∫_{v₀}^v H(u, ·)`. -/
noncomputable def solAg (u₀ u₁ v₀ : ℝ) (XB' : ℝ → E) (H : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  XB' (projI u₀ u₁ p.1) + ∫ y in v₀..p.2, H (p.1, y)

/-- Global extension of the `B` component: `(X^L)'(π v) + ∫_{u₀}^u H(·, v)`. -/
noncomputable def solBg (u₀ v₀ v₁ : ℝ) (XL' : ℝ → E) (H : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  XL' (projI v₀ v₁ p.2) + ∫ x in u₀..p.1, H (x, p.2)

omit [CompleteSpace E] in
lemma continuous_solAg (hc : ContinuousOn XB' (uIcc u₀ u₁)) (hH : Continuous H) :
    Continuous (solAg u₀ u₁ v₀ XB' H) := by
  unfold solAg
  exact ((continuous_comp_projI hc).comp continuous_fst).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p y => H (p.1, y)) (hH.comp (by fun_prop)) continuous_snd)

omit [CompleteSpace E] in
lemma continuous_solBg (hc : ContinuousOn XL' (uIcc v₀ v₁)) (hH : Continuous H) :
    Continuous (solBg u₀ v₀ v₁ XL' H) := by
  unfold solBg
  exact ((continuous_comp_projI hc).comp continuous_snd).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p x => H (x, p.2)) (hH.comp (by fun_prop)) continuous_fst)

lemma solXg_hasDerivAt_u (hcB : ContinuousOn XB' (uIcc u₀ u₁)) (hH : Continuous H) (u v : ℝ) :
    HasDerivAt (fun u => solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H (u, v)) (solAg u₀ u₁ v₀ XB' H (u, v))
      u := by
  unfold solXg solAg
  have hJ : Continuous fun x => ∫ y in v₀..v, H (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => H (x, y)) (hH.comp (by fun_prop)) _ _
  have h1 := dataExt_hasDerivAt (Xd := XB) hcB u
  have h2 := (hJ.integral_hasStrictDerivAt u₀ u).hasDerivAt
  exact ((h1.add_const (dataExt v₀ v₁ XL XL' v)).sub_const (XL v₀)).add h2

lemma solXg_hasDerivAt_v (hcL : ContinuousOn XL' (uIcc v₀ v₁)) (hH : Continuous H) (u v : ℝ) :
    HasDerivAt (fun v => solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H (u, v)) (solBg u₀ v₀ v₁ XL' H (u, v))
      v := by
  have hswap : ∀ v : ℝ, (∫ x in u₀..u, ∫ y in v₀..v, H (x, y)) =
      ∫ y in v₀..v, ∫ x in u₀..u, H (x, y) := by
    intro v
    apply intervalIntegral_intervalIntegral_swap
    have hK : IsCompact (uIcc u₀ u ×ˢ uIcc v₀ v) := isCompact_uIcc.prod isCompact_uIcc
    have := (hH.continuousOn (s := uIcc u₀ u ×ˢ uIcc v₀ v)).integrableOn_compact (μ := volume) hK
    exact this.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hK' : Continuous fun y => ∫ x in u₀..u, H (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => H (x, y)) (hH.comp (by fun_prop)) _ _
  have heq : (fun v => solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H (u, v)) = fun v =>
      dataExt u₀ u₁ XB XB' u + dataExt v₀ v₁ XL XL' v - XL v₀ +
        ∫ y in v₀..v, ∫ x in u₀..u, H (x, y) := by
    funext v; unfold solXg; rw [hswap v]
  rw [heq]
  unfold solBg
  have h1 := dataExt_hasDerivAt (Xd := XL) hcL v
  have h2 := (hK'.integral_hasStrictDerivAt v₀ v).hasDerivAt
  exact ((h1.const_add (dataExt u₀ u₁ XB XB' u)).sub_const (XL v₀)).add h2

/-- The derivative `(h, k) ↦ h A + k B`. -/
noncomputable def dUV (A B : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B

omit [CompleteSpace E] in
@[simp] lemma dUV_apply (A B : E) (h : ℝ × ℝ) : dUV A B h = h.1 • A + h.2 • B := by
  simp [dUV]

omit [CompleteSpace E] in
lemma dUV_apply_10 (A B : E) : dUV A B (1, 0) = A := by simp

omit [CompleteSpace E] in
lemma dUV_apply_01 (A B : E) : dUV A B (0, 1) = B := by simp

lemma solXg_hasFDerivAt (hcB : ContinuousOn XB' (uIcc u₀ u₁))
    (hcL : ContinuousOn XL' (uIcc v₀ v₁)) (hH : Continuous H) (p : ℝ × ℝ) :
    HasFDerivAt (solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H)
      (dUV (solAg u₀ u₁ v₀ XB' H p) (solBg u₀ v₀ v₁ XL' H p)) p := by
  have hA := continuous_solAg (v₀ := v₀) hcB hH
  have hB := continuous_solBg (u₀ := u₀) hcL hH
  let f : ℝ → ℝ → E := fun u v => solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H (u, v)
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] E := fun u v =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (solAg u₀ u₁ v₀ XB' H (u, v))
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] E := fun u v =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (solBg u₀ v₀ v₁ XL' H (u, v))
  have hf₁c : Continuous (Function.uncurry f₁) := by
    rw [continuous_clm_apply]
    intro y
    simp only [f₁, Function.uncurry, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    exact continuous_const.smul (hA.comp (by fun_prop))
  have hf₂c : Continuous (Function.uncurry f₂) := by
    rw [continuous_clm_apply]
    intro y
    simp only [f₂, Function.uncurry, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    exact continuous_const.smul (hB.comp (by fun_prop))
  have key := hasStrictFDerivAt_uncurry_coprod (u := p) (f := f) (f₁ := f₁) (f₂ := f₂)
    (Filter.Eventually.of_forall fun q => (solXg_hasDerivAt_u hcB hH q.1 q.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun q => (solXg_hasDerivAt_v hcL hH q.1 q.2).hasFDerivAt)
    hf₁c.continuousAt hf₂c.continuousAt
  have key' : HasStrictFDerivAt (solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H)
      ((Function.uncurry f₁ p).coprod (Function.uncurry f₂ p)) p := key
  convert key'.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun h => ?_
  simp [f₁, f₂, Function.uncurry, ContinuousLinearMap.coprod_apply]

lemma solXg_contDiff (hcB : ContinuousOn XB' (uIcc u₀ u₁))
    (hcL : ContinuousOn XL' (uIcc v₀ v₁)) (hH : Continuous H) :
    ContDiff ℝ 1 (solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun p => dUV (solAg u₀ u₁ v₀ XB' H p) (solBg u₀ v₀ v₁ XL' H p), ?_,
    solXg_hasFDerivAt hcB hcL hH⟩
  rw [continuous_clm_apply]
  intro y
  simp only [dUV_apply]
  exact (continuous_const.smul (continuous_solAg hcB hH)).add
    (continuous_const.smul (continuous_solBg hcL hH))

end solution

/-- **Identification of the fixed point** (GT-10 (i), L.326). Let `Y = (X, A, B)` be continuous
with `F = G ∘ Y` continuous and `Φ(Y) = Y` on `Q`. Then `X` is `C¹` on `Q` with derivative
`(h, k) ↦ h A + k B` within `Q` (so `∂_u X = A`, `∂_v X = B`), `∂_u B = F` along `u`-slices,
`∂_v A = F` along `v`-slices, and `X` takes the data on `L` and `B`, with tangential derivatives
`A = (X^B)'` on `B` and `B = (X^L)'` on `L`. -/
theorem goursat_C1_of_fixed {u₀ u₁ v₀ v₁ D : ℝ} {XB XB' XL XL' : ℝ → E} {G : E × E × E → E}
    (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D) {Y : ℝ × ℝ → E × E × E}
    (hH : Continuous fun p => G (Y p))
    (hfix : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, goursatMap u₀ v₀ XB XB' XL XL' G Y p = Y p) :
    ContDiffOn ℝ 1 (fun p => (Y p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasFDerivWithinAt (fun q => (Y q).1)
      (dUV (Y p).2.1 (Y p).2.2) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasDerivWithinAt (fun u => (Y (u, p.2)).2.2)
      (G (Y p)) (uIcc u₀ u₁) p.1) ∧
    (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, HasDerivWithinAt (fun v => (Y (p.1, v)).2.1)
      (G (Y p)) (uIcc v₀ v₁) p.2) ∧
    (∀ v ∈ uIcc v₀ v₁, (Y (u₀, v)).1 = XL v ∧ (Y (u₀, v)).2.2 = XL' v) ∧
    (∀ u ∈ uIcc u₀ u₁, (Y (u, v₀)).1 = XB u ∧ (Y (u, v₀)).2.1 = XB' u) := by
  set Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  set H := fun p => G (Y p)
  have hX : ∀ p ∈ Q, (Y p).1 = solXg u₀ u₁ v₀ v₁ XB XB' XL XL' H p := by
    intro p hp
    rw [← hfix p hp]
    simp only [goursatMap, solXg, H]
    rw [dataExt_eq hdat.derivB hdat.contB' hp.1, dataExt_eq hdat.derivL hdat.contL' hp.2]
  have hA : ∀ p ∈ Q, (Y p).2.1 = solAg u₀ u₁ v₀ XB' H p := by
    intro p hp
    rw [← hfix p hp]
    simp only [goursatMap, solAg, H, projI_of_mem hp.1]
  have hB : ∀ p ∈ Q, (Y p).2.2 = solBg u₀ v₀ v₁ XL' H p := by
    intro p hp
    rw [← hfix p hp]
    simp only [goursatMap, solBg, H, projI_of_mem hp.2]
  have hfd : ∀ p ∈ Q, HasFDerivWithinAt (fun q => (Y q).1) (dUV (Y p).2.1 (Y p).2.2) Q p := by
    intro p hp
    rw [hA p hp, hB p hp]
    exact (solXg_hasFDerivAt hdat.contB' hdat.contL' hH p).hasFDerivWithinAt.congr
      (fun q hq => hX q hq) (hX p hp)
  refine ⟨?_, hfd, ?_, ?_, ?_, ?_⟩
  · exact (solXg_contDiff (XB := XB) (XL := XL) hdat.contB' hdat.contL' hH).contDiffOn.congr
      (fun q hq => hX q hq)
  · intro p hp
    have h1 : HasDerivAt (fun u => solBg u₀ v₀ v₁ XL' H (u, p.2)) (H p) p.1 := by
      unfold solBg
      have hc : Continuous fun x => H (x, p.2) := hH.comp (by fun_prop)
      simpa using (hc.integral_hasStrictDerivAt u₀ p.1).hasDerivAt.const_add
        (XL' (projI v₀ v₁ p.2))
    exact h1.hasDerivWithinAt.congr (fun u hu => hB (u, p.2) ⟨hu, hp.2⟩) (hB p hp)
  · intro p hp
    have h1 : HasDerivAt (fun v => solAg u₀ u₁ v₀ XB' H (p.1, v)) (H p) p.2 := by
      unfold solAg
      have hc : Continuous fun y => H (p.1, y) := hH.comp (by fun_prop)
      simpa using (hc.integral_hasStrictDerivAt v₀ p.2).hasDerivAt.const_add
        (XB' (projI u₀ u₁ p.1))
    exact h1.hasDerivWithinAt.congr (fun v hv => hA (p.1, v) ⟨hp.1, hv⟩) (hA p hp)
  · intro v hv
    have hp : (u₀, v) ∈ Q := ⟨left_mem_uIcc, hv⟩
    constructor
    · rw [← hfix _ hp]
      simp only [goursatMap, intervalIntegral.integral_same, add_zero, hdat.corner]
      abel
    · rw [← hfix _ hp]
      simp only [goursatMap, intervalIntegral.integral_same, add_zero]
  · intro u hu
    have hp : (u, v₀) ∈ Q := ⟨hu, left_mem_uIcc⟩
    constructor
    · rw [← hfix _ hp]
      simp only [goursatMap, intervalIntegral.integral_same, intervalIntegral.integral_zero,
        add_zero, add_sub_cancel_right]
    · rw [← hfix _ hp]
      simp only [goursatMap, intervalIntegral.integral_same, add_zero]

end Goursat
end CriticalCollapse
