module

public import CriticalCollapse.Proofs.Bnc238.Shift

/-!
# BNC09-00#corrector: `‖X_h − X‖ ≤ C₂ ‖F‖_{C³} |h|` (GT-CT-14 step 7)

The remainder bound of the corrector (L.121) reads
`‖R_h‖ ≤ C₃‖X_h − X‖²/h ≤ C₃C₂²‖F‖²_{C³}|h|`; its second inequality uses
`‖X_h − X‖ ≤ C₂ ‖F_h − F‖_{C²} ≤ C₂ ‖F‖_{C³} |h|` on `Δ_{I′}`, from the GT-CT-14 Lipschitz
dependence on the datum (step 7, `GtCt14e.gtCt14`, constant `lipschitz14Constant M = C₂(M)`) and
`X_h = Σ(F_h)`, `X = Σ(F)` on `Δ_{I′}` (`classUJ_tripleShift`, `classUJ_restrict`, GT-CT-14
uniqueness). The norm is the landed step-5 norm `topTripleDistance` (sum of the exact top-order
seminorms of the three components).
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14

/-- `‖F‖_{C³(I)}`, `I = [t₀, t₀+δ]` (norm convention):
the maximum over `j ≤ 3` of `sup_I |F^{(j)}|` (within-`I` derivatives), as a real number. -/
noncomputable def fC3Norm (t₀ δ : ℝ) (F : ℝ → ℝ) : ℝ := (Flat.flatIntervalCmNorm t₀ δ 3 F).toReal

theorem abs_iteratedDerivWithin_le_fC3Norm {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {j : ℕ} (hj : j ≤ 3) {x : ℝ}
    (hx : x ∈ Icc t₀ (t₀ + δ)) :
    |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x| ≤ fC3Norm t₀ δ F := by
  have hne : Flat.flatIntervalCmNorm t₀ δ 3 F ≠ ⊤ := by
    unfold Flat.flatIntervalCmNorm
    have h : ∀ j : Fin (3 + 1), Flat.flatIntervalOrderSemi t₀ δ j.1 F ≠ ⊤ := fun j =>
      Flat.flACm3_intervalOrderSemi_ne_top j.1 hδ
        (hF.of_le (by exact_mod_cast (by omega : j.1 ≤ 3)))
    refine ne_top_of_le_ne_top
      (b := ∑ j : Fin (3 + 1), Flat.flatIntervalOrderSemi t₀ δ j.1 F) ?_ ?_
    · exact ENNReal.sum_ne_top.2 (fun j _ => h j)
    · exact iSup_le fun j => Finset.single_le_sum
        (f := fun j : Fin (3 + 1) => Flat.flatIntervalOrderSemi t₀ δ j.1 F) (fun _ _ => zero_le)
        (Finset.mem_univ j)
  have h1 : ENNReal.ofReal |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x| ≤
      Flat.flatIntervalCmNorm t₀ δ 3 F :=
    le_iSup_of_le (⟨j, by omega⟩ : Fin (3 + 1)) (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 h1

/-- Iterated within-derivatives from a derivative chain. -/
theorem iteratedDerivWithin_eqOn_of_chain {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {G : ℝ → ℝ}
    (g : ℕ → ℝ → ℝ) {n : ℕ} (h0 : EqOn G (g 0) s)
    (hd : ∀ k < n, ∀ x ∈ s, HasDerivWithinAt (g k) (g (k + 1) x) s x) :
    ∀ k ≤ n, EqOn (iteratedDerivWithin k G s) (g k) s := by
  intro k hk
  induction k with
  | zero => intro x hx; simpa using h0 hx
  | succ k ih =>
      intro x hx
      have ih' := ih (by omega)
      rw [iteratedDerivWithin_succ, derivWithin_congr ih' (ih' hx)]
      exact (hd k (by omega) x hx).derivWithin (hs x hx)

section OneDim

variable {t₀ δ : ℝ} {F : ℝ → ℝ}

/-- Within-`I₁` derivatives of a translate `F(·+c)` are the translated within-`I` derivatives. -/
theorem iteratedDerivWithin_translate (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    {c t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsubc : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + c ∈ Icc t₀ (t₀ + δ)) :
    ∀ k ≤ 3, EqOn (iteratedDerivWithin k (fun s => F (s + c)) (Icc t₁ (t₁ + δ₁)))
      (fun x => iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) (x + c)) (Icc t₁ (t₁ + δ₁)) := by
  refine iteratedDerivWithin_eqOn_of_chain (uniqueDiffOn_Icc (by linarith))
    (fun k x => iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) (x + c)) (fun x _ => by simp) ?_
  intro k hk x hx
  have h1 := hasDerivWithinAt_iteratedDerivWithin hδ hF hk (hsubc x hx)
  have hsh : HasDerivWithinAt (fun y : ℝ => y + c) 1 (Icc t₁ (t₁ + δ₁)) x :=
    ((hasDerivAt_id x).add_const c).hasDerivWithinAt
  have := h1.comp x hsh (fun y hy => hsubc y hy)
  simpa [Function.comp_def] using this

/-- Within-`I₁` derivatives of `F_h − F` of order `≤ 2`. -/
theorem iteratedDerivWithin_dataDiff (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    ∀ k ≤ 2, EqOn (iteratedDerivWithin k (fun s => F (s + h) - F s) (Icc t₁ (t₁ + δ₁)))
      (fun x => iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) (x + h) -
        iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) x) (Icc t₁ (t₁ + δ₁)) := by
  refine iteratedDerivWithin_eqOn_of_chain (uniqueDiffOn_Icc (by linarith))
    (fun k x => iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) (x + h) -
      iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) x) (fun x _ => by simp) ?_
  intro k hk x hx
  have h1 := hasDerivWithinAt_iteratedDerivWithin hδ hF (k := k) (by omega) (hsubh x hx)
  have h2 := hasDerivWithinAt_iteratedDerivWithin hδ hF (k := k) (by omega) (hsub hx)
  have hsh : HasDerivWithinAt (fun y : ℝ => y + h) 1 (Icc t₁ (t₁ + δ₁)) x :=
    ((hasDerivAt_id x).add_const h).hasDerivWithinAt
  have := (h1.comp x hsh (fun y hy => hsubh y hy)).sub (h2.mono hsub)
  simp only [mul_one] at this
  convert this using 1
  funext y
  simp [Function.comp_def]

/-- `‖F(·+c)‖_{C²(I₁)} ≤ ‖F‖_{C²(I)}` when `I₁ + c ⊆ I`. -/
theorem fC2Norm_translate_le (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    {c t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsubc : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + c ∈ Icc t₀ (t₀ + δ)) :
    fC2Norm t₁ δ₁ (fun s => F (s + c)) ≤ fC2Norm t₀ δ F := by
  apply fC2Norm_le_of_pointwise (fC2Norm_nonneg _ _ _)
  intro j hj x hx
  rw [iteratedDerivWithin_translate hδ hF hδ₁ hsubc j (by omega) hx]
  exact abs_iteratedDerivWithin_le_fC2Norm hδ (hF.of_le (by norm_num)) hj (hsubc x hx)

/-- `‖F_h − F‖_{C²(I₁)} ≤ |h| ‖F‖_{C³(I)}` when `I₁, I₁ + h ⊆ I` (mean value theorem). -/
theorem fC2Norm_dataDiff_le (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    fC2Norm t₁ δ₁ (fun s => F (s + h) - F s) ≤ |h| * fC3Norm t₀ δ F := by
  set I := Icc t₀ (t₀ + δ)
  have hC : 0 ≤ fC3Norm t₀ δ F := ENNReal.toReal_nonneg
  apply fC2Norm_le_of_pointwise (mul_nonneg (abs_nonneg h) hC)
  intro j hj x hx
  rw [iteratedDerivWithin_dataDiff hδ hF hδ₁ hsub hsubh j hj hx]
  have hxI := hsub hx
  have hxhI := hsubh x hx
  have hseg : uIcc x (x + h) ⊆ I := uIcc_subset_Icc hxI hxhI
  have hder : ∀ y ∈ uIcc x (x + h), HasDerivWithinAt (iteratedDerivWithin j F I)
      (iteratedDerivWithin (j + 1) F I y) (uIcc x (x + h)) y := fun y hy =>
    (hasDerivWithinAt_iteratedDerivWithin hδ hF (by omega) (hseg hy)).mono hseg
  have hmvt := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun y hy => by
      simpa [Real.norm_eq_abs] using
        abs_iteratedDerivWithin_le_fC3Norm hδ hF (j := j + 1) (by omega) (hseg hy))
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  rw [mul_comm]
  exact hmvt

end OneDim

/-- The exact-order field norm only depends on the values on the domain. -/
theorem fieldOrderNorm_congr {k : ℕ} {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    Inv.fieldOrderNorm k D f = Inv.fieldOrderNorm k D g := by
  have key : ∀ p ∈ D, ∀ d, Inv.fieldPartial k D f p d = Inv.fieldPartial k D g p d := by
    intro p hp d
    simp only [Inv.fieldPartial]
    rw [iteratedFDerivWithin_congr h hp]
  unfold Inv.fieldOrderNorm
  congr 1
  ext z
  constructor
  · rintro ⟨d, p, hp, rfl⟩; exact ⟨d, p, hp, by rw [key p hp d]⟩
  · rintro ⟨d, p, hp, rfl⟩; exact ⟨d, p, hp, by rw [key p hp d]⟩

/-- `topTripleDistance` only depends on the values on the domain. -/
theorem topTripleDistance_congr {D : Set (ℝ × ℝ)} {X X' Y Y' : Triple}
    (hX : EqOn X.1 X'.1 D ∧ EqOn X.2.1 X'.2.1 D ∧ EqOn X.2.2 X'.2.2 D)
    (hY : EqOn Y.1 Y'.1 D ∧ EqOn Y.2.1 Y'.2.1 D ∧ EqOn Y.2.2 Y'.2.2 D) :
    topTripleDistance D X Y = topTripleDistance D X' Y' := by
  unfold topTripleDistance
  have e1 : Inv.fieldOrderNorm 3 D (fun q => X.1 q - Y.1 q) =
      Inv.fieldOrderNorm 3 D (fun q => X'.1 q - Y'.1 q) :=
    fieldOrderNorm_congr (fun q hq => by simp only [hX.1 hq, hY.1 hq])
  have e2 : Inv.fieldOrderNorm 2 D (fun q => X.2.1 q - Y.2.1 q) =
      Inv.fieldOrderNorm 2 D (fun q => X'.2.1 q - Y'.2.1 q) :=
    fieldOrderNorm_congr (fun q hq => by simp only [hX.2.1 hq, hY.2.1 hq])
  have e3 : Inv.fieldOrderNorm 2 D (fun q => X.2.2 q - Y.2.2 q) =
      Inv.fieldOrderNorm 2 D (fun q => X'.2.2 q - Y'.2.2 q) :=
    fieldOrderNorm_congr (fun q hq => by simp only [hX.2.2 hq, hY.2.2 hq])
  rw [e1, e2, e3]

/-- Graph node BNC09-00#corrector (the factor `‖X_h − X‖ ≤ C₂‖F‖_{C³}|h|` of
the remainder bound, by GT-CT-14 step 7): let `Λ < 0`, `0 < δ ≤ δ₁₄(M)`,
`F ∈ C³(I)` with `4(1+|Λ|+‖F‖²_{C²}) ≤ M`, and `X` the GT-CT-14 solution with trace `F` on `Δ_I`
(a member of `classUJ Λ F t₀ δ`). Then for every `I₁ ⊆ I` with `I₁ + h ⊆ I` (e.g. `I′`), on
`Δ_{I₁}`: `‖X_h − X‖ ≤ C₂(M) ‖F_h − F‖_{C²(I₁)} ≤ C₂(M) |h| ‖F‖_{C³(I)}`, with
`C₂(M) = lipschitz14Constant M` and the step-5 norm `topTripleDistance`. -/
theorem bnc0900Corrector_shiftLipschitz {Λ : ℝ} (hΛ : Λ < 0) {M : ℝ}
    {t₀ δ : ℝ} (hδ : 0 < δ) (hδ14 : δ ≤ delta14 M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    topTripleDistance (deltaJ t₁ δ₁) (tripleShift h X) X ≤
        lipschitz14Constant M * fC2Norm t₁ δ₁ (fun s => F (s + h) - F s) ∧
      topTripleDistance (deltaJ t₁ δ₁) (tripleShift h X) X ≤
        lipschitz14Constant M * (|h| * fC3Norm t₀ δ F) := by
  have hδ₁δ : δ₁ ≤ δ := by
    have h1 := hsub ⟨le_rfl, by linarith⟩
    have h2 := hsub ⟨by linarith, le_rfl⟩
    linarith [h1.1, h2.2]
  have hM : 4 * (1 + |Λ|) ≤ M := by nlinarith [sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨-, hC, H⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  obtain ⟨S, hS, hLip⟩ := H t₁ δ₁ hδ₁ (hδ₁δ.trans hδ14)
  have hsub0 : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + 0 ∈ Icc t₀ (t₀ + δ) := fun x hx => by
    simpa using hsub hx
  have hFh : ContDiffOn ℝ 2 (fun s => F (s + h)) (Icc t₁ (t₁ + δ₁)) :=
    (hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx => hsubh x hx)).of_le
      (by norm_num)
  have hF1 : ContDiffOn ℝ 2 F (Icc t₁ (t₁ + δ₁)) := (hF.mono hsub).of_le (by norm_num)
  have nFh : fC2Norm t₁ δ₁ (fun s => F (s + h)) ≤ fC2Norm t₀ δ F :=
    fC2Norm_translate_le hδ hF hδ₁ hsubh
  have nF1 : fC2Norm t₁ δ₁ F ≤ fC2Norm t₀ δ F := by
    have := fC2Norm_translate_le hδ hF hδ₁ hsub0
    simpa using this
  have sq : ∀ a : ℝ, 0 ≤ a → a ≤ fC2Norm t₀ δ F → a ^ 2 ≤ fC2Norm t₀ δ F ^ 2 :=
    fun a ha hle => pow_le_pow_left₀ ha hle 2
  have hMh : 4 * (1 + |Λ| + fC2Norm t₁ δ₁ (fun s => F (s + h)) ^ 2) ≤ M := by
    have := sq _ (fC2Norm_nonneg _ _ _) nFh; nlinarith
  have hM1 : 4 * (1 + |Λ| + fC2Norm t₁ δ₁ F ^ 2) ≤ M := by
    have := sq _ (fC2Norm_nonneg _ _ _) nF1; nlinarith
  have uh := (hS _ hFh hMh).2.2.2.1 _ (classUJ_tripleShift hδ hX hδ₁ hsub hsubh)
  have u1 := (hS _ hF1 hM1).2.2.2.1 _ (classUJ_restrict hδ hX hδ₁ hsub)
  have e := topTripleDistance_congr (D := deltaJ t₁ δ₁) uh u1
  have hL := hLip _ _ hFh hF1 hMh hM1
  rw [← e] at hL
  refine ⟨hL, hL.trans ?_⟩
  have hC0 : 0 ≤ lipschitz14Constant M := hC.le
  exact mul_le_mul_of_nonneg_left (fC2Norm_dataDiff_le hδ hF hδ₁ hsub hsubh) hC0

end CriticalCollapse.Bnc238
