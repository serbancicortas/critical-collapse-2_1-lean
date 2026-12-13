module

public import CriticalCollapse.Proofs.LocBnc149.CorrectorCore

/-!
# BNC09-00#corrector: the data corrector `G_h` and `‖G_h‖_{C²} → 0`

See BNC09-00, step 4 (L.119–131).
For `F ∈ C³(I)`, `I = [t₀, t₀+δ]`, the shifted datum is `F_h := F(·+h)` on
`I′ := I ∩ (I − h)`, and the data corrector is `G_h := (F_h − F)/h − F′` (L.119).
The source asserts (L.131): `‖G_h‖_{C²} → 0` because `F‴` is uniformly continuous on `I`,
and `‖A[G_h]‖_{C²} ≤ ‖G_h‖_{C²}` (FL-A).

The `C²` norm is `GtCt14.fC2Norm` (max over orders `≤ 2` of the sup of the
within-interval derivatives), on the interval `I′`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Filter Topology Loc4 GtCt14

/-- The data corrector of: `G_h := (F_h − F)/h − F′` with `F_h := F(·+h)`, where
`F′` is the derivative of `F` within `I = [t₀, t₀+δ]` (the source datum lives on `I`). -/
noncomputable def bnc0900Gh (t₀ δ : ℝ) (F : ℝ → ℝ) (h : ℝ) (x : ℝ) : ℝ :=
  (F (x + h) - F x) / h - derivWithin F (Icc t₀ (t₀ + δ)) x

/-- The left end of `I′ := I ∩ (I − h) I = [t₀, t₀+δ]`:
`I′ = [t₀ + max 0 (−h), t₀ + max 0 (−h) + (δ − |h|)]`. -/
def bnc0900IPrimeStart (t₀ h : ℝ) : ℝ := t₀ + max 0 (-h)

/--: the interval `[t₁, t₁ + (δ − |h|)]` with
`t₁ = bnc0900IPrimeStart t₀ h` is exactly `I ∩ (I − h)`. -/
theorem bnc0900IPrime_eq (t₀ δ h : ℝ) :
    Icc (bnc0900IPrimeStart t₀ h) (bnc0900IPrimeStart t₀ h + (δ - |h|)) =
      Icc t₀ (t₀ + δ) ∩ {x | x + h ∈ Icc t₀ (t₀ + δ)} := by
  ext x
  simp only [bnc0900IPrimeStart, mem_Icc, mem_inter_iff]
  change _ ↔ _ ∧ (t₀ ≤ x + h ∧ x + h ≤ t₀ + δ)
  rcases le_total 0 h with h0 | h0
  · rw [abs_of_nonneg h0, max_eq_left (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos h0, max_eq_right (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith, by linarith⟩

/-- A pointwise bound on the within-interval derivatives of order `≤ 2` bounds `fC2Norm`. -/
theorem fC2Norm_le_of_pointwise {t₁ δ₁ ε : ℝ} (hε : 0 ≤ ε) {G : ℝ → ℝ}
    (h : ∀ j ≤ 2, ∀ x ∈ Icc t₁ (t₁ + δ₁),
      |iteratedDerivWithin j G (Icc t₁ (t₁ + δ₁)) x| ≤ ε) :
    fC2Norm t₁ δ₁ G ≤ ε := by
  unfold fC2Norm Flat.flatIntervalCmNorm Flat.flatIntervalOrderSemi
  apply ENNReal.toReal_le_of_le_ofReal hε
  refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
  exact ENNReal.ofReal_le_ofReal (h j.1 (by omega) x hx)

section Derivatives

variable {t₀ δ : ℝ} {F : ℝ → ℝ}

/-- Within-`I` derivatives of a `C³(I)` datum have the next one as derivative within `I`. -/
theorem hasDerivWithinAt_iteratedDerivWithin (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {k : ℕ} (hk : k < 3) {x : ℝ}
    (hx : x ∈ Icc t₀ (t₀ + δ)) :
    HasDerivWithinAt (iteratedDerivWithin k F (Icc t₀ (t₀ + δ)))
      (iteratedDerivWithin (k + 1) F (Icc t₀ (t₀ + δ)) x) (Icc t₀ (t₀ + δ)) x := by
  have hu : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) := uniqueDiffOn_Icc (by linarith)
  have hd := hF.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk) hu
  rw [iteratedDerivWithin_succ]
  exact (hd x hx).hasDerivWithinAt

/-- The order-`k` part of `G_h`: `g_k(x) = (F^{(k)}(x+h) − F^{(k)}(x))/h − F^{(k+1)}(x)`. -/
noncomputable def ghJet (t₀ δ : ℝ) (F : ℝ → ℝ) (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) (x + h) -
      iteratedDerivWithin k F (Icc t₀ (t₀ + δ)) x) / h -
    iteratedDerivWithin (k + 1) F (Icc t₀ (t₀ + δ)) x

theorem ghJet_hasDerivWithinAt (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    {h t₁ δ₁ : ℝ} (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) {k : ℕ} (hk : k < 2)
    {x : ℝ} (hx : x ∈ Icc t₁ (t₁ + δ₁)) :
    HasDerivWithinAt (ghJet t₀ δ F h k) (ghJet t₀ δ F h (k + 1) x) (Icc t₁ (t₁ + δ₁)) x := by
  have h1 := hasDerivWithinAt_iteratedDerivWithin hδ hF (k := k) (by omega) (hsubh x hx)
  have h2 := hasDerivWithinAt_iteratedDerivWithin hδ hF (k := k) (by omega) (hsub hx)
  have h3 := hasDerivWithinAt_iteratedDerivWithin hδ hF (k := k + 1) (by omega) (hsub hx)
  have hsh : HasDerivWithinAt (fun y : ℝ => y + h) 1 (Icc t₁ (t₁ + δ₁)) x :=
    (hasDerivAt_id x).add_const h |>.hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => y + h) (Icc t₁ (t₁ + δ₁)) (Icc t₀ (t₀ + δ)) :=
    fun y hy => hsubh y hy
  have h1' := h1.comp x hsh hmaps
  have hall := ((h1'.sub (h2.mono hsub)).div_const h).sub (h3.mono hsub)
  simp only [mul_one] at hall
  unfold ghJet
  convert hall using 1
  funext y
  simp [Function.comp]

/-- For `x ∈ I′`, the within-`I′` derivatives of `G_h` of order `≤ 2` are the jets `g_k`. -/
theorem iteratedDerivWithin_gh (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    ∀ k ≤ 2, EqOn (iteratedDerivWithin k (bnc0900Gh t₀ δ F h) (Icc t₁ (t₁ + δ₁)))
      (ghJet t₀ δ F h k) (Icc t₁ (t₁ + δ₁)) := by
  have hu : UniqueDiffOn ℝ (Icc t₁ (t₁ + δ₁)) := uniqueDiffOn_Icc (by linarith)
  intro k hk
  induction k with
  | zero =>
      intro x _
      simp [ghJet, bnc0900Gh, iteratedDerivWithin_one]
  | succ k ih =>
      intro x hx
      have ih' := ih (by omega)
      rw [iteratedDerivWithin_succ, derivWithin_congr ih' (ih' hx)]
      exact (ghJet_hasDerivWithinAt hδ hF hsub hsubh (by omega) hx).derivWithin (hu x hx)

/-- Mean-value estimate: `|g_k(x)|` is at most the oscillation bound of `F^{(k+1)}`. -/
theorem abs_ghJet_le (hδ : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {k : ℕ}
    (hk : k < 3) {h x ε : ℝ} (hh : h ≠ 0) (hx : x ∈ Icc t₀ (t₀ + δ))
    (hxh : x + h ∈ Icc t₀ (t₀ + δ))
    (hosc : ∀ y ∈ uIcc x (x + h), |iteratedDerivWithin (k + 1) F (Icc t₀ (t₀ + δ)) y -
      iteratedDerivWithin (k + 1) F (Icc t₀ (t₀ + δ)) x| ≤ ε) :
    |ghJet t₀ δ F h k x| ≤ ε := by
  set I := Icc t₀ (t₀ + δ)
  set c := iteratedDerivWithin (k + 1) F I x
  have hseg : uIcc x (x + h) ⊆ I := uIcc_subset_Icc hx hxh
  have hder : ∀ y ∈ uIcc x (x + h), HasDerivWithinAt
      (fun z => iteratedDerivWithin k F I z - c * z)
      (iteratedDerivWithin (k + 1) F I y - c) (uIcc x (x + h)) y := by
    intro y hy
    have := (hasDerivWithinAt_iteratedDerivWithin hδ hF hk (hseg hy)).mono hseg
    have h2 := this.sub ((hasDerivAt_id y).const_mul c).hasDerivWithinAt
    convert h2 using 1
    · funext z; simp [I]
    · simp [I]
  have hmvt := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun y hy => by simpa [Real.norm_eq_abs] using hosc y hy)
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at hmvt
  have hpos : 0 < |h| := abs_pos.2 hh
  have key : ghJet t₀ δ F h k x =
      ((iteratedDerivWithin k F I (x + h) - c * (x + h)) -
        (iteratedDerivWithin k F I x - c * x)) / h := by
    unfold ghJet; field_simp; ring
  rw [key, abs_div, div_le_iff₀ hpos]
  have : x + h - x = h := by ring
  rw [this] at hmvt
  exact hmvt

end Derivatives

/-- Graph node BNC09-00#corrector (clause "‖G_h‖_{C²} → 0 because `F‴` is
uniformly continuous on `I`"): for `F ∈ C³(I)`, `I = [t₀, t₀+δ]`, for every `ε > 0` there is
`η > 0` such that for every `h ≠ 0` with `|h| < η`, the data corrector
`G_h = (F(·+h) − F)/h − F′` has `‖G_h‖_{C²(I₁)} ≤ ε` on every interval `I₁ ⊆ I` with
`I₁ + h ⊆ I` (in particular on `I′ = I ∩ (I − h)`, see `bnc0900_GhC2_tendsto_IPrime`). -/
theorem bnc0900Corrector_GhC2_small {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) :
    ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η → ∀ t₁ δ₁ : ℝ, 0 < δ₁ →
      Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ) →
      (∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) →
      fC2Norm t₁ δ₁ (bnc0900Gh t₀ δ F h) ≤ ε := by
  intro ε hε
  set I := Icc t₀ (t₀ + δ)
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have huc : ∀ j ≤ 3, UniformContinuousOn (iteratedDerivWithin j F I) I := fun j hj =>
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hF.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hu)
  have hη : ∀ j ≤ 3, ∃ η > 0, ∀ x ∈ I, ∀ y ∈ I, dist y x < η →
      dist (iteratedDerivWithin j F I y) (iteratedDerivWithin j F I x) < ε := fun j hj =>
    (Metric.uniformContinuousOn_iff.1 (huc j hj)) ε hε |>.imp fun η hη =>
      ⟨hη.1, fun x hx y hy hxy => hη.2 y hy x hx hxy⟩
  obtain ⟨η₁, hη₁, H₁⟩ := hη 1 (by norm_num)
  obtain ⟨η₂, hη₂, H₂⟩ := hη 2 (by norm_num)
  obtain ⟨η₃, hη₃, H₃⟩ := hη 3 (by norm_num)
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), ?_⟩
  intro h hh0 hhη t₁ δ₁ hδ₁ hsub hsubh
  apply fC2Norm_le_of_pointwise hε.le
  intro j hj x hx
  rw [iteratedDerivWithin_gh hδ hF hδ₁ hsub hsubh j hj hx]
  have hxI := hsub hx
  have hxhI := hsubh x hx
  have hseg : uIcc x (x + h) ⊆ I := uIcc_subset_Icc hxI hxhI
  have hclose : ∀ y ∈ uIcc x (x + h), dist y x ≤ |h| := by
    intro y hy
    rw [Real.dist_eq]
    have := abs_sub_left_of_mem_uIcc hy
    simpa using this
  apply abs_ghJet_le hδ hF (by omega) hh0 hxI hxhI
  intro y hy
  have hyI := hseg hy
  have hd := hclose y hy
  have hlt : ∀ η, min η₁ (min η₂ η₃) ≤ η → dist y x < η := fun η hle =>
    lt_of_le_of_lt hd (lt_of_lt_of_le hhη hle)
  rw [← Real.dist_eq]
  interval_cases j
  · exact (H₁ x hxI y hyI (hlt η₁ (min_le_left _ _))).le
  · exact (H₂ x hxI y hyI (hlt η₂ ((min_le_right _ _).trans (min_le_left _ _)))).le
  · exact (H₃ x hxI y hyI (hlt η₃ ((min_le_right _ _).trans (min_le_right _ _)))).le

/-- Graph node BNC09-00#corrector: on the source interval
`I′ = I ∩ (I − h)` (`bnc0900IPrime_eq`), `‖G_h‖_{C²(I′)} → 0` as `h → 0`, `h ≠ 0`. -/
theorem bnc0900_GhC2_tendsto_IPrime {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) :
    ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η → |h| < δ →
      fC2Norm (bnc0900IPrimeStart t₀ h) (δ - |h|) (bnc0900Gh t₀ δ F h) ≤ ε := by
  intro ε hε
  obtain ⟨η, hη, H⟩ := bnc0900Corrector_GhC2_small hδ hF ε hε
  refine ⟨η, hη, fun h hh0 hhη hhδ => H h hh0 hhη _ _ (by linarith) ?_ ?_⟩
  · intro x hx
    rw [bnc0900IPrime_eq] at hx
    exact hx.1
  · intro x hx
    rw [bnc0900IPrime_eq] at hx
    exact hx.2

/-- `G_h ∈ C²(I₁)` for every interval `I₁ ⊆ I` with `I₁ + h ⊆ I F ∈ C³(I)`). -/
theorem bnc0900Gh_contDiffOn {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {h t₁ δ₁ : ℝ}
    (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    ContDiffOn ℝ 2 (bnc0900Gh t₀ δ F h) (Icc t₁ (t₁ + δ₁)) := by
  have hu : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) := uniqueDiffOn_Icc (by linarith)
  have h1 : ContDiffOn ℝ 2 (fun x => F (x + h)) (Icc t₁ (t₁ + δ₁)) :=
    ((hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx => hsubh x hx))).of_le
      (by norm_num)
  have h2 : ContDiffOn ℝ 2 F (Icc t₁ (t₁ + δ₁)) := (hF.mono hsub).of_le (by norm_num)
  have h3 : ContDiffOn ℝ 2 (derivWithin F (Icc t₀ (t₀ + δ))) (Icc t₁ (t₁ + δ₁)) :=
    (hF.derivWithin hu (by norm_num)).mono hsub
  exact ((h1.sub h2).div_const h).sub h3

/-- Graph node BNC09-00#corrector (with FL-A `‖A[G]‖_{C²} ≤ ‖G‖_{C²}`):
for `F ∈ C³(I)`, the averaged data corrector `A[G_h]` tends to `0` in `C²(Δ_{I₁})`, uniformly
over the intervals `I₁ ⊆ I` with `I₁ + h ⊆ I`: every ordered within-`Δ_{I₁}` partial of
`A[G_h]` of order `≤ 2` is at most `ε` once `0 < |h| < η`. -/
theorem bnc0900Corrector_AGh_small {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) :
    ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η → ∀ t₁ δ₁ : ℝ, 0 < δ₁ →
      Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ) →
      (∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) →
      JetDist 2 (deltaJ t₁ δ₁) (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0) ε := by
  intro ε hε
  obtain ⟨η, hη, H⟩ := bnc0900Corrector_GhC2_small hδ hF ε hε
  refine ⟨η, hη, fun h hh0 hhη t₁ δ₁ hδ₁ hsub hsubh => ?_⟩
  exact (LocBnc149.bnc09Corrector_averageC2Bound hδ₁
    (bnc0900Gh_contDiffOn hδ hF hsub hsubh)).mono (H h hh0 hhη t₁ δ₁ hδ₁ hsub hsubh)

end CriticalCollapse.Bnc238
