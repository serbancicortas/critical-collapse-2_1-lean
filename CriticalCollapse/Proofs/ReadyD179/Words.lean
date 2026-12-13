module

public import CriticalCollapse.Proofs.ReadyD179.Lapse6

/-!
# C3X-H2, words layer for `D[H_r]`

`⟨·⟩₃` over all ordered words of length three reduces to the four canonical third derivatives
(C3X-REP `dWords` convention, GG-GOU `wordPartial_eq_canonical`), hence to `rThird_zSemi`.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b SideS SideS2 SideS3 GtCt14 SmallSet2.Unique Flat

theorem wordPartial_append_single (S : Set (ℝ × ℝ)) (w : List Bool) (b : Bool)
    (f : ℝ × ℝ → ℝ) :
    GGGou2.wordPartial S (w ++ [b]) f =
      GGGou2.wordPartial S w (GGGou2.wordPartial S [b] f) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [List.cons_append, GGGou2.wordPartial, ih]

/-- `flatWordDerivative` applies the first letter first; `wordPartial` applies the last first. -/
theorem flatWord_eq_wordPartial_reverse (S : Set (ℝ × ℝ)) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    flatWordDerivative S w f = GGGou2.wordPartial S w.reverse f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, wordPartial_append_single]
    cases b
    · rw [flatWordDerivative, ih]; rfl
    · rw [flatWordDerivative, ih]; rfl

/-- C3X-H2, words layer for `r`: for `H ∈ C²(Δ_J)` with `⟨∂_t³H⟩`-type
finiteness as in `rThird_zSemi`, every ordered word of length three applied to `D[H]` has
`⟨·⟩ ≤ ⟨∂_ρH⟩ + ⟨∂_tH⟩ + B` (with `B` as in `rThird_zSemi`); so `⟨D[H]⟩₃` is bounded by it. -/
theorem dThree_zTop {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (sideTriangle t₀ δ))
    (hfin : zSemi α (sideTriangle t₀ δ)
      (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H)) < ⊤) :
    let Δ := sideTriangle t₀ δ
    let HTT := partialV Δ (partialV Δ H)
    let B := ENNReal.ofReal (9*δ) * zSemi α Δ HTT +
      ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm Δ HTT
    zTop 3 α Δ (sideD H) ≤ zSemi α Δ (partialU Δ H) + zSemi α Δ (partialV Δ H) + B := by
  intro Δ HTT B
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hD3 : ContDiffOn ℝ 3 (sideD H) Δ :=
    (Loc4b.loc4D_regularityAndWave hδ (m := 3) (by norm_num) hH).1
  obtain ⟨w1, w2, w3, w4⟩ := rThird_zSemi hδ hδ1 hα hα1 hH hfin
  unfold zTop
  refine iSup_le fun w => ?_
  rw [flatWord_eq_wordPartial_reverse]
  have hlen : (List.ofFn w).reverse.length = 3 := by simp
  generalize (List.ofFn w).reverse = l at hlen ⊢
  have hcan := GGGou2.wordPartial_eq_canonical hu (Loc4b.subset_closure_interior_deltaJ t₀ hδ)
    l hD3 hlen.le
  rw [C3Ab3Full.zSemi_congr hcan]
  have hcnt := GGGou2.word_counts l
  have hc : (l.count true = 0 ∧ l.count false = 3) ∨
      (l.count true = 1 ∧ l.count false = 2) ∨
      (l.count true = 2 ∧ l.count false = 1) ∨
      (l.count true = 3 ∧ l.count false = 0) := by omega
  have e1 : zSemi α Δ (partialU Δ H) ≤ zSemi α Δ (partialU Δ H) + zSemi α Δ (partialV Δ H) :=
    le_self_add
  have e2 : zSemi α Δ (partialV Δ H) ≤ zSemi α Δ (partialU Δ H) + zSemi α Δ (partialV Δ H) :=
    le_add_self
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact w1.trans le_add_self
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact w2.trans le_add_self
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact w3.trans (add_le_add le_add_self le_rfl)
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact w4.trans (add_le_add le_self_add le_rfl)

theorem pd_congr_on {D : Set (ℝ × ℝ)} (b : Bool) {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    ∀ p ∈ D, pd D b f p = pd D b g p := by
  intro p hp
  cases b
  · exact DoubleNull.partialV_congr h hp
  · exact DoubleNull.partialU_congr h hp

theorem word_three (w : Fin 3 → Bool) : ∃ b₁ b₂ b₃ : Bool, List.ofFn w = [b₁, b₂, b₃] :=
  ⟨w 0, w 1, w 2, by simp [List.ofFn_succ]⟩

theorem flatWord_three (S : Set (ℝ × ℝ)) (b₁ b₂ b₃ : Bool) (f : ℝ × ℝ → ℝ) :
    flatWordDerivative S [b₁, b₂, b₃] f = pd S b₃ (pd S b₂ (pd S b₁ f)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

/-- The linear term `ρ` of `Φ(X)_r = ρ + D[H_r]` does not contribute to words of length three. -/
theorem shift_word_three {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (b₁ b₂ b₃ : Bool) :
    EqOn (flatWordDerivative (sideTriangle t₀ δ) [b₁, b₂, b₃] (fun p => p.1 + g p))
      (flatWordDerivative (sideTriangle t₀ δ) [b₁, b₂, b₃] g) (sideTriangle t₀ δ) := by
  set Δ := sideTriangle t₀ δ with hΔ
  have hu : UniqueDiffOn ℝ Δ := uniqueDiffOn_sideTriangle hδ
  have hfst : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.1) Δ := differentiable_fst.differentiableOn
  have hgd : DifferentiableOn ℝ g Δ := hg.differentiableOn (by norm_num)
  have h1 : ∀ b : Bool, EqOn (pd Δ b (fun p => p.1 + g p))
      (fun p => (if b then (1 : ℝ) else 0) + pd Δ b g p) Δ := by
    intro b p hp
    cases b
    · show partialV Δ (fun q => q.1 + g q) p = 0 + partialV Δ g p
      rw [DoubleNull.partialV_add (hu p hp) (hfst p hp) (hgd p hp), partialV_fst hu hp]
    · show partialU Δ (fun q => q.1 + g q) p = 1 + partialU Δ g p
      rw [DoubleNull.partialU_add (hu p hp) (hfst p hp) (hgd p hp), partialU_fst hu hp]
  have h2 : ∀ (b : Bool) (c : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      pd Δ b (fun q => c + h q) p = pd Δ b h p := by
    intro b c h p
    cases b
    · exact partialV_const_add c h p
    · exact partialU_const_add c h p
  have h3 : EqOn (pd Δ b₂ (pd Δ b₁ (fun p => p.1 + g p))) (pd Δ b₂ (pd Δ b₁ g)) Δ := by
    intro p hp
    rw [pd_congr_on b₂ (h1 b₁) p hp, h2]
  intro p hp
  rw [flatWord_three, flatWord_three]
  exact pd_congr_on b₃ h3 p hp

/-- `⟨ρ + g⟩₃ ≤ ⟨g⟩₃` for `g ∈ C¹(Δ_J)`. -/
theorem shift_zTop {t₀ δ α : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    zTop 3 α (sideTriangle t₀ δ) (fun p => p.1 + g p) ≤ zTop 3 α (sideTriangle t₀ δ) g := by
  unfold zTop
  refine iSup_le fun w => ?_
  obtain ⟨b₁, b₂, b₃, hw⟩ := word_three w
  rw [hw, C3Ab3Full.zSemi_congr (shift_word_three hδ hg b₁ b₂ b₃)]
  rw [← hw]
  exact le_iSup (fun w : Fin 3 → Bool =>
    zSemi α (sideTriangle t₀ δ) (flatWordDerivative (sideTriangle t₀ δ) (List.ofFn w) g)) w

/-- C3X-H2, `r` row, operator level: for `H ∈ C²(Δ_J)` with the finiteness
of `rThird_zSemi`, `⟨ρ + D[H]⟩₃ ≤ ⟨∂_ρH⟩ + ⟨∂_tH⟩ + 9δ⟨H_tt⟩ + 7δ^{1-β}‖H_tt‖₀`. -/
theorem radius_zTop {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (sideTriangle t₀ δ))
    (hfin : zSemi α (sideTriangle t₀ δ)
      (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H)) < ⊤) :
    zTop 3 α (sideTriangle t₀ δ) (fun p => p.1 + sideD H p) ≤
      zSemi α (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) H) +
      zSemi α (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H) +
      (ENNReal.ofReal (9*δ) * zSemi α (sideTriangle t₀ δ)
          (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H)) +
        ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm (sideTriangle t₀ δ)
          (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H))) := by
  have hD1 : ContDiffOn ℝ 1 (sideD H) (sideTriangle t₀ δ) :=
    ((Loc4b.loc4D_regularityAndWave hδ (m := 3) (by norm_num) hH).1).of_le (by norm_num)
  exact (shift_zTop hδ hD1).trans (dThree_zTop hδ hδ1 hα hα1 hH hfin)

end CriticalCollapse.ReadyD179
