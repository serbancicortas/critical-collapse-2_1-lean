module

public import CriticalCollapse.Proofs.Bnc238.RemOp

/-!
# BNC09-00#corrector, assembly helpers

Ball membership is local (`gtCt14Ball_congr`); regularity of `DΦ₀_X Z`; existence of a finite
max-jet bound on the compact triangle; closedness and the triangle inequality for the
`C³ × C² × C²` max-jet norm.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Filter Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- Membership in the GT-CT-14 ball only depends on the values on `Δ_J`. -/
theorem gtCt14Ball_congr {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X Y : Triple}
    (hY : Y ∈ gtCt14Ball Λ t₀ δ F M)
    (h : EqOn X.1 Y.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Y.2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 Y.2.2 (deltaJ t₀ δ)) :
    X ∈ gtCt14Ball Λ t₀ δ F M := by
  set D := deltaJ t₀ δ with hD
  obtain ⟨⟨cr, cw, cφ⟩, hG, hB⟩ := hY
  obtain ⟨h1, h2, h3⟩ := h
  have u1 : EqOn (partialU D X.1) (partialU D Y.1) D := fun q hq => Calc.partialU_congr h1 hq
  have u2 : EqOn (partialU D (partialU D X.1)) (partialU D (partialU D Y.1)) D :=
    fun q hq => Calc.partialU_congr u1 hq
  have u3 : EqOn (partialU D (partialU D (partialU D X.1)))
      (partialU D (partialU D (partialU D Y.1))) D := fun q hq => Calc.partialU_congr u2 hq
  have w1 : EqOn (partialU D X.2.1) (partialU D Y.2.1) D := fun q hq => Calc.partialU_congr h2 hq
  have w2 : EqOn (partialU D (partialU D X.2.1)) (partialU D (partialU D Y.2.1)) D :=
    fun q hq => Calc.partialU_congr w1 hq
  have f1 : EqOn (partialU D X.2.2) (partialU D Y.2.2) D := fun q hq => Calc.partialU_congr h3 hq
  have f2 : EqOn (partialU D (partialU D X.2.2)) (partialU D (partialU D Y.2.2)) D :=
    fun q hq => Calc.partialU_congr f1 hq
  refine ⟨⟨cr.congr (fun p hp => h1 hp), cw.congr (fun p hp => h2 hp),
    cφ.congr (fun p hp => h3 hp)⟩, fun t ht => ?_, ?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hG t ht
    exact ⟨(h1 ht).trans g1, (u1 ht).trans g2, (u2 ht).trans g3, (u3 ht).trans g4,
      (h2 ht).trans g5, (w1 ht).trans g6, (w2 ht).trans g7, (h3 ht).trans g8, (f1 ht).trans g9,
      (f2 ht).trans g10⟩
  · intro p hp d₁ d₂ d₃
    rw [pd3_congr d₁ d₂ d₃ h1 hp]; exact hB.1 p hp d₁ d₂ d₃
  · intro p hp d₁ d₂
    rw [pd_congr d₁ (pd_congr d₂ h2) hp]; exact hB.2.1 p hp d₁ d₂
  · intro p hp d₁ d₂
    rw [pd_congr d₁ (pd_congr d₂ h3) hp]; exact hB.2.2 p hp d₁ d₂

/-- `DΦ₀_X Z ∈ C³ × C² × C²(Δ_J)`. -/
theorem linPhi0_regular {Λ t₀ δ : ℝ} (hδ : 0 < δ) {X Z : Triple}
    (hX : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p)
    (hZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ)) :
    ContDiffOn ℝ 3 (linPhi0 Λ t₀ δ X Z).1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (linPhi0 Λ t₀ δ X Z).2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (linPhi0 Λ t₀ δ X Z).2.2 (deltaJ t₀ δ) := by
  obtain ⟨-, l2, l3⟩ := linSources_contDiffOn (Λ := Λ) hδ hX hRpos hZ
  have l1 : ContDiffOn ℝ 2 (linRadiusSource Λ X Z) (deltaJ t₀ δ) :=
    (contDiffOn_const.mul hX.2.1.exp).mul (((hX.1.of_le (by norm_num)).mul hZ.2.1).add
      (hZ.1.of_le (by norm_num)))
  refine ⟨?_, ?_, (SideS3.gtCtS0_epd_positiveWidth hδ l3).1⟩
  · exact_mod_cast (gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast l1)).1
  · exact_mod_cast (gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast l2)).1

/-- A `C³ × C² × C²` triple has a finite max-jet norm on the compact triangle. -/
theorem exists_tripleDist_zero {t₀ δ : ℝ} (hδ : 0 < δ) {Z : Triple}
    (hZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ)) :
    ∃ z, 0 ≤ z ∧ TripleDist (deltaJ t₀ δ) Z zeroTriple z := by
  have hT := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨a, ha⟩ := exists_jetDist hT hu 3 hZ.1 (contDiffOn_const (c := (0 : ℝ)))
  obtain ⟨b, hb⟩ := exists_jetDist hT hu 2 hZ.2.1 (contDiffOn_const (c := (0 : ℝ)))
  obtain ⟨c, hc⟩ := exists_jetDist hT hu 2 hZ.2.2 (contDiffOn_const (c := (0 : ℝ)))
  have hp : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
  refine ⟨max a (max b c), (abs_nonneg _).trans ((ha.zero _ hp).trans (le_max_left _ _)),
    ha.mono (le_max_left _ _), hb.mono ((le_max_left _ _).trans (le_max_right _ _)),
    hc.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem JetDist.of_forall_pos {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {e : ℝ}, (∀ η > 0, JetDist n T f g (e + η)) → JetDist n T f g e
  | 0, _, _, _, h => fun p hp => le_of_forall_pos_le_add fun η hη => h η hη p hp
  | _ + 1, _, _, _, h => ⟨fun p hp => le_of_forall_pos_le_add fun η hη => (h η hη).1 p hp,
      JetDist.of_forall_pos fun η hη => (h η hη).2.1,
      JetDist.of_forall_pos fun η hη => (h η hη).2.2⟩

theorem TripleDist.of_forall_pos {T : Set (ℝ × ℝ)} {X Y : Triple} {e : ℝ}
    (h : ∀ η > 0, TripleDist T X Y (e + η)) : TripleDist T X Y e :=
  ⟨JetDist.of_forall_pos fun η hη => (h η hη).1, JetDist.of_forall_pos fun η hη => (h η hη).2.1,
    JetDist.of_forall_pos fun η hη => (h η hη).2.2⟩

/-- Absorption: if every bound `z` of `Z` improves to `z/2 + c`, then `‖Z‖ ≤ 2c`. -/
theorem tripleDist_absorb {T : Set (ℝ × ℝ)} {Z : Triple} {z₀ c : ℝ} (hz₀ : 0 ≤ z₀)
    (h₀ : TripleDist T Z zeroTriple z₀)
    (step : ∀ z, 0 ≤ z → TripleDist T Z zeroTriple z → TripleDist T Z zeroTriple (z / 2 + c))
    (hc : 0 ≤ c) : TripleDist T Z zeroTriple (2 * c) := by
  have hn : ∀ n : ℕ, TripleDist T Z zeroTriple (z₀ / 2 ^ n + 2 * c) := by
    intro n
    induction n with
    | zero => exact h₀.mono (by simp; linarith)
    | succ n ih =>
        have := step _ (by positivity) ih
        refine this.mono (le_of_eq ?_)
        rw [pow_succ]; field_simp; ring
  refine TripleDist.of_forall_pos fun η hη => ?_
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (show 0 < η / (z₀ + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine (hn n).mono ?_
  have h2 : z₀ / 2 ^ n ≤ η := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ hp]
    have : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h3 := mul_lt_mul_of_pos_right hn' hp
    rw [this, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h3
    nlinarith
  linarith

end CriticalCollapse.Bnc238
