module

public import CriticalCollapse.Proofs.ReadyD179.Lapse3

/-!
# C3X-H2, lapse component: factor norms
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat

/-- for `∂_tH_ω`: under the ball table, `‖∂_tH_ω‖_𝒵 ≤ 6𝔩₂²(𝔩₂ + 3Z)` where
`Z ≥ ⟨φ⟩₂`, and `|∂_ρH_ω|, |∂_tH_ω| ≤ 24L₂³` pointwise. -/
theorem lapse_factorBounds {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ Z : ℝ}
    (hα : 1 / 2 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : κ = kappa2 t₀ δ F)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hs1 : (flatIntervalOrderSemi t₀ δ 1 F).toReal ≤ κ)
    (hs2 : (flatIntervalOrderSemi t₀ δ 2 F).toReal ≤ κ)
    (hlap : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ bigM2 Λ κ)
    (hlap1 : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ p.1 * bigM2 Λ κ)
    (hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) < 2)
    (hp1 : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
        |pd (deltaJ t₀ δ) d X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 1 F).toReal + 1)
    (hp2 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤
          (flatIntervalOrderSemi t₀ δ 2 F).toReal + 1)
    (hZ : zTop 2 α (deltaJ t₀ δ) X.2.2 ≤ ENNReal.ofReal Z) (hZ0 : 0 ≤ Z) :
    zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (lapseSource Λ t₀ δ X)) ≤
      ENNReal.ofReal (6 * smallL2 Λ κ ^ 2 * (smallL2 Λ κ + 3 * Z)) := by
  set D := deltaJ t₀ δ with hD
  set M := bigM2 Λ κ with hM
  set l := smallL2 Λ κ with hl
  have hκ1 : 1 ≤ κ := hκ ▸ le_max_left _ _
  obtain ⟨hM8, hkM, hΛM, hlM, hΛl, hl1⟩ := l_facts' (Λ := Λ) hκ1 hM hl
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ0
  obtain ⟨⟨-, hω, hφ⟩, -, -⟩ := hX
  have hω1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hφa : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hφb : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1, 0)) hu hφ
  have hωt : ContDiffOn ℝ 1 (partialV D X.2.1) D := contDiffOn_dirD hu hω
  have hEc : ContDiffOn ℝ 1 (fun q => Real.exp (X.2.1 q)) D := hω1.exp
  have hρ : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 := fun p hp => ⟨hp.1, by linarith [hp.2.1]⟩
  -- the pd-bounds in partial form
  have pa : ∀ p ∈ D, |partialV D X.2.2 p| ≤ κ + 1 := fun p hp => by
    simpa [pd] using (hp1 p hp false).trans (by linarith)
  have pb : ∀ p ∈ D, |partialU D X.2.2 p| ≤ κ + 1 := fun p hp => by
    simpa [pd] using (hp1 p hp true).trans (by linarith)
  have pab : ∀ p ∈ D, ∀ d₁ d₂ : Bool, |pd D d₁ (pd D d₂ X.2.2) p| ≤ κ + 1 :=
    fun p hp d₁ d₂ => (hp2 p hp d₁ d₂).trans (by linarith)
  -- factor norms
  have nA : zNorm α D (partialV D X.2.2) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := κ + 1) (b := κ + 1) hδ0 hδ1 hα hα1 hφa pa
      (fun p hp => ⟨by simpa [pd] using pab p hp true false,
        by simpa [pd] using pab p hp false false⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nB : zNorm α D (partialU D X.2.2) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := κ + 1) (b := κ + 1) hδ0 hδ1 hα hα1 hφb pb
      (fun p hp => ⟨by simpa [pd] using pab p hp true true,
        by simpa [pd] using pab p hp false true⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nE : zNorm α D (fun q => Real.exp (X.2.1 q)) ≤ ENNReal.ofReal l := by
    have hEp : ∀ p ∈ D, partialU D (fun q => Real.exp (X.2.1 q)) p =
          Real.exp (X.2.1 p) * partialU D X.2.1 p ∧
        partialV D (fun q => Real.exp (X.2.1 q)) p =
          Real.exp (X.2.1 p) * partialV D X.2.1 p := fun p hp =>
      partial_exp (hu p hp) (hω1.differentiableOn (by norm_num) p hp)
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := 2) (b := M) hδ0 hδ1 hα hα1 hEc
      (fun p hp => by
        rw [abs_of_pos (Real.exp_pos _)]; exact (hexp p hp).le)
      (fun p hp => ?_)).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have h1 := hlap1 p hp true
    have h2 := hlap1 p hp false
    simp only [pd, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have he := hexp p hp
    have he0 := Real.exp_pos (X.2.1 p)
    have hr := hρ p hp
    have hM0 : 0 ≤ M := by linarith
    constructor
    · rw [(hEp p hp).1, abs_mul, abs_of_pos he0]
      calc _ ≤ 2 * (p.1 * M) := mul_le_mul he.le h1 (abs_nonneg _) (by norm_num)
        _ ≤ M := by nlinarith [hr.2, hr.1]
    · rw [(hEp p hp).2, abs_mul, abs_of_pos he0]
      calc _ ≤ 2 * (p.1 * M) := mul_le_mul he.le h2 (abs_nonneg _) (by norm_num)
        _ ≤ M := by nlinarith [hr.2, hr.1]
  have nW : zNorm α D (partialV D X.2.1) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := M) (b := M) hδ0 hδ1 hα hα1 hωt
      (fun p hp => ?_) (fun p hp => ⟨by simpa [pd] using hlap p hp true false,
        by simpa [pd] using hlap p hp false false⟩)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
    have h2 := hlap1 p hp false
    simp only [pd, Bool.false_eq_true, ite_false] at h2
    have hr := hρ p hp
    refine h2.trans ?_
    nlinarith [hr.2, hr.1]
  -- top factors
  have nAt : zNorm α D (partialV D (partialV D X.2.2)) ≤ ENNReal.ofReal (l + Z) := by
    refine (zNorm_le_of_sup (a := κ + 1) (fun p hp => by
        simpa [pd] using pab p hp false false)).trans ?_
    rw [ENNReal.ofReal_add (by linarith) hZ0]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
      ((zSemi_vv_le_zTop _).trans hZ)
  have nBt : zNorm α D (partialV D (partialU D X.2.2)) ≤ ENNReal.ofReal (l + Z) := by
    refine (zNorm_le_of_sup (a := κ + 1) (fun p hp => by
        simpa [pd] using pab p hp false true)).trans ?_
    rw [ENNReal.ofReal_add (by linarith) hZ0]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
      ((zSemi_uv_le_zTop _).trans hZ)
  -- the formula
  have hform := lapse_partials (Λ := Λ) hδ0 hω hφ
  have hEq : EqOn (partialV D (lapseSource Λ t₀ δ X))
      (fun p => (2 * partialV D X.2.2 p * partialV D (partialV D X.2.2) p +
        (-2) * partialU D X.2.2 p * partialV D (partialU D X.2.2) p) +
        (2 * |Λ|) * Real.exp (X.2.1 p) * partialV D X.2.1 p) D := by
    intro p hp
    rw [(hform p hp).2]; ring
  rw [zNorm_congr hEq]
  have h1 := zNorm_mul3_le_real (α := α) (Ω := D) 2 l (l + Z) _ _ (by linarith) nA nAt
  have h2 := zNorm_mul3_le_real (α := α) (Ω := D) (-2) l (l + Z) _ _ (by linarith) nB nBt
  have h3 := zNorm_mul3_le_real (α := α) (Ω := D) (2 * |Λ|) l l _ _ (by linarith) nE nW
  refine (zNorm_add_le α D _ _).trans ?_
  refine (add_le_add (zNorm_add_le α D _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have habs : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  have habs2 : |(-2 : ℝ)| = 2 := by norm_num
  have habs3 : abs (2 * |Λ|) = 2 * |Λ| := abs_of_nonneg (by positivity)
  rw [habs, habs2, habs3]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ l) (by linarith : (0:ℝ) ≤ l)) hZ0,
    mul_nonneg (by linarith : (0:ℝ) ≤ l) hZ0, abs_nonneg Λ,
    mul_nonneg (abs_nonneg Λ) (mul_nonneg (by linarith : (0:ℝ) ≤ l) (by linarith : (0:ℝ) ≤ l))]

end CriticalCollapse.ReadyD179
