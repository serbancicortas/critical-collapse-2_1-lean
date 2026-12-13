module

public import CriticalCollapse.Proofs.ReadyD179.Lapse4

/-!
# C3X-H2, lapse component: the estimate for `⟨ω⟩₂(Φ(X))`

The estimate is `⟨∂²D[H_ω]⟩ ≤ ⟨H_ω⟩ + 9δ^{1-β}‖∂_tH_ω‖_𝒵 ≤
δ^{1-β}(72L₂³ + 54𝔩₂²(𝔩₂+3Z₂))`.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat

/-- Real arithmetic of `|∂_eH_ω| ≤ 24 L₂³`. -/
theorem lapse_bound_real {a b a' b' E w Λ k M L : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ k)
    (ha' : |a'| ≤ k) (hb' : |b'| ≤ k) (hE0 : 0 < E) (hE : E < 2) (hw : |w| ≤ M / 2)
    (hΛ : |Λ| ≤ M / 4) (hk0 : 0 ≤ k) (hkM : k ≤ M) (hML : M + 1 ≤ L) (hM0 : 0 ≤ M) :
    |2 * a * a' - 2 * b * b' + 2 * |Λ| * E * w| ≤ 24 * L ^ 3 := by
  have h1 : |2 * a * a'| ≤ 2 * (k * k) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul ha ha' (abs_nonneg _) hk0
    nlinarith
  have h2 : |2 * b * b'| ≤ 2 * (k * k) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul hb hb' (abs_nonneg _) hk0
    nlinarith
  have h3 : |2 * |Λ| * E * w| ≤ M ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_abs,
      abs_of_pos hE0]
    have := mul_le_mul hΛ hw (abs_nonneg _) (by linarith)
    have h4 : |Λ| * |w| * E ≤ (M / 4 * (M / 2)) * 2 :=
      mul_le_mul this hE.le hE0.le (by positivity)
    nlinarith [abs_nonneg Λ, abs_nonneg w]
  have h5 : |2 * a * a' - 2 * b * b' + 2 * |Λ| * E * w| ≤
      |2 * a * a'| + |2 * b * b'| + |2 * |Λ| * E * w| := by
    refine (abs_add_le _ _).trans ?_
    exact add_le_add (abs_sub _ _) le_rfl
  have hL : 0 ≤ L := by linarith
  have hkL : k ≤ L := by linarith
  nlinarith [mul_nonneg hk0 hk0, mul_nonneg hL hL, mul_nonneg (mul_nonneg hL hL) hL,
    mul_le_mul hkL hkL hk0 hL]

/--: `|∂_ρH_ω|, |∂_tH_ω| ≤ 24 L₂³` (ball table), hence `⟨H_ω⟩ ≤ 3δ^{1-β}·24L₂³`. -/
theorem lapse_zSemi_le {Λ α t₀ δ κ : ℝ} {X : Triple}
    (hα : 1 / 2 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hκ1 : 1 ≤ κ)
    (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ)) (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hlap1 : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ p.1 * bigM2 Λ κ)
    (hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) < 2)
    (hΛM : |Λ| ≤ bigM2 Λ κ / 4)
    (hp2 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤ κ + 1)
    (hp1 : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.2 p| ≤ κ + 1) :
    zSemi α (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) ≤
      ENNReal.ofReal (3 * δ ^ (1 - (α - 1 / 2)) * (24 * bigL2 Λ κ ^ 3)) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ0
  have hφa : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hφb : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1, 0)) hu hφ
  have hω1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hH : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D :=
    ((hφa.pow 2).sub (hφb.pow 2)).add (contDiffOn_const.mul hω1.exp)
  obtain ⟨hM8, hkM, hΛM', hlM, hΛl, hl1⟩ := l_facts' (Λ := Λ) hκ1 rfl rfl
  have h1 := (c3xZ1_lipschitz t₀ δ α hδ0 hδ1 hα hα1 _ hH).1
  rw [sidewaysTriangle_eq] at h1
  refine h1.trans ?_
  have hform := lapse_partials (Λ := Λ) hδ0 hω hφ
  have hc1 : c1Semi (sideTriangle t₀ δ) (lapseSource Λ t₀ δ X) ≤
      ENNReal.ofReal (24 * bigL2 Λ κ ^ 3) := by
    unfold c1Semi
    refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
    · have hp' : p ∈ D := hp
      have hf := (hform p hp').1
      show |partialU D (lapseSource Λ t₀ δ X) p| ≤ _
      rw [hf]
      have hρ : p.1 ≤ 1 / 2 := by linarith [hp'.2.1]
      have hw : |partialU D X.2.1 p| ≤ bigM2 Λ κ / 2 := by
        have := hlap1 p hp' true
        simp only [pd, ite_true] at this
        nlinarith [hp'.1]
      exact lapse_bound_real (by simpa [pd] using hp1 p hp' false)
        (by simpa [pd] using hp1 p hp' true) (by simpa [pd] using hp2 p hp' true false)
        (by simpa [pd] using hp2 p hp' true true) (Real.exp_pos _) (hexp p hp') hw hΛM
        (by linarith) (by linarith) (by unfold bigL2; exact le_rfl) (by linarith)
    · have hp' : p ∈ D := hp
      have hf := (hform p hp').2
      show |partialV D (lapseSource Λ t₀ δ X) p| ≤ _
      rw [hf]
      have hρ : p.1 ≤ 1 / 2 := by linarith [hp'.2.1]
      have hw : |partialV D X.2.1 p| ≤ bigM2 Λ κ / 2 := by
        have := hlap1 p hp' false
        simp only [pd, Bool.false_eq_true, ite_false] at this
        nlinarith [hp'.1]
      exact lapse_bound_real (by simpa [pd] using hp1 p hp' false)
        (by simpa [pd] using hp1 p hp' true) (by simpa [pd] using hp2 p hp' false false)
        (by simpa [pd] using hp2 p hp' false true) (Real.exp_pos _) (hexp p hp') hw hΛM
        (by linarith) (by linarith) (by unfold bigL2; exact le_rfl) (by linarith)
  have hδe : 0 ≤ 3 * δ ^ (1 - (α - 1 / 2)) := by positivity
  rw [ENNReal.ofReal_mul hδe]
  gcongr

end CriticalCollapse.ReadyD179
