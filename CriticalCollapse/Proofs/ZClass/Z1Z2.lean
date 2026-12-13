module

public import CriticalCollapse.Proofs.ZClass.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# C3X-Z1 and C3X-Z2
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open scoped ENNReal
open Set

/-! ### Geometry of `Δ_J` -/

lemma sidewaysTriangle_convex (t₀ δ : ℝ) : Convex ℝ (sidewaysTriangle t₀ δ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  simp only [sidewaysTriangle, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  have ht : t₀ = a * t₀ + b * t₀ := by rw [← add_mul, hab, one_mul]
  have hd : δ = a * δ + b * δ := by rw [← add_mul, hab, one_mul]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hx3), mul_nonneg hb (sub_nonneg.2 hy3)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hx4), mul_nonneg hb (sub_nonneg.2 hy4)]

/-- `Δ_J` has diameter `≤ δ`. -/
lemma zDist_le_of_mem_sidewaysTriangle {t₀ δ : ℝ} {x y : ℝ × ℝ}
    (hx : x ∈ sidewaysTriangle t₀ δ) (hy : y ∈ sidewaysTriangle t₀ δ) : zDist x y ≤ δ := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  have hδ : 0 ≤ δ := by linarith
  have hU : ((x.2 - x.1) - (y.2 - y.1)) ^ 2 ≤ δ ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  have hV : ((x.2 + x.1) - (y.2 + y.1)) ^ 2 ≤ δ ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  have hid : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2
      = (((x.2 - x.1) - (y.2 - y.1)) ^ 2 + ((x.2 + x.1) - (y.2 + y.1)) ^ 2) / 2 := by ring
  unfold zDist
  rw [hid]
  calc Real.sqrt ((((x.2 - x.1) - (y.2 - y.1)) ^ 2 + ((x.2 + x.1) - (y.2 + y.1)) ^ 2) / 2)
      ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = δ := Real.sqrt_sq hδ

/-! ### Mean value inequality with the Euclidean distance -/

/-- On a convex set, a function differentiable within it whose two partial derivatives
(within the set) are bounded by `M` is `√2 M`-Lipschitz for the Euclidean distance. -/
lemma abs_sub_le_of_partials {Ω : Set (ℝ × ℝ)} (hΩ : Convex ℝ Ω) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f Ω) {M : ℝ}
    (hM : ∀ z ∈ Ω, |fderivWithin ℝ f Ω z ((1 : ℝ), (0 : ℝ))| ≤ M ∧
      |fderivWithin ℝ f Ω z ((0 : ℝ), (1 : ℝ))| ≤ M)
    {x y : ℝ × ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |f x - f y| ≤ Real.sqrt 2 * M * zDist x y := by
  set v : ℝ × ℝ := y - x with hv
  set line : ℝ → ℝ × ℝ := fun τ => x + τ • v with hline
  have hmaps : MapsTo line (Icc (0 : ℝ) 1) Ω := fun τ hτ => hΩ.add_smul_sub_mem hx hy hτ
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ line) (fderivWithin ℝ f Ω (line τ) v) (Icc 0 1) τ := by
    intro τ hτ
    have hl : HasDerivWithinAt line v (Icc 0 1) τ := by
      have := ((hasDerivAt_id τ).smul_const v).const_add x
      simpa [hline] using this.hasDerivWithinAt
    exact ((hf _ (hmaps hτ)).hasFDerivWithinAt).comp_hasDerivWithinAt τ hl hmaps
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x hx).1
  have hdecomp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hsum : |v.1| + |v.2| ≤ Real.sqrt 2 * zDist x y := by
    have h2 : zDist x y = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
      unfold zDist; congr 1; simp [hv]; ring
    rw [h2, ← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_abs v.1, sq_abs v.2, sq_nonneg (|v.1| - |v.2|)]
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1,
      ‖fderivWithin ℝ f Ω (line τ) v‖ ≤ Real.sqrt 2 * M * zDist x y := by
    intro τ hτ
    have hz : line τ ∈ Ω := hmaps (Ico_subset_Icc_self hτ)
    obtain ⟨h1, h2⟩ := hM _ hz
    rw [Real.norm_eq_abs, hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc |v.1 * fderivWithin ℝ f Ω (line τ) (1, 0) + v.2 * fderivWithin ℝ f Ω (line τ) (0, 1)|
        ≤ |v.1| * M + |v.2| * M := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          gcongr
      _ = M * (|v.1| + |v.2|) := by ring
      _ ≤ M * (Real.sqrt 2 * zDist x y) := mul_le_mul_of_nonneg_left hsum hM0
      _ = Real.sqrt 2 * M * zDist x y := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 ⟨zero_le_one, le_rfl⟩
  have e1 : (f ∘ line) 1 = f y := by simp [hline, hv]
  have e0 : (f ∘ line) 0 = f x := by simp [hline]
  rw [e1, e0, Real.norm_eq_abs, sub_zero, mul_one] at key
  rw [abs_sub_comm]; exact key

/-! ### C3X-Z1 -/

/-- Graph node C3X-Z1 (proof L.129–134): Lipschitz implies the weighted Hölder
class with a small constant. For `J = [t₀, t₀+δ]`, `0 < δ ≤ 1`, `α ∈ (1/2,1)`, `β = α - 1/2` and
`f ∈ C¹(Δ_J)`: `⟨f⟩ ≤ 3 δ^{1-β} |f|₁`, and hence `‖f‖_𝒵 ≤ |f|₀ + 3|f|₁`. -/
theorem c3xZ1_lipschitz (t₀ δ α : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1 / 2 < α) (hα1 : α < 1)
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (sidewaysTriangle t₀ δ)) :
    zSemi α (sidewaysTriangle t₀ δ) f
        ≤ ENNReal.ofReal (3 * δ ^ (1 - (α - 1 / 2))) * c1Semi (sidewaysTriangle t₀ δ) f ∧
      zNorm α (sidewaysTriangle t₀ δ) f
        ≤ supNorm (sidewaysTriangle t₀ δ) f + 3 * c1Semi (sidewaysTriangle t₀ δ) f := by
  set S := sidewaysTriangle t₀ δ with hS
  set β := α - 1 / 2 with hβ
  have hpow_pos : 0 < δ ^ (1 - β) := Real.rpow_pos_of_pos hδ _
  have hpow_le1 : δ ^ (1 - β) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
  -- the first claim
  have hfirst : zSemi α S f ≤ ENNReal.ofReal (3 * δ ^ (1 - β)) * c1Semi S f := by
    by_cases htop : c1Semi S f = ⊤
    · rw [htop, ENNReal.mul_top]
      · exact le_top
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    set M := (c1Semi S f).toReal with hMdef
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hpart : ∀ z ∈ S, |fderivWithin ℝ f S z ((1 : ℝ), (0 : ℝ))| ≤ M ∧
        |fderivWithin ℝ f S z ((0 : ℝ), (1 : ℝ))| ≤ M := by
      intro z hz
      have hle : ENNReal.ofReal (max |fderivWithin ℝ f S z ((1 : ℝ), (0 : ℝ))|
          |fderivWithin ℝ f S z ((0 : ℝ), (1 : ℝ))|) ≤ c1Semi S f := by
        unfold c1Semi
        exact le_iSup₂ (f := fun z _ => ENNReal.ofReal (max |fderivWithin ℝ f S z ((1 : ℝ), (0 : ℝ))|
          |fderivWithin ℝ f S z ((0 : ℝ), (1 : ℝ))|)) z hz
      have := (ENNReal.ofReal_le_iff_le_toReal htop).1 hle
      exact ⟨le_trans (le_max_left _ _) this, le_trans (le_max_right _ _) this⟩
    have hdiff : DifferentiableOn ℝ f S := hf.differentiableOn one_ne_zero
    have hlip := fun x (hx : x ∈ S) y (hy : y ∈ S) =>
      abs_sub_le_of_partials (sidewaysTriangle_convex t₀ δ) hdiff hpart hx hy
    -- Hölder part: `[f]_β ≤ √2 M δ^{1-β}`
    have hH : holderSemi β S f ≤ ENNReal.ofReal (Real.sqrt 2 * M * δ ^ (1 - β)) := by
      apply holderSemi_le_ofReal
      intro x hx y hy hxy
      have hd := zDist_pos hxy
      have hdδ := zDist_le_of_mem_sidewaysTriangle hx hy
      have hsplit : zDist x y = zDist x y ^ (1 - β) * zDist x y ^ β := by
        rw [← Real.rpow_add hd]; simp
      have hmono : zDist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
        Real.rpow_le_rpow hd.le hdδ (by linarith)
      calc |f x - f y| ≤ Real.sqrt 2 * M * zDist x y := hlip x hx y hy
        _ = Real.sqrt 2 * M * zDist x y ^ (1 - β) * zDist x y ^ β := by
          rw [mul_assoc (Real.sqrt 2 * M) (zDist x y ^ (1 - β)), ← hsplit]
        _ ≤ Real.sqrt 2 * M * δ ^ (1 - β) * zDist x y ^ β := by
          gcongr
    -- weighted part: `[f]_w ≤ M δ^{1-β}`
    have hW : weightedSemi α S f ≤ ENNReal.ofReal (M * δ ^ (1 - β)) := by
      apply weightedSemi_le_ofReal
      intro x hx y hy hd hdle
      have hx1 : 0 ≤ x.1 := hx.1
      have hx2 : x.1 ≤ δ / 2 := hx.2.1
      have hsplit : zDist x y = zDist x y ^ (1 - α) * zDist x y ^ α := by
        rw [← Real.rpow_add hd]; simp
      have hmono : zDist x y ^ (1 - α) ≤ δ ^ (1 - α) :=
        Real.rpow_le_rpow hd.le (by linarith) (by linarith)
      have hsq : x.1 ^ (1 / 2 : ℝ) * Real.sqrt 2 ≤ δ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hx1]
        exact Real.sqrt_le_sqrt (by linarith)
      have hexp : δ ^ (1 / 2 : ℝ) * δ ^ (1 - α) = δ ^ (1 - β) := by
        rw [← Real.rpow_add hδ]; congr 1; rw [hβ]; ring
      have hx12 : 0 ≤ x.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx1 _
      calc x.1 ^ (1 / 2 : ℝ) * |f x - f y|
          ≤ x.1 ^ (1 / 2 : ℝ) * (Real.sqrt 2 * M * zDist x y) :=
            mul_le_mul_of_nonneg_left (hlip x hx y hy) hx12
        _ = (x.1 ^ (1 / 2 : ℝ) * Real.sqrt 2) * M * (zDist x y ^ (1 - α) * zDist x y ^ α) := by
          rw [← hsplit]; ring
        _ = (x.1 ^ (1 / 2 : ℝ) * Real.sqrt 2) * M * zDist x y ^ (1 - α) * zDist x y ^ α := by
          ring
        _ ≤ δ ^ (1 / 2 : ℝ) * M * δ ^ (1 - α) * zDist x y ^ α := by
          gcongr
        _ = M * δ ^ (1 - β) * zDist x y ^ α := by rw [← hexp]; ring
    calc zSemi α S f = holderSemi β S f + weightedSemi α S f := rfl
      _ ≤ ENNReal.ofReal (Real.sqrt 2 * M * δ ^ (1 - β)) + ENNReal.ofReal (M * δ ^ (1 - β)) :=
          add_le_add hH hW
      _ = ENNReal.ofReal ((Real.sqrt 2 + 1) * M * δ ^ (1 - β)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (3 * δ ^ (1 - β) * M) := by
          apply ENNReal.ofReal_le_ofReal
          have hs2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have : 0 ≤ M * δ ^ (1 - β) := by positivity
          nlinarith
      _ = ENNReal.ofReal (3 * δ ^ (1 - β)) * c1Semi S f := by
          rw [ENNReal.ofReal_mul (by positivity), hMdef, ENNReal.ofReal_toReal htop]
  refine ⟨hfirst, ?_⟩
  -- the second claim, using `δ^{1-β} ≤ 1`
  have h3 : ENNReal.ofReal (3 * δ ^ (1 - β)) ≤ 3 := by
    calc ENNReal.ofReal (3 * δ ^ (1 - β)) ≤ ENNReal.ofReal 3 :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 3 := by simp
  calc zNorm α S f = supNorm S f + zSemi α S f := rfl
    _ ≤ supNorm S f + ENNReal.ofReal (3 * δ ^ (1 - β)) * c1Semi S f := add_le_add le_rfl hfirst
    _ ≤ supNorm S f + 3 * c1Semi S f := add_le_add le_rfl (mul_le_mul_left h3 _)

/-! ### C3X-Z2 -/

/-- The product rule in `𝒵` on an arbitrary set `Ω`. -/
theorem zSemi_mul_le (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ)
    (hf : zNorm α Ω f < ⊤) (hg : zNorm α Ω g < ⊤) :
    zSemi α Ω (f * g) ≤ supNorm Ω f * zSemi α Ω g + zSemi α Ω f * supNorm Ω g ∧
      zNorm α Ω (f * g) ≤ zNorm α Ω f * zNorm α Ω g := by
  set β := α - 1 / 2 with hβ
  have hfS : supNorm Ω f ≠ ⊤ := ne_top_of_le_ne_top hf.ne le_self_add
  have hgS : supNorm Ω g ≠ ⊤ := ne_top_of_le_ne_top hg.ne le_self_add
  have hfZ : zSemi α Ω f ≠ ⊤ := ne_top_of_le_ne_top hf.ne le_add_self
  have hgZ : zSemi α Ω g ≠ ⊤ := ne_top_of_le_ne_top hg.ne le_add_self
  have hfH : holderSemi β Ω f ≠ ⊤ := ne_top_of_le_ne_top hfZ le_self_add
  have hgH : holderSemi β Ω g ≠ ⊤ := ne_top_of_le_ne_top hgZ le_self_add
  have hfW : weightedSemi α Ω f ≠ ⊤ := ne_top_of_le_ne_top hfZ le_add_self
  have hgW : weightedSemi α Ω g ≠ ⊤ := ne_top_of_le_ne_top hgZ le_add_self
  set F := (supNorm Ω f).toReal
  set G := (supNorm Ω g).toReal
  set Hf := (holderSemi β Ω f).toReal
  set Hg := (holderSemi β Ω g).toReal
  set Wf := (weightedSemi α Ω f).toReal
  set Wg := (weightedSemi α Ω g).toReal
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hHf0 : 0 ≤ Hf := ENNReal.toReal_nonneg
  have hHg0 : 0 ≤ Hg := ENNReal.toReal_nonneg
  have hWf0 : 0 ≤ Wf := ENNReal.toReal_nonneg
  have hWg0 : 0 ≤ Wg := ENNReal.toReal_nonneg
  have hdecomp : ∀ x y : ℝ × ℝ, |(f * g) x - (f * g) y|
      ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
    intro x y
    have : (f * g) x - (f * g) y = f x * (g x - g y) + g y * (f x - f y) := by
      simp only [Pi.mul_apply]; ring
    rw [this, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have hH : holderSemi β Ω (f * g) ≤ ENNReal.ofReal (F * Hg + G * Hf) := by
    apply holderSemi_le_ofReal
    intro x hx y hy _
    calc |(f * g) x - (f * g) y| ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := hdecomp x y
      _ ≤ F * (Hg * zDist x y ^ β) + G * (Hf * zDist x y ^ β) := by
        gcongr
        · exact abs_le_supNorm hfS hx
        · exact abs_sub_le_holderSemi hgH hx hy
        · exact abs_le_supNorm hgS hy
        · exact abs_sub_le_holderSemi hfH hx hy
      _ = (F * Hg + G * Hf) * zDist x y ^ β := by ring
  have hW : weightedSemi α Ω (f * g) ≤ ENNReal.ofReal (F * Wg + G * Wf) := by
    apply weightedSemi_le_ofReal
    intro x hx y hy hd hdle
    have hx12 : 0 ≤ x.1 ^ (1 / 2 : ℝ) := by
      have : 0 ≤ x.1 := by linarith [zDist_nonneg x y]
      exact Real.rpow_nonneg this _
    calc x.1 ^ (1 / 2 : ℝ) * |(f * g) x - (f * g) y|
        ≤ x.1 ^ (1 / 2 : ℝ) * (|f x| * |g x - g y| + |g y| * |f x - f y|) :=
          mul_le_mul_of_nonneg_left (hdecomp x y) hx12
      _ = |f x| * (x.1 ^ (1 / 2 : ℝ) * |g x - g y|)
          + |g y| * (x.1 ^ (1 / 2 : ℝ) * |f x - f y|) := by ring
      _ ≤ F * (Wg * zDist x y ^ α) + G * (Wf * zDist x y ^ α) := by
        have hdα : 0 ≤ zDist x y ^ α := Real.rpow_nonneg (zDist_nonneg _ _) _
        exact add_le_add
          (mul_le_mul (abs_le_supNorm hfS hx) (weighted_le_weightedSemi hgW hx hy hd hdle)
            (by positivity) hF0)
          (mul_le_mul (abs_le_supNorm hgS hy) (weighted_le_weightedSemi hfW hx hy hd hdle)
            (by positivity) hG0)
      _ = (F * Wg + G * Wf) * zDist x y ^ α := by ring
  have hsupfg : supNorm Ω (f * g) ≤ supNorm Ω f * supNorm Ω g := by
    calc supNorm Ω (f * g) ≤ ENNReal.ofReal (F * G) := by
          apply supNorm_le_ofReal
          intro x hx
          rw [Pi.mul_apply, abs_mul]
          exact mul_le_mul (abs_le_supNorm hfS hx) (abs_le_supNorm hgS hx) (abs_nonneg _) hF0
      _ = supNorm Ω f * supNorm Ω g := by
          rw [ENNReal.ofReal_mul hF0, ENNReal.ofReal_toReal hfS, ENNReal.ofReal_toReal hgS]
  have hfirst : zSemi α Ω (f * g) ≤ supNorm Ω f * zSemi α Ω g + zSemi α Ω f * supNorm Ω g := by
    calc zSemi α Ω (f * g) = holderSemi β Ω (f * g) + weightedSemi α Ω (f * g) := rfl
      _ ≤ ENNReal.ofReal (F * Hg + G * Hf) + ENNReal.ofReal (F * Wg + G * Wf) := add_le_add hH hW
      _ = ENNReal.ofReal (F * (Hg + Wg) + (Hf + Wf) * G) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ = supNorm Ω f * zSemi α Ω g + zSemi α Ω f * supNorm Ω g := by
          have e1 : zSemi α Ω g = ENNReal.ofReal (Hg + Wg) := by
            rw [ofReal_toReal_add_le hgH hgW]; rfl
          have e2 : zSemi α Ω f = ENNReal.ofReal (Hf + Wf) := by
            rw [ofReal_toReal_add_le hfH hfW]; rfl
          rw [e1, e2, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hF0, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hfS, ENNReal.ofReal_toReal hgS]
  refine ⟨hfirst, ?_⟩
  calc zNorm α Ω (f * g) = supNorm Ω (f * g) + zSemi α Ω (f * g) := rfl
    _ ≤ supNorm Ω f * supNorm Ω g + (supNorm Ω f * zSemi α Ω g + zSemi α Ω f * supNorm Ω g) :=
        add_le_add hsupfg hfirst
    _ ≤ supNorm Ω f * supNorm Ω g + (supNorm Ω f * zSemi α Ω g + zSemi α Ω f * supNorm Ω g)
        + zSemi α Ω f * zSemi α Ω g := le_self_add
    _ = zNorm α Ω f * zNorm α Ω g := by unfold zNorm; ring

/-- Graph node C3X-Z2 (proof L.138): the product rule in `𝒵` on `Δ_J`. For `f, g`
with finite `𝒵`-norm on `Δ_J`: `⟨fg⟩ ≤ ‖f‖₀⟨g⟩ + ⟨f⟩‖g‖₀`, hence `‖fg‖_𝒵 ≤ ‖f‖_𝒵 ‖g‖_𝒵`
(the submultiplicativity of the `𝒵`-norm, "𝒵 is a Banach algebra"). -/
theorem c3xZ2_banachAlgebra (t₀ δ α : ℝ) (f g : ℝ × ℝ → ℝ)
    (hf : zNorm α (sidewaysTriangle t₀ δ) f < ⊤) (hg : zNorm α (sidewaysTriangle t₀ δ) g < ⊤) :
    zSemi α (sidewaysTriangle t₀ δ) (f * g)
        ≤ supNorm (sidewaysTriangle t₀ δ) f * zSemi α (sidewaysTriangle t₀ δ) g
          + zSemi α (sidewaysTriangle t₀ δ) f * supNorm (sidewaysTriangle t₀ δ) g ∧
      zNorm α (sidewaysTriangle t₀ δ) (f * g)
        ≤ zNorm α (sidewaysTriangle t₀ δ) f * zNorm α (sidewaysTriangle t₀ δ) g :=
  zSemi_mul_le α _ f g hf hg

end ZClass
end CriticalCollapse
