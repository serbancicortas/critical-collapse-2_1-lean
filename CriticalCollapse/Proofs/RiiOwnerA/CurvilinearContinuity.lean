module

public import CriticalCollapse.Proofs.RiiOwnerA.ParametricContinuity

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): affine interpolation stays
in its closed integration interval, including collapsed intervals. -/
lemma affine_interval_mem {a b σ : ℝ} (hab : a ≤ b) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * σ ∈ Icc a b := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) hσ.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hσ.2)]

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): all three moving source
integrals are continuous on a set closed under its curvilinear integration
regions. The proof includes the matching curve where the intervals collapse;
it requires neither a strict corner inequality nor an extension of the integrand. -/
theorem curvilinear_integrals_continuous {S : Set (ℝ × ℝ)}
    {γ χ : ℝ → ℝ} (hγ : Continuous γ) (hχ : Continuous χ)
    (horder : ∀ p ∈ S, p.1 ≤ χ p.2)
    (hrow : ∀ p ∈ S, ∀ t ∈ Icc p.1 (χ p.2), γ t ≤ p.2)
    (hpast : ∀ p ∈ S, ∀ t ∈ Icc p.1 (χ p.2),
      ∀ W ∈ Icc (γ t) p.2, (t, W) ∈ S)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun p => ∫ W in γ p.1..p.2, f (p.1, W)) S ∧
    ContinuousOn (fun p => ∫ t in p.1..χ p.2, f (t, p.2)) S ∧
    ContinuousOn (fun p => ∫ t in p.1..χ p.2, ∫ W in γ t..p.2, f (t, W)) S := by
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcl : Continuous cl := by dsimp [cl]; fun_prop
  have hclI (x : ℝ) : cl x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hflux : ContinuousOn (fun p => ∫ W in γ p.1..p.2, f (p.1, W)) S := by
    apply variable_interval_integral_continuous (hγ.comp continuous_fst).continuousOn continuousOn_snd
    apply hf.comp_continuous (by dsimp [cl]; fun_prop)
    intro z
    have ht : z.1.1.1 ∈ Icc z.1.1.1 (χ z.1.1.2) := ⟨le_rfl, horder z.1 z.1.property⟩
    exact hpast z.1 z.1.property z.1.1.1 ht _
      (affine_interval_mem (hrow z.1 z.1.property _ ht) (hclI z.2))
  have hincoming : ContinuousOn (fun p => ∫ t in p.1..χ p.2, f (t, p.2)) S := by
    apply variable_interval_integral_continuous continuousOn_fst (hχ.comp continuous_snd).continuousOn
    apply hf.comp_continuous (by dsimp [cl]; fun_prop)
    intro z
    have ht := affine_interval_mem (horder z.1 z.1.property) (hclI z.2)
    exact hpast z.1 z.1.property _ ht z.1.1.2 ⟨hrow z.1 z.1.property _ ht, le_rfl⟩
  let t : S × ℝ → ℝ := fun z => z.1.1.1 + (χ z.1.1.2 - z.1.1.1) * cl z.2
  have ht : Continuous t := by unfold t; fun_prop
  have htI (z : S × ℝ) : t z ∈ Icc z.1.1.1 (χ z.1.1.2) :=
    affine_interval_mem (horder z.1 z.1.property) (hclI z.2)
  let F : (S × ℝ) → ℝ → ℝ := fun z σ =>
    f (t z, γ (t z) + (z.1.1.2 - γ (t z)) * cl σ)
  have hF : Continuous F.uncurry := by
    apply hf.comp_continuous (by fun_prop)
    intro z
    exact hpast z.1.1 z.1.1.property _ (htI z.1) _
      (affine_interval_mem (hrow z.1.1 z.1.1.property _ (htI z.1)) (hclI z.2))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (0 : ℝ) 1
  have hinner : Continuous (fun z : S × ℝ => ∫ W in γ (t z)..z.1.1.2, f (t z, W)) := by
    have hc := (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).sub
      (hγ.comp ht)).mul hi
    convert hc using 1
    funext z
    change (∫ W in γ (t z)..z.1.1.2, f (t z, W)) =
      (z.1.1.2 - γ (t z)) * (∫ σ in (0 : ℝ)..1, F z σ)
    have he : (∫ σ in (0 : ℝ)..1, F z σ) =
        ∫ σ in (0 : ℝ)..1, f (t z, γ (t z) + (z.1.1.2 - γ (t z)) * σ) := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      have hσ' : 0 ≤ σ ∧ σ ≤ 1 := by simpa using hσ
      simp only [F, cl, min_eq_right hσ'.2, max_eq_right hσ'.1]
    rw [he]
    have H := intervalIntegral.smul_integral_comp_add_mul (fun W => f (t z, W))
      (a := (0 : ℝ)) (b := 1) (z.1.1.2 - γ (t z)) (γ (t z))
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using H.symm
  have hbulk : ContinuousOn (fun p => ∫ t in p.1..χ p.2, ∫ W in γ t..p.2, f (t, W)) S := by
    apply variable_interval_integral_continuous continuousOn_fst (hχ.comp continuous_snd).continuousOn
    exact hinner
  exact ⟨hflux, hincoming, hbulk⟩

end CriticalCollapse.RiiOwnerA
