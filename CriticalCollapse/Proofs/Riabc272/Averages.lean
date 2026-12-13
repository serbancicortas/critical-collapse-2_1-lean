module

public import CriticalCollapse.Proofs.Riabc272.Region
public import CriticalCollapse.Proofs.Ri211.EnergyFinite

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Filter Topology MeasureTheory CentreExt Ri211

/--: the outgoing affine-segment average used in
both e_1 and rho-hat. It remains defined on the centre without a quotient. -/
noncomputable def averageV (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ σ in (0:ℝ)..1, f (p.1,p.1+σ*(p.2-p.1))

/--: the incoming affine-segment average appearing
in e_1, oriented from the centre to the point. -/
noncomputable def averageU (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ σ in (0:ℝ)..1, f (p.2-σ*(p.2-p.1),p.2)

/-- Graph node RIA-BC, continuous functionals:
outgoing segment averaging preserves continuity on every triangle-closed set.
Only continuity within that set is required. -/
theorem riaBc_averageV_continuous {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f S) (horder : ∀ p ∈ S, p.1 ≤ p.2)
    (hpast : ∀ p ∈ S, centreTriangle p.1 p.2 ⊆ S) :
    ContinuousOn (averageV f) S := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  have hcl : Continuous clamp := by dsimp [clamp]; fun_prop
  have hclb (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 := by
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let F := fun (p : S) (t : ℝ) => f (p.1.1,p.1.1+clamp t*(p.1.2-p.1.1))
  have hF : Continuous F.uncurry := by
    apply hf.comp_continuous (by dsimp [clamp]; fun_prop)
    intro z
    have hord := horder z.1 z.1.property
    have hb := hclb z.2
    apply hpast z.1 z.1.property
    change z.1.1.1 ≤ z.1.1.1 ∧ z.1.1.1 ≤ z.1.1.1+clamp z.2*(z.1.1.2-z.1.1.1) ∧
      z.1.1.1+clamp z.2*(z.1.1.2-z.1.1.1) ≤ z.1.1.2
    exact ⟨le_rfl,by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hord)],
      by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-clamp z.2) (sub_nonneg.mpr hord)]⟩
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (0:ℝ) 1
  apply continuousOn_iff_continuous_domRestrict.2
  convert hi using 1
  funext p
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
  simp only [F,clamp,min_eq_right ht'.2,max_eq_right ht'.1]

/-- Graph node RIA-BC, continuous functionals:
the same statement for the incoming affine-segment average. -/
theorem riaBc_averageU_continuous {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f S) (horder : ∀ p ∈ S, p.1 ≤ p.2)
    (hpast : ∀ p ∈ S, centreTriangle p.1 p.2 ⊆ S) :
    ContinuousOn (averageU f) S := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  have hcl : Continuous clamp := by dsimp [clamp]; fun_prop
  have hclb (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 := by
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let F := fun (p : S) (t : ℝ) => f (p.1.2-clamp t*(p.1.2-p.1.1),p.1.2)
  have hF : Continuous F.uncurry := by
    apply hf.comp_continuous (by dsimp [clamp]; fun_prop)
    intro z
    have hord := horder z.1 z.1.property
    have hb := hclb z.2
    apply hpast z.1 z.1.property
    change z.1.1.1 ≤ z.1.1.2-clamp z.2*(z.1.1.2-z.1.1.1) ∧
      z.1.1.2-clamp z.2*(z.1.1.2-z.1.1.1) ≤ z.1.1.2 ∧ z.1.1.2 ≤ z.1.1.2
    exact ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-clamp z.2) (sub_nonneg.mpr hord)],
      by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hord)],le_rfl⟩
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (0:ℝ) 1
  apply continuousOn_iff_continuous_domRestrict.2
  convert hi using 1
  funext p
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
  simp only [F,clamp,min_eq_right ht'.2,max_eq_right ht'.1]

/-- Graph node RIA-BC, centre values: at the centre,
both segment averages take the centre value of their integrand. -/
theorem riaBc_averages_centre (f : ℝ × ℝ → ℝ) (t : ℝ) :
    averageV f (t,t) = f (t,t) ∧ averageU f (t,t) = f (t,t) := by
  simp [averageV,averageU]

/-- Graph node RIA-BC, source quotient: away from the
centre the outgoing average equals the ordinary integral divided by v-u. -/
theorem riaBc_averageV_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 < p.2) :
    averageV f p = (∫ t in p.1..p.2, f (p.1,t))/(p.2-p.1) := by
  have h := intervalIntegral.integral_comp_add_mul (fun t => f (p.1,t))
    (a := (0:ℝ)) (b := 1) (c := p.2-p.1) (sub_pos.mpr hp).ne' p.1
  simpa only [averageV,mul_comm,mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul,inv_mul_eq_div] using h

/-- Graph node RIA-BC, source quotient: the analogous
identity for the incoming segment average. -/
theorem riaBc_averageU_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 < p.2) :
    averageU f p = (∫ t in p.1..p.2, f (t,p.2))/(p.2-p.1) := by
  have h := intervalIntegral.integral_comp_sub_mul (fun t => f (t,p.2))
    (a := (0:ℝ)) (b := 1) (c := p.2-p.1) (sub_pos.mpr hp).ne' p.2
  simpa only [averageU,mul_comm,mul_zero,sub_zero,mul_one,sub_sub_cancel,smul_eq_mul,inv_mul_eq_div] using h

end CriticalCollapse.Riabc272
