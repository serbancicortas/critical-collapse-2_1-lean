module

public import CriticalCollapse.Proofs.B03265.CornerRadiusJets

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, corner initialization:
at the normalized centre corner, the actual second and third radius
jets and mixed lapse jet follow from the source edge jets of order two.
In particular no third radius corner bound is an extra analytic input. -/
theorem bnc0903_initial_radius_jets {Λ B : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hcl : D ⊆ closure (interior D))
    (hp : p ∈ D) (hB : 0 ≤ B) (hr0 : r p=0)
    (hU : partialU D r p=-(1/2:ℝ)) (hV : partialV D r p=(1/2:ℝ))
    (hω0 : |Real.log (Ω2 p)| ≤ B)
    (hωU : |partialU D (fun q => Real.log (Ω2 q)) p| ≤ B)
    (hωV : |partialV D (fun q => Real.log (Ω2 q)) p| ≤ B)
    (hωUU : |partialU D (partialU D (fun q => Real.log (Ω2 q))) p| ≤ B)
    (hωVV : |partialV D (partialV D (fun q => Real.log (Ω2 q))) p| ≤ B)
    (hφU : |partialU D φ p| ≤ B) (hφV : |partialV D φ p| ≤ B)
    (hφUU : |partialU D (partialU D φ) p| ≤ B)
    (hφVV : |partialV D (partialV D φ) p| ≤ B) :
    let Z := 1+B+2*B^2+|Λ| * Real.exp B
    (|partialU D (partialU D r) p| ≤ B ∧
      |partialU D (partialV D r) p| ≤ B ∧
      |partialV D (partialV D r) p| ≤ B) ∧
    (|partialU D (partialU D (partialU D r)) p| ≤ Z ∧
      |partialU D (partialU D (partialV D r)) p| ≤ Z ∧
      |partialU D (partialV D (partialV D r)) p| ≤ Z ∧
      |partialV D (partialV D (partialV D r)) p| ≤ Z) ∧
    |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤ Z := by
  intro Z
  have he : |Ω2 p| ≤ Real.exp B := by
    have hh := Real.exp_le_exp.mpr ((le_abs_self _).trans hω0)
    rw [Real.exp_log (hX.2.2.2.2.2.1 p hp)] at hh
    rwa [abs_of_pos (hX.2.2.2.2.2.1 p hp)]
  have hru : |partialU D r p| ≤ (1:ℝ) := by rw [hU]; norm_num
  have hrv : |partialV D r p| ≤ (1:ℝ) := by rw [hV]; norm_num
  have hr : |r p| ≤ (0:ℝ) := by rw [hr0]; norm_num
  have hPure := bnc0903_pureRadius_bounds hX hp hB (by norm_num) (by norm_num) hB
    hωU hωV hru hrv hr hφU hφV
  simp only [mul_one,zero_mul,add_zero] at hPure
  have hMixed := bnc0903_mixedRadius_bound hX hp le_rfl he hr (abs_nonneg Λ)
    (Real.exp_pos B).le (by norm_num)
  simp only [mul_zero,zero_div] at hMixed
  have hPure3 := bnc0903_pureThirdRadius_bounds hX hp hB hB (by norm_num) hB
    (by norm_num) hB hB hωUU hωVV hωU hωV hru hrv hPure.1 hPure.2 hr
    hφU hφV hφUU hφVV
  simp only [mul_one,one_mul,zero_mul,mul_zero,add_zero] at hPure3
  have hMixed3 := bnc0903_mixedThirdRadius_bounds hX hp (abs_nonneg Λ) (Real.exp_pos B).le
    hB (by norm_num) (by norm_num) le_rfl he hr hωU hωV hru hrv
  simp only [mul_zero,zero_add,mul_one] at hMixed3
  have hωmixed := bnc0903_mixedLogLapse_bound hX hp le_rfl he hφU hφV
    (abs_nonneg Λ) (Real.exp_pos B).le hB hB
  have hLa : 0 ≤ |Λ| * Real.exp B := by positivity
  have hPZ : B+B*B+B^2 ≤ Z := by dsimp only [Z]; nlinarith only [hLa]
  have hQZ : |Λ|/2*Real.exp B ≤ Z := by
    dsimp only [Z]; nlinarith only [hLa,hB,sq_nonneg B]
  have hWZ : B*B+|Λ| * Real.exp B/2 ≤ Z := by
    dsimp only [Z]; nlinarith only [hLa,hB,sq_nonneg B]
  have hrv2 : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hX.2.2.2.1 hX.2.1
  have hc := Calc.partialV_partialU_comm hX.2.1 hcl hrv2 hp
  refine ⟨⟨hPure.1,hMixed.trans hB,hPure.2⟩,
    ⟨hPure3.1.trans hPZ,hMixed3.1.trans hQZ,?_,hPure3.2.trans hPZ⟩,
    hωmixed.trans hWZ⟩
  rw [← hc]
  exact hMixed3.2.trans hQZ

end CriticalCollapse.B03265
