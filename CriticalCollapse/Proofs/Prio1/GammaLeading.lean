module

public import CriticalCollapse.Proofs.Rii283.PreliminaryComparisons
public import CriticalCollapse.Proofs.Prio1.SourceGeometry

@[expose] public section

namespace CriticalCollapse.Prio1

open Set

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): A3 already controls the relative lapse
error at a positive power. The half exponent suffices for an integrable
logarithmic radius error, without the sharper A3 improvement or A2. -/
theorem gammaLeading_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ γ : ℝ × ℝ → ℝ, ∀ p ∈ regionII c Λ uIn,
      |γ p-gammaA c Λ p| ≤ |p.1|^((2-alphaC c)/2)*
        (|p.2|^(c^2)*|p.1|^(-c^2)+|p.1|^(2:ℕ))⁻¹ →
      ∃ e : ℝ, |e| ≤ C*|p.1|^((2-alphaC c)/2) ∧
        γ p = ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|p.1|^(-c^2)+
          |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹*(1+e) := by
  obtain ⟨UG,hUG,CG,hCG,HG⟩ := Rii153.approxGammaAEstimate n hn |Λ| (abs_pos.mpr hΛ.ne)
  let q := (2*(n:ℝ)-1)/(2*n)
  let a := (4:ℝ)^(2*q-1/2)
  let b := |Λ|/(4*(q+2))
  let M := max a b
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL := abs_pos.mpr hΛ.ne
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 < M := ha.trans_le (le_max_left _ _)
  refine ⟨min 1 UG,lt_min one_pos hUG,M+CG,by positivity,?_⟩
  intro c hc uIn huIn γ p hp hA3
  have hc0 : 0 < c^2 := hc ▸ hq
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hc0
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hy : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.2.1]; linarith [hp.1,huIn.1,min_le_left (1:ℝ) UG]
  have huG : -UG ≤ p.1 := by linarith [hp.1,huIn.1,min_le_right (1:ℝ) UG]
  have hcurve : p.1 ≤ RiiX2.curveU |Λ| (c^2) p.2 := by
    rw [← Mixed204.uCurve_eq_curveU hΛ.ne hc0 hp.2.2.2]
    exact (Riixi300.xi_vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1
  obtain ⟨ea,hea,hga⟩ := HG c hc p.1 p.2 huG hp.2.2.2 hcurve
  rw [← Mixed204.gammaA_eq_rii hΛ.ne hc0 hp.2.2.2] at hga
  let β := 2-alphaC c
  have hβ : 0 < β := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hea' : |ea| ≤ CG*|p.1|^(β/2) := by
    have hpw := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : β/2 ≤ β)
    apply (hea.trans_eq ?_).trans (mul_le_mul_of_nonneg_left hpw hCG.le)
    simp only [RiiX2.regionAlpha,alphaC,β]
  let S := |p.2|^(c^2)*|p.1|^(-c^2)
  let Z := |p.1|^(2:ℕ)
  let W := (S+Z)⁻¹
  let g := (a*S+b*Z)⁻¹
  have hS : 0 < S := by dsimp [S]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hden : 0 < a*S+b*Z := by positivity
  have hg : 0 < g := inv_pos.mpr hden
  have hW : 0 < W := by dsimp [W]; positivity
  have hdenM : a*S+b*Z ≤ M*(S+Z) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left a b) hS.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right a b) hZ
    dsimp only [M]
    nlinarith
  have hWG : W ≤ M*g := by
    change W ≤ M/(a*S+b*Z)
    apply (le_div_iff₀ hden).2
    have he : W*(S+Z) = 1 := inv_mul_cancel₀ (by positivity : S+Z ≠ 0)
    have H := mul_le_mul_of_nonneg_left hdenM hW.le
    nlinarith
  have hga' : gammaA c Λ p = g*(1+ea) := by
    simpa only [g,a,b,S,Z,hc,Real.rpow_two,mul_assoc] using hga
  have hA3' : |γ p-gammaA c Λ p| ≤ |p.1|^(β/2)*W := hA3
  have hdiff : |γ p-g| ≤ (M+CG)*|p.1|^(β/2)*g := by
    have haerr : |gammaA c Λ p-g| ≤ g*(CG*|p.1|^(β/2)) := by
      rw [hga',show g*(1+ea)-g = g*ea by ring,abs_mul,abs_of_pos hg]
      exact mul_le_mul_of_nonneg_left hea' hg.le
    have H := (abs_sub_le (γ p) (gammaA c Λ p) g).trans (add_le_add hA3' haerr)
    have HW := mul_le_mul_of_nonneg_left hWG (by positivity : 0 ≤ |p.1|^(β/2))
    nlinarith
  refine ⟨γ p/g-1,?_,?_⟩
  · rw [show γ p/g-1 = (γ p-g)/g by field_simp,abs_div,abs_of_pos hg]
    exact (div_le_iff₀ hg).2 hdiff
  · have heq : γ p = g*(1+(γ p/g-1)) := by field_simp; ring
    simpa only [g,a,b,S,Z,hc,q,mul_assoc] using heq

end CriticalCollapse.Prio1
