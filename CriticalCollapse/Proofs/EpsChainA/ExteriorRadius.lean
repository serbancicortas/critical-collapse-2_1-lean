module

public import CriticalCollapse.Proofs.Eps290.InteriorRadius

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set MeasureTheory

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(source L2353–2354), analytic intermediate. The source integrand is bounded
using only the background squared lapse gamma*dV r and radius sizes. The
power perturbation decreases gamma because gamma>=1. -/
theorem exteriorRadiusIntegrand_bound
    {a s Lambda eps C g r rv : ℝ} (ha : a < 0) (hC : 0 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hg : 1 ≤ g) (hrv : 0 ≤ rv)
    (hr : |r| ≤ C*|a|) (hOmega : g*rv ≤ C*|a|^s) :
    |Lambda/2*(2 : ℝ)^(eps*(2-eps))*g^((1-eps)^2)*r*rv| ≤
      (|Lambda| *C^2)*|a|^(s+1) := by
  have hg0 : 0 < g := by linarith
  have hpow : g^((1-eps)^2) ≤ g :=
    Real.rpow_le_self_of_one_le hg (by nlinarith)
  have htwo : (2 : ℝ)^(eps*(2-eps)) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show eps*(2-eps) ≤ 1 by nlinarith [sq_nonneg (eps-1)])
  have hgr : g^((1-eps)^2)*rv ≤ C*|a|^s :=
    (mul_le_mul_of_nonneg_right hpow hrv).trans hOmega
  have hp0 : 0 ≤ g^((1-eps)^2)*rv := by positivity
  calc
    _ = |Lambda|/2*(2 : ℝ)^(eps*(2-eps))*|r| *(g^((1-eps)^2)*rv) := by
      simp only [abs_mul,abs_div,abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        abs_of_nonneg (Real.rpow_nonneg hg0.le _),abs_of_nonneg hrv]
      norm_num
      ring
    _ ≤ |Lambda|/2*2*(C*|a|)*(C*|a|^s) := by gcongr
    _ = (|Lambda| *C^2)*|a|^(s+1) := by
      rw [Real.rpow_add_one (abs_pos.mpr ha.ne).ne']
      ring

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(source L2353–2354), analytic intermediate with the complete displayed
integral and both error bounds. This proves the exterior integration step;
source instantiation of the background size bounds remains separate.
The coefficient is independent of the cone vertex and epsilon. -/
theorem exteriorRadiusTrace_bound
    {a VC V V0 s Lambda eps C CI L eI : ℝ}
    (ha : a < 0) (ha1 : |a| ≤ 1) (hs : s ≤ 1)
    (hC : 0 ≤ C) (hCI : 0 ≤ CI)
    (hV : V ∈ Icc VC V0) (hwidth : V0-VC ≤ L)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (gamma r rv : ℝ → ℝ)
    (hbg : ∀ t ∈ Icc VC V0,
      1 ≤ gamma t ∧ 0 ≤ rv t ∧ |r t| ≤ C*|a| ∧ gamma t*rv t ≤ C*|a|^s)
    (hinterior : |eI| ≤ CI*|a|^2) :
    ∃ eE : ℝ,
      (-1/2+∫ t in VC..V, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
        (gamma t)^((1-eps)^2)*r t*rv t)+eI = -1/2+eE ∧
      |eI| ≤ CI*|a|^2 ∧
      |eE| ≤ (CI+|Lambda| *C^2*L)*|a|^(s+1) := by
  let f := fun t => Lambda/2*(2 : ℝ)^(eps*(2-eps))*
    (gamma t)^((1-eps)^2)*r t*rv t
  have hm : ∀ t ∈ Icc VC V0, |f t| ≤ (|Lambda| *C^2)*|a|^(s+1) := by
    intro t ht
    obtain ⟨hg,hv,hr,hO⟩ := hbg t ht
    exact exteriorRadiusIntegrand_bound ha hC he0 he1 hg hv hr hO
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := VC) (b := V) (C := (|Lambda| *C^2)*|a|^(s+1)) (by
      intro t ht
      rw [uIoc_of_le hV.1] at ht
      simpa only [Real.norm_eq_abs] using hm t ⟨ht.1.le,ht.2.trans hV.2⟩)
  have hb' : |∫ t in VC..V, f t| ≤ (|Lambda| *C^2)*|a|^(s+1)*|V-VC| := by
    simpa only [Real.norm_eq_abs] using hb
  have hlen : |V-VC| ≤ L := by rw [abs_of_nonneg (sub_nonneg.mpr hV.1)]; linarith [hV.2]
  have hi : |a|^(2 : ℕ) ≤ |a|^(s+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne) ha1 (by linarith : s+1 ≤ (2 : ℝ))
  refine ⟨(∫ t in VC..V, f t)+eI,by dsimp only [f]; ring,hinterior,?_⟩
  calc
    _ ≤ |∫ t in VC..V, f t|+|eI| := abs_add_le _ _
    _ ≤ (|Lambda| *C^2)*|a|^(s+1)*L+CI*|a|^(s+1) := by
      apply add_le_add
      · exact hb'.trans (by gcongr)
      · exact hinterior.trans (mul_le_mul_of_nonneg_left hi hCI)
    _ = _ := by ring

end CriticalCollapse.EpsChainA
