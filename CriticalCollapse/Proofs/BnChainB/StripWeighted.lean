module

public import CriticalCollapse.Proofs.BnChainB.StripPackage

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2), the actual second-strip
u range gives the explicit lower endpoint t0=2^(-1/epsilon_a).
Both boundaries of the closed strip are included. -/
theorem bncdH5_strip_u_range {εa εb ε uIn u : ℝ}
    (hεa : 0 < εa) (hε : ε ∈ Icc εa εb)
    (huIn : -1 < uIn) (hu : u ∈ Icc uIn (Elem.uEps ε)) :
    0 < (2 : ℝ)^(-(1/εa)) ∧
      |u| ∈ Icc ((2 : ℝ)^(-(1/εa))) 1 := by
  have hεpos : 0 < ε := hεa.trans_le hε.1
  have hneg : u < 0 := hu.2.trans_lt (Elem.uEps_neg hεpos)
  obtain ⟨ht,hlo⟩ := Elem.bn01_lower_bound (e2 := εb) hεa
  refine ⟨ht,?_,?_⟩
  · have hh : |Elem.uEps ε| ≤ |u| := by
      rw [abs_of_neg hneg,abs_of_neg (Elem.uEps_neg hεpos)]
      linarith [hu.2]
    exact (hlo ε hε).trans hh
  · rw [abs_of_neg hneg]
    linarith [hu.1]

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, steps 1–6), direct
weighted-to-xi application with the exact sufficient five-way maximum.
The source weighted rows derive the complete unweighted size package;
no separate bound for their derivative sum is assumed. U and w are the
actual source weight values, allowed to vary on the closed slice.
A,K,B,t0,a,n fix the constant before charts and fields are chosen. -/
theorem bncdH5_weighted_chart (n : ℕ) (hn : 4 ≤ n)
    (a A K B t₀ : ℝ) (ha : 0 < a) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (ht₀ : 0 < t₀)
    (s t : Set ℝ) (x Ω r φ U w : ℝ → ℝ)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hm : MapsTo x s t)
    (hΩ : ContDiffOn ℝ 1 Ω t) (hr : ContDiffOn ℝ 1 r t)
    (hφ : ContDiffOn ℝ 1 φ t)
    (hchart : ∀ z ∈ s, K⁻¹ ≤ derivWithin x s z ∧
      derivWithin x s z ≤ K ∧ |iteratedDerivWithin 2 x s z| ≤ K)
    (hgeometry : ∀ y ∈ t, U y ∈ Icc t₀ 1 ∧ |w y| ≤ B)
    (hsource : ∀ y ∈ t,
      (U y)^a/A ≤ Ω y ∧ Ω y ≤ A*(U y)^a ∧ 0 ≤ r y ∧
      |r y-U y/2| ≤ A*(U y)^(a+2) ∧
      |derivWithin r t y| ≤ A*((U y)^(a+2)+|w y|^((2*n : ℕ)-1)) ∧
      |derivWithin φ t y| ≤ A*((U y)^(a+1)+|w y|^((n : ℕ)-1)*(U y)^(-(1/2 : ℝ))) ∧
      |derivWithin (fun v => Real.log (Ω v)) t y| ≤
        A*((U y)^(a+1)+|w y|^((n : ℝ)-1-(n : ℝ)/(a+2)))) :
    let D := A*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a+2))))
    let M := stripConstant A K t₀ a D
    1 ≤ M ∧ ∀ z ∈ s,
      M⁻¹ ≤ Ω (x z)*derivWithin x s z ∧
      Ω (x z)*derivWithin x s z ≤ M ∧
      0 ≤ (r ∘ x) z ∧ (r ∘ x) z ≤ M ∧
      |derivWithin (r ∘ x) s z|+|derivWithin (φ ∘ x) s z|+
      |derivWithin (fun y => Real.log (Ω (x y)*derivWithin x s y)) s z| ≤ M := by
  let D := A*((1+B^((2*n : ℕ)-1))+
    (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
    (1+B^((n : ℝ)-1-(n : ℝ)/(a+2))))
  have hA0 : 0 ≤ A := by linarith
  have hsize : ∀ y ∈ t, t₀^a/A ≤ Ω y ∧ Ω y ≤ A ∧
      0 ≤ r y ∧ r y ≤ 1/2+A ∧
      |derivWithin r t y|+|derivWithin φ t y|+
        |derivWithin (fun v => Real.log (Ω v)) t y| ≤ D := by
    intro y hy
    obtain ⟨hU,hw⟩ := hgeometry y hy
    obtain ⟨hlo,hhi,hr0,hrerr,hR,hP,hL⟩ := hsource y hy
    have hU0 : 0 < U y := ht₀.trans_le hU.1
    have hUa : (U y)^a ≤ 1 := by
      simpa using Real.rpow_le_rpow hU0.le hU.2 ha.le
    have hUa2 : (U y)^(a+2) ≤ 1 := by
      simpa using Real.rpow_le_rpow hU0.le hU.2 (by linarith : 0 ≤ a+2)
    have hrhi := (abs_le.mp hrerr).2
    have herr := mul_le_mul_of_nonneg_left hUa2 hA0
    refine ⟨?_,?_,hr0,by linarith [hU.2],?_⟩
    · exact (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow ht₀.le hU.1 ha.le) hA0).trans hlo
    · exact hhi.trans (by nlinarith)
    · exact bncdH5_weighted_derivatives hn ha hA0 hB ht₀ hU hw hR hP hL
  exact bncdH5_chart_package hA hK ht₀ hs ht hx hm hΩ hr hφ hchart hsize

end CriticalCollapse.BnChainB
