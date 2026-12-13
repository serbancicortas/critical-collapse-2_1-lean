module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Cond

/-- Compare two radial first jets at the same double-null point. The
coefficient error multiplies the epsilon radial jet. -/
theorem paired_radial_first_bound {P Q a A f F : ℝ}
    (hP : 1/4 ≤ P) (e : a = P*f) (eE : A = Q*F) :
    |F-f| ≤ 4*(|A-a|+|Q-P| * |F|) := by
  have hP₀ : 0 < P := by linarith
  have eq : P*(F-f) = (A-a)-(Q-P)*F := by rw [e,eE]; ring
  have h := abs_sub (A-a) ((Q-P)*F)
  rw [← eq, abs_mul P, abs_of_pos hP₀, abs_mul (Q-P)] at h
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hP) (abs_nonneg (F-f))]

/-- The inverse second-jet identity controls the difference without
estimating the unperturbed scalar or lapse jets individually. -/
theorem paired_radial_second_bound {P Q r R a A b B f F g G : ℝ}
    (hP : P ∈ Set.Icc (1/4:ℝ) (3/4)) (hQ : Q ∈ Set.Icc (1/4:ℝ) (3/4))
    (e : a = P*f ∧ b = P^2*g+r*f)
    (eE : A = Q*F ∧ B = Q^2*G+R*F) :
    |G-g| ≤ 16*(|B-b|+2*|Q-P| * |G|+|R-r| * |F|+|r| * |F-f|) := by
  have hp₂ : 1/16 ≤ P^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hP.1) (show 0 ≤ P+1/4 by linarith only [hP.1])]
  have hn : 0 ≤ P+Q := by linarith only [hP.1,hQ.1]
  have hsum : P+Q ≤ 2 := by linarith only [hP.2,hQ.2]
  have eq : P^2*(G-g) = (B-b)-(Q-P)*(P+Q)*G-(R-r)*F-r*(F-f) := by
    rw [e.2,eE.2]
    ring
  have h₁ := abs_sub (B-b) ((Q-P)*(P+Q)*G)
  have h₂ := abs_sub ((B-b)-(Q-P)*(P+Q)*G) ((R-r)*F)
  have h₃ := abs_sub ((B-b)-(Q-P)*(P+Q)*G-(R-r)*F) (r*(F-f))
  rw [← eq, abs_mul (P^2), abs_of_nonneg (sq_nonneg P)] at h₃
  simp only [abs_mul, abs_of_nonneg hn] at h₁ h₂ h₃
  have h₄ : |Q-P| * (P+Q)*|G| ≤ 2*|Q-P| * |G| :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg (Q-P))) (abs_nonneg G)).trans_eq (by ring)
  nlinarith only [h₁,h₂,h₃,h₄, mul_nonneg (sub_nonneg.mpr hp₂) (abs_nonneg (G-g))]

/-- Normalize the weights of the first and second paired derivative.
For both the lapse and scalar, the second-order scale is the first-order
scale divided by the absolute outgoing coordinate. -/
theorem paired_radial_bounds {P Q r R a A b B f F g G K e w v : ℝ}
    (hP : P ∈ Set.Icc (1/4:ℝ) (3/4)) (hQ : Q ∈ Set.Icc (1/4:ℝ) (3/4))
    (he : 0 ≤ e) (hw : 0 ≤ w) (hv : 0 < v) (hK : 0 ≤ K)
    (id : a = P*f ∧ b = P^2*g+r*f)
    (idE : A = Q*F ∧ B = Q^2*G+R*F)
    (ha : |A-a| ≤ K*e*w)
    (hb : |B-b| ≤ K*e*w/v)
    (hF : |Q-P| * |F| ≤ K*e*w)
    (hG : |Q-P| * |G| ≤ K*e*w/v)
    (hΔ : |R-r| * |F| ≤ K*e*w/v)
    (hr : |r| ≤ K/v) :
    let C := 64*K+128*K^2
    |F-f| ≤ C*e*w ∧ |G-g| ≤ C*e*w/v := by
  intro C
  have h₁ : |F-f| ≤ 8*K*e*w := by
    calc
      _ ≤ 4*(|A-a|+|Q-P| * |F|) := paired_radial_first_bound hP.1 id.1 idE.1
      _ ≤ 4*(K*e*w+K*e*w) := by gcongr
      _ = _ := by ring
  refine ⟨h₁.trans (by gcongr; dsimp [C]; nlinarith only [hK,sq_nonneg K]), ?_⟩
  calc
    _ ≤ 16*(|B-b|+2*|Q-P| * |G|+|R-r| * |F|+|r| * |F-f|) :=
      paired_radial_second_bound hP hQ id idE
    _ ≤ 16*(K*e*w/v+2*(K*e*w/v)+K*e*w/v+(K/v)*(8*K*e*w)) := by
      rw [mul_assoc (2:ℝ)]
      gcongr
    _ = C*e*w/v := by dsimp [C]; ring

end CriticalCollapse.Cond
