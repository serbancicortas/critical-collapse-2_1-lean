module

public import CriticalCollapse.Proofs.Ria279.FifthYoung

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-E, E3c (C2PHI-I L272–275): the original scalar
wave equation recovers the mixed derivative from E0 and E3a, retaining
one radius factor. The coefficient is uniform in d and K. -/
theorem c2phiE_mixed_of_first {r a b m ru rv F C A Z : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hw : 2*r*m+ru*b+rv*a = F) (hF : |F| ≤ 4*C*r^2*Z)
    (ha : |a| ≤ A*r^2*Z) (hb : |b| ≤ A*r^2*Z)
    (hru : |ru| ≤ 3/4) (hrv : |rv| ≤ 3/4) :
    |m| ≤ (4*C+(3/2)*A)*r*Z := by
  have he : 2*r*m = F-(ru*b+rv*a) := by linarith only [hw]
  have hh := abs_sub F (ru*b+rv*a)
  have hs := abs_add_le (ru*b) (rv*a)
  have h₁ := mul_le_mul hru hb (abs_nonneg b) (by norm_num : (0:ℝ) ≤ 3/4)
  have h₂ := mul_le_mul hrv ha (abs_nonneg a) (by norm_num : (0:ℝ) ≤ 3/4)
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < 2*r)] at hh
  simp only [abs_mul] at hs
  have ht : 0 ≤ (4*C+(3/2)*A)*r*Z := by positivity
  have hn := mul_nonneg hr.le (abs_nonneg m)
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith only [hh,hs,h₁,h₂,hF,ht,hn]

end CriticalCollapse.Ria279
