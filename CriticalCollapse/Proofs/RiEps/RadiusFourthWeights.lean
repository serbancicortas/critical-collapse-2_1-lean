module

public import CriticalCollapse.Proofs.RiEps.GammaMixedSource

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-HU ( §4): all seven products
in twice-differentiated Ray-v have the required V^-3 weight. The scalar
scale is the source U^-1/2 V^-1/2 and no radius lower bound is needed. -/
theorem radiusFourthV_algebra
    {B U V w r p h j a av avv lv lvv lvvv : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hw : 0 ≤ w) (hw2 : w^2 = 1/(U*V))
    (hr : 0 ≤ r) (hrU : r ≤ U) (hp : |p| ≤ 1)
    (hh : |h| ≤ B/V) (hj : |j| ≤ B/V^2)
    (ha : |a| ≤ B*w) (hav : |av| ≤ B*w/V) (havv : |avv| ≤ B*w/V^2)
    (hlv : |lv| ≤ B/V) (hlvv : |lvv| ≤ B/V^2) (hlvvv : |lvvv| ≤ B/V^3) :
    |j*lv+2*h*lvv+p*lvvv-h*a^2-4*p*a*av-2*r*(av^2+a*avv)| ≤
      (B+11*B^2+B^3)/V^3 := by
  have hwV : w^2 ≤ 1/V^2 := by
    rw [hw2]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hVU hV.le]
  have hUw : U*w^2 = 1/V := by rw [hw2]; field_simp
  have h1 : |j*lv| ≤ B^2/V^3 := by
    rw [abs_mul]
    calc
      _ ≤ (B/V^2)*(B/V) := by gcongr
      _ = _ := by ring
  have h2 : |2*h*lvv| ≤ 2*B^2/V^3 := by
    simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B/V)*(B/V^2) := by gcongr
      _ = _ := by ring
  have h3 : |p*lvvv| ≤ B/V^3 := by
    rw [abs_mul]
    calc
      _ ≤ 1*(B/V^3) := by gcongr
      _ = _ := by ring
  have h4 : |h*a^2| ≤ B^3/V^3 := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ (B/V)*(B*w)^2 := by gcongr
      _ = B^3/V*w^2 := by ring
      _ ≤ B^3/V*(1/V^2) := by gcongr
      _ = _ := by ring
  have h5 : |4*p*a*av| ≤ 4*B^2/V^3 := by
    simp only [abs_mul,show |(4:ℝ)| = 4 by norm_num]
    calc
      _ ≤ 4*1*(B*w)*(B*w/V) := by gcongr
      _ = 4*B^2/V*w^2 := by ring
      _ ≤ 4*B^2/V*(1/V^2) := by gcongr
      _ = _ := by ring
  have h6 : |2*r*(av^2+a*avv)| ≤ 4*B^2/V^3 := by
    simp only [abs_mul,abs_of_nonneg hr,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*U*(|av|^2+|a| *|avv|) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow,abs_mul])
      _ ≤ 2*U*((B*w/V)^2+(B*w)*(B*w/V^2)) := by gcongr
      _ = 4*B^2/V^2*(U*w^2) := by ring
      _ = _ := by rw [hUw]; ring
  calc
    _ ≤ |j*lv|+|2*h*lvv|+|p*lvvv|+|h*a^2|+|4*p*a*av|+|2*r*(av^2+a*avv)| := by
      have hA := abs_sub (j*lv+2*h*lvv+p*lvvv-h*a^2-4*p*a*av) (2*r*(av^2+a*avv))
      have hB := abs_sub (j*lv+2*h*lvv+p*lvvv-h*a^2) (4*p*a*av)
      have hC := abs_sub (j*lv+2*h*lvv+p*lvvv) (h*a^2)
      have hD := abs_add_le (j*lv+2*h*lvv) (p*lvvv)
      have hE := abs_add_le (j*lv) (2*h*lvv)
      linarith only [hA,hB,hC,hD,hE]
    _ ≤ B^2/V^3+2*B^2/V^3+B/V^3+B^3/V^3+4*B^2/V^3+4*B^2/V^3 := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
