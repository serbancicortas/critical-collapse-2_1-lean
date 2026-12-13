module

public import CriticalCollapse.Proofs.Ria279.C2ForcingAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-MAIN, C2a/C2b (C2PHI-I L402–426):
the commuted scalar numerator has the r*T weight before any second
scalar estimate is used. The second form of the incoming E3 bound
absorbs the last term by R*U*Z*V≤1. -/
theorem c2phiMain_secondNumerator {R U V X Z CE CF CM CR Fv rv uvf ruv a rvv b N : ℝ}
    (hR : 0 ≤ R) (hU : 0 ≤ U) (hV : 0 < V) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hCE : 0 ≤ CE) (_hCF : 0 ≤ CF) (hCM : 0 ≤ CM) (hCR : 0 ≤ CR)
    (hZT : Z ≤ X/V) (hsmall : R^2*X ≤ 1) (hsmall2 : R*U*Z*V ≤ 1)
    (hF : |Fv| ≤ CF*R*X/V) (hrv : |rv| ≤ 3/4)
    (huvf : |uvf| ≤ CE*R*Z) (ha : |a| ≤ CE*R^2*Z)
    (hb : |b| ≤ CE*R*Z*V) (hruv : |ruv| ≤ CM*R*X)
    (hrvv : |rvv| ≤ CR*R*X*U/V)
    (he : N = Fv-3*rv*uvf-ruv*a-rvv*b) :
    |N| ≤ (CF+3*CE+CM*CE+CR*CE)*R*X/V := by
  have h1 : |3*rv*uvf| ≤ 3*CE*R*X/V := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    calc
      _ ≤ 3*(3/4)*(CE*R*Z) := by gcongr
      _ ≤ 3*CE*R*Z := by nlinarith only [mul_nonneg (mul_nonneg hCE hR) hZ]
      _ ≤ 3*CE*R*(X/V) := mul_le_mul_of_nonneg_left hZT (by positivity)
      _ = _ := by ring
  have h2 : |ruv*a| ≤ CM*CE*R*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (CM*R*X)*(CE*R^2*Z) := mul_le_mul hruv ha (abs_nonneg _) (by positivity)
      _ = (CM*CE*R*Z)*(R^2*X) := by ring
      _ ≤ (CM*CE*R*Z)*1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ CM*CE*R*(X/V) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hZT (show 0 ≤ CM*CE*R by positivity)
      _ = _ := by ring
  have h3 : |rvv*b| ≤ CR*CE*R*X/V := by
    rw [abs_mul]
    calc
      _ ≤ (CR*R*X*U/V)*(CE*R*Z*V) := mul_le_mul hrvv hb (abs_nonneg _) (by positivity)
      _ = (CR*CE*R*X/V)*(R*U*Z*V) := by field_simp
      _ ≤ (CR*CE*R*X/V)*1 := mul_le_mul_of_nonneg_left hsmall2 (by positivity)
      _ = _ := mul_one _
  rw [he]
  have hsum := abs_sub (Fv-3*rv*uvf-ruv*a) (rvv*b)
  have hsum2 := abs_sub (Fv-3*rv*uvf) (ruv*a)
  have hsum3 := abs_sub Fv (3*rv*uvf)
  calc
    _ ≤ |Fv|+|3*rv*uvf|+|ruv*a|+|rvv*b| := by linarith only [hsum,hsum2,hsum3]
    _ ≤ CF*R*X/V+3*CE*R*X/V+CM*CE*R*X/V+CR*CE*R*X/V :=
      add_le_add (add_le_add (add_le_add hF h1) h2) h3
    _ = _ := by ring

/-- Graph node C2PHI-MAIN, C2b (C2PHI-I L402–426): once C2a
is proved by transport, the exact commuted equation gives the mixed
third scalar estimate without an additional energy argument. -/
theorem c2phiMain_third_of_second {R T H C ru N A B : ℝ}
    (hR : 0 < R) (hT : 0 ≤ T) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hru : |ru| ≤ 3/4) (hN : |N| ≤ H*R*T) (hA : |A| ≤ C*R*T)
    (he : 2*R*B = N-ru*A) :
    |B| ≤ (H+C)*T := by
  have hh := abs_sub N (ru*A)
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < 2*R),abs_mul] at hh
  have hm := mul_le_mul hru hA (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4)
  have hn : 0 ≤ (H+C)*T := by positivity
  have hRT : 0 ≤ C*R*T := by positivity
  have hbound : 2*R*|B| ≤ 2*R*((H+C)*T) := by nlinarith only [hh,hm,hN,hn,hRT,mul_nonneg hR.le hn]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*R)).mp hbound

end CriticalCollapse.Ria279
