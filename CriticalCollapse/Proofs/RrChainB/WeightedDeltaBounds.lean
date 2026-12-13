module

public import CriticalCollapse.Proofs.RrChainB.DeltaCommuted
public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2-I2, equation W (RR-63D-C2 §2.6): the
weighted difference equation can be written entirely in radius derivatives.
This form permits integration of the signed mixed-radius term. -/
theorem rr63Dc2I2_weightedRadiusEquation {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {Lambda eps : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < rE p) :
    partialU D (partialV D (fun q => Real.sqrt (rE q)*scalarDifference phi phiE eps q)) p =
      scalarDifferenceForcing D r rE phi eps p/(2*Real.sqrt (rE p))+
      partialU D (partialV D rE) p*scalarDifference phi phiE eps p/(2*Real.sqrt (rE p))-
      scalarDifference phi phiE eps p*partialU D rE p*partialV D rE p/
        (4*(Real.sqrt (rE p))^3) := by
  rw [rr63Db_weightedWave hs he hp hr]
  have hw := (he.2.2.2.2.2.2 p hp).2.1
  have hsqrt := Real.sq_sqrt hr.le
  have hne : Real.sqrt (rE p) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  congr 1
  congr 1
  field_simp
  rw [hsqrt]
  linear_combination -2*scalarDifference phi phiE eps p*hw

/-- Graph node RR-63-DC2-I2, I4a (RR-63D-C2 §2.6): numerical
majorant for W with the nonpositive mixed radius derivative retained.
The coefficient of that derivative is integrable by radius transport,
so a pointwise lapse estimate is unnecessary in this step. -/
theorem rr63Dc2I2_weightedMajorant {r rE f F p q T M C0 CF E Z : ℝ}
    (hr : 0 < r) (hcomp : r/3 ≤ rE) (hC0 : 0 ≤ C0) (hCF : 0 ≤ CF)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hT : T ≤ 0)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hf : |f| ≤ C0*E*r^3*Z) (hF : |F| ≤ CF*E*r^2*Z)
    (hM : M = F/(2*Real.sqrt rE)+T*f/(2*Real.sqrt rE)-
      f*q*p/(4*(Real.sqrt rE)^3)) :
    |M| ≤ (CF+2*C0)*E*r*Real.sqrt r*Z+
      C0*E*r^2*Real.sqrt r*Z*(-T) := by
  have hrE : 0 < rE := lt_of_lt_of_le (by positivity) hcomp
  have hneg : 0 ≤ -T := neg_nonneg.mpr hT
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsE : 0 < Real.sqrt rE := Real.sqrt_pos.mpr hrE
  have hsq := Real.sq_sqrt hr.le
  have hsqE := Real.sq_sqrt hrE.le
  have hsc : Real.sqrt r ≤ 2*Real.sqrt rE := by
    nlinarith only [hcomp,hsq,hsqE,hs,hsE]
  have hrc : r ≤ 2*Real.sqrt r*Real.sqrt rE := by
    nlinarith only [mul_le_mul_of_nonneg_left hsc hs.le,hsq]
  have hcube : r^3 ≤ 8*r*Real.sqrt r*(Real.sqrt rE)^3 := by
    calc
      _ = r*((Real.sqrt r)^2)^2 := by rw [hsq]; ring
      _ = r*Real.sqrt r*(Real.sqrt r)^3 := by ring
      _ ≤ r*Real.sqrt r*(2*Real.sqrt rE)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsc 3) (by positivity)
      _ = _ := by ring
  have hFb : |F/(2*Real.sqrt rE)| ≤ CF*E*r*Real.sqrt r*Z := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt rE)]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt rE)).2
    have hm := mul_le_mul_of_nonneg_left hrc (show 0 ≤ CF*E*r*Z by positivity)
    nlinarith only [hF,hm]
  have hTb : |T*f/(2*Real.sqrt rE)| ≤ C0*E*r^2*Real.sqrt r*Z*(-T) := by
    rw [abs_div,abs_mul,abs_of_nonpos hT,abs_of_pos (by positivity : 0 < 2*Real.sqrt rE)]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt rE)).2
    have hm := mul_le_mul_of_nonneg_left hrc (show 0 ≤ C0*E*r^2*Z*(-T) by positivity)
    have hh := mul_le_mul_of_nonneg_left hf (neg_nonneg.mpr hT)
    nlinarith only [hh,hm]
  have hpb : |f*q*p| ≤ C0*E*r^3*Z := by
    rw [abs_mul,abs_mul]
    calc
      _ = |f| *(|q| *|p|) := by ring
      _ ≤ |f| *1 := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_le_mul hq hp (abs_nonneg p) zero_le_one]) (abs_nonneg f)
      _ ≤ _ := by simpa using hf
  have hCb : |f*q*p/(4*(Real.sqrt rE)^3)| ≤ 2*C0*E*r*Real.sqrt r*Z := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*(Real.sqrt rE)^3)]
    apply (div_le_iff₀ (by positivity : 0 < 4*(Real.sqrt rE)^3)).2
    have hm := mul_le_mul_of_nonneg_left hcube (show 0 ≤ C0*E*Z by positivity)
    nlinarith only [hpb,hm]
  rw [hM]
  have H := (abs_sub (F/(2*Real.sqrt rE)+T*f/(2*Real.sqrt rE))
    (f*q*p/(4*(Real.sqrt rE)^3))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith only [H,hFb,hTb,hCb]

/-- Graph node RR-63-DC2-I2, I4a (RR-63D-C2 §2.6): recover a first
scalar jet from the weighted derivative and cubic C0 estimate, with a
constant depending only on their two previously fixed coefficients. -/
theorem rr63Dc2I2_firstJetFromWeighted {r rE f z w p C0 CW E Z : ℝ}
    (hr : 0 < r) (hcomp : r/3 ≤ rE) (hC0 : 0 ≤ C0) (hCW : 0 ≤ CW)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hp : |p| ≤ 1)
    (hf : |f| ≤ C0*E*r^3*Z)
    (hw : w = Real.sqrt rE*z+p*f/(2*Real.sqrt rE))
    (hwb : |w| ≤ CW*E*r^2*Real.sqrt r*Z) :
    |z| ≤ (2*CW+2*C0)*E*r^2*Z := by
  have hrE : 0 < rE := lt_of_lt_of_le (by positivity) hcomp
  have hsE : 0 < Real.sqrt rE := Real.sqrt_pos.mpr hrE
  have hs := Real.sqrt_nonneg r
  have hsq := Real.sq_sqrt hr.le
  have hsqE := Real.sq_sqrt hrE.le
  have hsc : Real.sqrt r ≤ 2*Real.sqrt rE := by
    nlinarith only [hcomp,hsq,hsqE,hs,hsE]
  have hw' : 2*rE*z = 2*Real.sqrt rE*w-p*f := by
    field_simp at hw
    rw [hsqE] at hw
    linarith only [hw]
  have hh := abs_sub (2*Real.sqrt rE*w) (p*f)
  rw [← hw'] at hh
  simp only [abs_mul,abs_of_pos hrE,abs_of_nonneg (Real.sqrt_nonneg rE),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  have hwp := mul_le_mul_of_nonneg_left hwb (show 0 ≤ 2*Real.sqrt rE by positivity)
  have hpf := (mul_le_mul_of_nonneg_right hp (abs_nonneg f)).trans (by simpa using hf)
  have hm := mul_le_mul_of_nonneg_left hsc
    (show 0 ≤ 2*Real.sqrt rE*CW*E*r^2*Z by positivity)
  have hmeq : (2*Real.sqrt rE*CW*E*r^2*Z)*(2*Real.sqrt rE) =
      4*rE*CW*E*r^2*Z := by
    calc
      _ = 4*(Real.sqrt rE)^2*CW*E*r^2*Z := by ring
      _ = _ := by rw [hsqE]
  rw [hmeq] at hm
  have hc := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ 3*C0*E*r^2*Z by positivity)
  have hzz : (2*rE)*|z| ≤ (2*rE)*((2*CW+2*C0)*E*r^2*Z) := by
    nlinarith only [hh,hwp,hpf,hm,hc,hsqE,
      show 0 ≤ C0*E*rE*r^2*Z by positivity]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*rE)).mp hzz

end CriticalCollapse.RrChainB
