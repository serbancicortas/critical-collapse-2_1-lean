module

public import CriticalCollapse.Proofs.RiiEps.PairedProducts

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.2 and RR-O2 §8.3):
expand the full paired forcing, retaining the cubic normalization
and separating the two coefficient differences multiplying the
background second derivative. -/
theorem retained_forcing_decomposition
    {L eps r re ru rue g ge p pe N Ne Q : ℝ} :
    let k := 1-eps
    let dp := pe-k*p
    let dN := Ne-k*N
    let force := fun (radius radiusU gamma scalarRadial scalarU : ℝ) =>
      -(3*L/4)*gamma*scalarRadial-(L/2)*gamma*radius^2*scalarRadial^3+
        3*(radiusU*scalarRadial+scalarU)/(4*radius^2)
    let coeff := fun (radius radiusU gamma : ℝ) => radiusU/(2*radius)+L*gamma*radius
    force re rue ge pe Ne-k*force r ru g p N-(k*(coeff re rue ge-coeff r ru g))*Q =
      (3/4)*((rue*dp+k*p*(rue-ru)+dN)/re^2+
        k*(ru*p+N)*((re^2)⁻¹-(r^2)⁻¹))
      -(3*L/4)*(ge*dp+k*p*(ge-g))
      -(L/2)*(ge*re^2*(pe^3-(k*p)^3)+k^3*p^3*(ge*re^2-g*r^2)-
        eps*(2-eps)*k*g*r^2*p^3)
      -k*(rue/(2*re)-ru/(2*r))*Q-k*L*(ge*re-g*r)*Q := by
  dsimp only
  ring

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.5, incoming radius coefficient):
the paired radius and incoming derivative bounds give the pure
incoming loss in the coefficient multiplying the background
second scalar derivative. -/
theorem retained_incoming_radius_coefficient {C s a loss eps r re ru rue : ℝ}
    (hC : 1 ≤ C) (hs : 0 < s) (hs1 : s ≤ 1) (ha : a ≤ 1) (heps : 0 ≤ eps)
    (hr : s/C ≤ r) (hre : s/C ≤ re) (hru : |ru| ≤ C)
    (hd : |re-r| ≤ C*eps*s^(a+2-loss))
    (hdu : |rue-ru| ≤ C*eps*s^(2-loss)) :
    |rue/(2*re)-ru/(2*r)| ≤ C^4*eps*s^(a-loss) := by
  have hC0 : 0 < C := by linarith
  have hsc : 0 < s/C := div_pos hs hC0
  have hr0 := hsc.trans_le hr
  have hre0 := hsc.trans_le hre
  have hfirst : |rue-ru| /(2*re) ≤ C^2/2*eps*s^(a-loss) := by
    calc
      _ ≤ (C*eps*s^(2-loss))/(2*(s/C)) :=
        (div_le_div_of_nonneg_right hdu (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hre (by norm_num)))
      _ = C^2/2*eps*s^(1-loss) := by
        rw [show 2-loss = (1-loss)+1 by ring,Real.rpow_add hs,Real.rpow_one]
        field_simp [hs.ne',hC0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith))
        (by positivity)
  have hsecond : |ru| *|re-r| /(2*re*r) ≤ C^4/2*eps*s^(a-loss) := by
    have hmul : 2*(s/C)*(s/C) ≤ 2*re*r := by gcongr
    calc
      _ ≤ (C*(C*eps*s^(a+2-loss)))/(2*(s/C)*(s/C)) :=
        (div_le_div_of_nonneg_right
          (mul_le_mul hru hd (abs_nonneg _) hC0.le) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul)
      _ = _ := by
        rw [show a+2-loss = (a-loss)+(2 : ℝ) by ring,Real.rpow_add hs,Real.rpow_two]
        field_simp [hs.ne',hC0.ne']
  have hC24 : C^2 ≤ C^4 := pow_le_pow_right₀ hC (by norm_num)
  calc
    _ = |(rue-ru)/(2*re)-ru*(re-r)/(2*re*r)| := by
      congr 1
      field_simp [hr0.ne',hre0.ne']
      ring
    _ ≤ |(rue-ru)/(2*re)| +|ru*(re-r)/(2*re*r)| := abs_sub _ _
    _ = |rue-ru| /(2*re)+|ru| *|re-r| /(2*re*r) := by
      simp only [abs_div,abs_mul,abs_of_pos hr0,abs_of_pos hre0,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (C^2/2+C^4/2)*eps*s^(a-loss) := (add_le_add hfirst hsecond).trans_eq (by ring)
    _ ≤ _ := by
      gcongr
      linarith

/-- RIIE1-D2SHARP (RR-O2 §8.3(ii)), the lapse part of the
paired transport coefficient keeps the relative background lapse
factor. The two differences share one incoming loss. -/
theorem retained_lapse_radius_coefficient {C s a loss eps r re g ge : ℝ}
    (hC : 1 ≤ C) (hs : 0 < s) (hs1 : s ≤ 1) (ha : -1 ≤ a) (heps : 0 ≤ eps)
    (hre : |re| ≤ C*s) (hd : |re-r| ≤ C*eps*s^(a+2-loss))
    (hg : |ge-g| ≤ C*eps*s^(-loss)*|g|) :
    |ge*re-g*r| ≤ 2*C^2*eps*s^(1-loss)*|g| := by
  have hC0 : 0 ≤ C := by linarith
  have hfirst : |ge-g| *|re| ≤ C^2*eps*s^(1-loss)*|g| := by
    have hm := mul_le_mul hg hre (abs_nonneg _) (show 0 ≤ C*eps*s^(-loss)*|g| by positivity)
    refine hm.trans_eq ?_
    rw [show 1-loss = (-loss)+1 by ring,Real.rpow_add hs,Real.rpow_one]
    ring
  have hsecond : |g| *|re-r| ≤ C^2*eps*s^(1-loss)*|g| := by
    calc
      _ ≤ |g| *(C*eps*s^(a+2-loss)) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ ≤ |g| *(C*eps*s^(1-loss)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)) (by positivity)) (abs_nonneg _)
      _ ≤ _ := by
        have hc : C ≤ C^2 := by nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hC)]
        calc
          _ = C*eps*s^(1-loss)*|g| := by ring
          _ ≤ _ := by gcongr
  calc
    _ = |(ge-g)*re+g*(re-r)| := by congr 1; ring
    _ ≤ |(ge-g)*re| +|g*(re-r)| := abs_add_le _ _
    _ = |ge-g| *|re| +|g| *|re-r| := by rw [abs_mul,abs_mul]
    _ ≤ _ := (add_le_add hfirst hsecond).trans_eq (by ring)

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.5, cubic forcing): the genuine
normalization error is bounded by twice epsilon times the
background cubic majorant. -/
theorem retained_cubic_forcing_bound {eps c ce p pe G P Dc Dp : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hc : |c| ≤ G) (hce : |ce| ≤ G) (hp : |p| ≤ P) (hpe : |pe| ≤ P)
    (hdc : |ce-c| ≤ Dc) (hdp : |pe-(1-eps)*p| ≤ Dp) :
    |ce*pe^3-(1-eps)*c*p^3| ≤ 3*G*Dp*P^2+Dc*P^3+2*eps*G*P^3 := by
  let k := 1-eps
  have hk0 : 0 ≤ k := by dsimp [k]; linarith
  have hk1 : k ≤ 1 := by dsimp [k]; linarith
  have hG := (abs_nonneg _).trans hc
  have hP := (abs_nonneg _).trans hp
  have hDc := (abs_nonneg _).trans hdc
  have hDp := (abs_nonneg _).trans hdp
  have hkp : |k*p| ≤ P := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact (mul_le_mul_of_nonneg_right hk1 (abs_nonneg _)).trans (by simpa using hp)
  have hnorm : |k^3-k| ≤ 2*eps := by
    rw [show k^3-k = -(eps*k*(1+k)) by dsimp [k]; ring,abs_neg,abs_of_nonneg (by positivity)]
    calc
      _ ≤ eps*1*2 := by
        gcongr
        linarith
      _ = _ := by ring
  have hd : |pe^3-(k*p)^3| ≤ Dp*3*P^2 := by
    simpa [k] using paired_scalar_power he0 he1 hpe hp hdp 3
  change |ce*pe^3-k*c*p^3| ≤ _
  calc
    _ = |ce*(pe^3-(k*p)^3)+(ce-c)*(k*p)^3+(k^3-k)*c*p^3| := by congr 1; ring
    _ ≤ |ce| * |pe^3-(k*p)^3|+|ce-c| * |k*p|^3+|k^3-k| * |c| * |p|^3 := by
      let A := ce*(pe^3-(k*p)^3)
      let B := (ce-c)*(k*p)^3
      let D := (k^3-k)*c*p^3
      have h := (abs_add_le (A+B) D).trans (add_le_add (abs_add_le A B) le_rfl)
      simpa only [A,B,D,abs_mul,abs_pow] using
        (show |A+B+D| ≤ |A| + |B| + |D| from h)
    _ ≤ G*(Dp*3*P^2)+Dc*P^3+(2*eps)*G*P^3 := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiiEps
