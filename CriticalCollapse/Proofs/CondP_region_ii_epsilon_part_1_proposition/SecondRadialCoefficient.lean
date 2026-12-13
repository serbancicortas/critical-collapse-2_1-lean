module

public import CriticalCollapse.Proofs.RiiEps.BondiAlgebra
public import Mathlib
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialLapse

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.RiiEps.PairedProducts. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- Graph node RIIE1-BD (RIIE1-CLOSE, telescoping rule): the source
scalar normalization has a degree-k error bounded by k*epsilon. -/
theorem scalar_rescaling_power {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (k : ℕ) :
    |(1-eps)^k-1| ≤ (k : ℝ)*eps := by
  have hs : 0 ≤ 1-eps := by linarith
  have hs1 : |1-eps| ≤ 1 := by rw [abs_of_nonneg hs]; linarith
  have hh := abs_pow_sub_pow_le (a := 1-eps) (b := (1 : ℝ)) (n := k)
  have hsub : |1-eps-1| = eps := by rw [show 1-eps-1 = -eps by ring,abs_neg,abs_of_nonneg he0]
  simpa only [one_pow,hsub,abs_one,max_eq_right hs1,pow_one,one_mul,mul_one,mul_comm eps] using hh

/-- Graph node RIIE1-BD (RIIE1-CLOSE, telescoping rule): a paired
normalized scalar power has the usual bounded-box polynomial difference
estimate. This works at degree zero too. -/
theorem paired_scalar_power {eps x y P D : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hx : |x| ≤ P) (hy : |y| ≤ P) (hd : |x-(1-eps)*y| ≤ D) (k : ℕ) :
    |x^k-((1-eps)*y)^k| ≤ D*(k : ℝ)*P^(k-1) := by
  have hs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]; linarith
  have hsp : |(1-eps)*y| ≤ P := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg y)).trans (by simpa using hy)
  have hP : 0 ≤ P := (abs_nonneg x).trans hx
  have hD : 0 ≤ D := (abs_nonneg _).trans hd
  exact (abs_pow_sub_pow_le (a := x) (b := (1-eps)*y) (n := k)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg k))
      (pow_le_pow_left₀ (by positivity) (max_le hx hsp) _) (by positivity) (by positivity))

/-- Graph node RIIE1-BD (RIIE1-CLOSE, telescoping rule): a product
g*r^m has a difference bound using only the primary differences of g and r. -/
theorem paired_coefficient_power {gE g rE r G R Dg Dr : ℝ}
    (hgE : |gE| ≤ G) (hg : |g| ≤ G) (hrE : |rE| ≤ R) (hr : |r| ≤ R)
    (hdg : |gE-g| ≤ Dg) (hdr : |rE-r| ≤ Dr) (m : ℕ) :
    |gE*rE^m-g*r^m| ≤ Dg*R^m+G*Dr*(m : ℝ)*R^(m-1) := by
  have hG : 0 ≤ G := (abs_nonneg g).trans hg
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have hDg : 0 ≤ Dg := (abs_nonneg _).trans hdg
  have hDr : 0 ≤ Dr := (abs_nonneg _).trans hdr
  have hdp : |rE^m-r^m| ≤ Dr*(m : ℝ)*R^(m-1) := by
    exact (abs_pow_sub_pow_le (a := rE) (b := r) (n := m)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hdr (Nat.cast_nonneg m))
        (pow_le_pow_left₀ (by positivity) (max_le hrE hr) _) (by positivity) (by positivity))
  calc
    _ = |(gE-g)*r^m+gE*(rE^m-r^m)| := by congr 1; ring
    _ ≤ |gE-g| * |r|^m+|gE| * |rE^m-r^m| := by
      simpa only [abs_mul,abs_pow] using abs_add_le ((gE-g)*r^m) (gE*(rE^m-r^m))
    _ ≤ Dg*R^m+G*(Dr*(m : ℝ)*R^(m-1)) := by
      gcongr
    _ = _ := by ring

/-- Graph node RIIE1-BD (RIIE1-CLOSE, telescoping rule): the complete
degree-(m,k) monomial g*r^m*p^k, with the source scalar rescaling restored.
No epsilon-side second scalar derivative occurs in this estimate. -/
theorem paired_product_power {eps gE g rE r pE p G R P Dg Dr Dp : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hgE : |gE| ≤ G) (hg : |g| ≤ G) (hrE : |rE| ≤ R) (hr : |r| ≤ R)
    (hpE : |pE| ≤ P) (hp : |p| ≤ P)
    (hdg : |gE-g| ≤ Dg) (hdr : |rE-r| ≤ Dr) (hdp : |pE-(1-eps)*p| ≤ Dp)
    (m k : ℕ) :
    |gE*rE^m*pE^k-g*r^m*p^k| ≤
      G*R^m*(Dp*(k : ℝ)*P^(k-1))+
      (Dg*R^m+G*Dr*(m : ℝ)*R^(m-1))*P^k+
      (k : ℝ)*eps*G*R^m*P^k := by
  have hG : 0 ≤ G := (abs_nonneg g).trans hg
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have hP : 0 ≤ P := (abs_nonneg p).trans hp
  have hDg : 0 ≤ Dg := (abs_nonneg _).trans hdg
  have hDr : 0 ≤ Dr := (abs_nonneg _).trans hdr
  have hDp : 0 ≤ Dp := (abs_nonneg _).trans hdp
  have hs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]; linarith
  have hsp : |(1-eps)*p| ≤ P := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg p)).trans (by simpa using hp)
  have hA : |gE*rE^m| ≤ G*R^m := by rw [abs_mul,abs_pow]; gcongr
  have hB : |g*r^m| ≤ G*R^m := by rw [abs_mul,abs_pow]; gcongr
  have hDA := paired_coefficient_power hgE hg hrE hr hdg hdr m
  have hDP := paired_scalar_power he0 he1 hpE hp hdp k
  have hDS := scalar_rescaling_power he0 he1 k
  calc
    _ = |gE*rE^m*(pE^k-((1-eps)*p)^k)+
        (gE*rE^m-g*r^m)*((1-eps)*p)^k+
        ((1-eps)^k-1)*(g*r^m)*p^k| := by
      rw [mul_pow]
      congr 1
      ring
    _ ≤ |gE*rE^m| * |pE^k-((1-eps)*p)^k|+
        |gE*rE^m-g*r^m| * |(1-eps)*p|^k+
        |(1-eps)^k-1| * |g*r^m| * |p|^k := by
      have ht := (abs_add_le
        (gE*rE^m*(pE^k-((1-eps)*p)^k)+(gE*rE^m-g*r^m)*((1-eps)*p)^k)
        (((1-eps)^k-1)*(g*r^m)*p^k)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      simpa only [abs_mul,abs_pow] using ht
    _ ≤ G*R^m*(Dp*(k : ℝ)*P^(k-1))+
        (Dg*R^m+G*Dr*(m : ℝ)*R^(m-1))*P^k+
        ((k : ℝ)*eps)*(G*R^m)*P^k := by gcongr
    _ = _ := by ring

/-- Graph node RIIE1-BD (RIIE1-CLOSE and review C-AQ): telescope
g*r*p*q with the q difference last. Only the background q needs a size
bound; the epsilon-side q enters solely through its sharp paired difference. -/
theorem paired_second_scalar_product {eps gE g rE r pE p qE q G R P Q Dg Dr Dp Dq : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hgE : |gE| ≤ G) (hg : |g| ≤ G) (hrE : |rE| ≤ R) (hr : |r| ≤ R)
    (hpE : |pE| ≤ P) (hp : |p| ≤ P) (hq : |q| ≤ Q)
    (hdg : |gE-g| ≤ Dg) (hdr : |rE-r| ≤ Dr)
    (hdp : |pE-(1-eps)*p| ≤ Dp) (hdq : |qE-(1-eps)*q| ≤ Dq) :
    |gE*rE*pE*qE-g*r*p*q| ≤
      G*R*P*Dq+Q*(G*R*Dp+(Dg*R+G*Dr)*P)+2*eps*G*R*P*Q := by
  have hG : 0 ≤ G := (abs_nonneg g).trans hg
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have hP : 0 ≤ P := (abs_nonneg p).trans hp
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hDg : 0 ≤ Dg := (abs_nonneg _).trans hdg
  have hDr : 0 ≤ Dr := (abs_nonneg _).trans hdr
  have hDp : 0 ≤ Dp := (abs_nonneg _).trans hdp
  have hDq : 0 ≤ Dq := (abs_nonneg _).trans hdq
  have hs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]; linarith
  have hDA : |gE*rE-g*r| ≤ Dg*R+G*Dr := by
    simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,mul_one] using
      paired_coefficient_power hgE hg hrE hr hdg hdr 1
  have hA : |gE*rE| ≤ G*R := by rw [abs_mul]; gcongr
  have hB : |g*r| ≤ G*R := by rw [abs_mul]; gcongr
  have hds : |(1-eps)^2-1| ≤ 2*eps := by
    simpa only [Nat.cast_ofNat] using scalar_rescaling_power he0 he1 2
  calc
    _ = |gE*rE*pE*(qE-(1-eps)*q)+
        (1-eps)*q*(gE*rE*(pE-(1-eps)*p)+(1-eps)*p*(gE*rE-g*r))+
        ((1-eps)^2-1)*(g*r)*p*q| := by congr 1; ring
    _ ≤ |gE*rE| * |pE| * |qE-(1-eps)*q|+
        |1-eps| * |q| * (|gE*rE| * |pE-(1-eps)*p|+
          |1-eps| * |p| * |gE*rE-g*r|)+
        |(1-eps)^2-1| * |g*r| * |p| * |q| := by
      have hsum := abs_add_le
        (gE*rE*(pE-(1-eps)*p)) ((1-eps)*p*(gE*rE-g*r))
      have ht1 := abs_add_le
        (gE*rE*pE*(qE-(1-eps)*q))
        ((1-eps)*q*(gE*rE*(pE-(1-eps)*p)+(1-eps)*p*(gE*rE-g*r)))
      have ht2 := abs_add_le
        (gE*rE*pE*(qE-(1-eps)*q)+
          (1-eps)*q*(gE*rE*(pE-(1-eps)*p)+(1-eps)*p*(gE*rE-g*r)))
        (((1-eps)^2-1)*(g*r)*p*q)
      simp only [abs_mul] at hsum ht1 ht2 ⊢
      nlinarith only [ht1,ht2,mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (abs_nonneg (1-eps)) (abs_nonneg q))]
    _ ≤ G*R*P*Dq+1*Q*(G*R*Dp+1*P*(Dg*R+G*Dr))+
        (2*eps)*(G*R)*P*Q := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedForcing. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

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

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedDampedLapse. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §0): the paired lapse-radius
coefficient cancels one factor of the mixed radius in the propagator.
The remaining power is the common weight for all three background
second-jet contributions. -/
theorem retained_lapse_damped_kernel
    {U s Y a loss eps C Cg Ck r re g ge K : ℝ}
    (hU : 0 < U) (hs : 0 < s) (hs1 : s ≤ 1) (hY : 0 ≤ Y)
    (ha : -1 ≤ a) (heps : 0 ≤ eps) (hC : 1 ≤ C) (hCk : 0 ≤ Ck)
    (hre : |re| ≤ C*s) (hr : |re-r| ≤ C*eps*s^(a+2-loss))
    (hg0 : 0 ≤ g)
    (hg : g ≤ Cg*s^a/(s^(a+2)+Y))
    (hgd : |ge-g| ≤ C*eps*s^(-loss)*|g|)
    (hK : K ≤ Ck*Real.sqrt (s/U)*((s^(a+2)+Y)/(U^(a+2)+Y))^2) :
    K*|ge*re-g*r| ≤
      (2*C^2*Cg*Ck)*eps*
        (U^(-(1/2 : ℝ))*(s^(a+2)+Y)*s^(a+3/2-loss)/(U^(a+2)+Y)^2) := by
  let D := s^(a+2)+Y
  let D0 := U^(a+2)+Y
  have hD : 0 < D := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs _) hY
  have hD0 : 0 < D0 := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) hY
  have hcoeff := retained_lapse_radius_coefficient hC hs hs1 ha heps hre hr hgd
  rw [abs_of_nonneg hg0] at hcoeff
  have hweight : Real.sqrt (s/U)*s^(1-loss)*s^a =
      U^(-(1/2 : ℝ))*s^(a+3/2-loss) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hs.le hU.le,div_eq_mul_inv,← Real.rpow_neg hU.le]
    calc
      (s^(1/2 : ℝ)*U^(-(1/2 : ℝ)))*s^(1-loss)*s^a =
          U^(-(1/2 : ℝ))*(s^(1/2 : ℝ)*s^(1-loss)*s^a) := by ring
      _ = _ := by rw [← Real.rpow_add hs,← Real.rpow_add hs]; congr 2; ring
  calc
    _ ≤ (Ck*Real.sqrt (s/U)*(D/D0)^2)*(2*C^2*eps*s^(1-loss)*g) :=
      mul_le_mul hK hcoeff (abs_nonneg _) (by positivity)
    _ ≤ (Ck*Real.sqrt (s/U)*(D/D0)^2)*(2*C^2*eps*s^(1-loss)*(Cg*s^a/D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)
    _ = (2*C^2*Cg*Ck)*eps*((Real.sqrt (s/U)*s^(1-loss)*s^a)*D/D0^2) := by
      field_simp [hD.ne',hD0.ne']
    _ = _ := by
      rw [hweight]
      change (2*C^2*Cg*Ck)*eps*((U^(-(1/2 : ℝ))*s^(a+3/2-loss))*D/D0^2) =
        (2*C^2*Cg*Ck)*eps*(U^(-(1/2 : ℝ))*D*s^(a+3/2-loss)/D0^2)
      ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Coefficient. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.RiiEps.FirstStripD2

open Set MeasureTheory RiiEps

/-- The coefficient term may use one integrable majorant for the ingoing radius
and lapse errors. The endpoint comparison controls (Y) along the whole segment. -/
theorem d2sharp_ingoing_damping {n x s y Cw loss : ℝ}
    (hn : 4 ≤ n) (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 0 < y) (hCw : 0 < Cw) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    let X := fun z : ℝ => z^h
    let Y := y^(2*n-1)
    y ≤ Cw*s^β →
    (Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2)*s^(a-loss) ≤
      (1+Cw^(2*n-1))*(x^(-(1/2 : ℝ))*(X s+Y)*s^(a+3/2-loss)/(X x+Y)^2) := by
  intro a h β X Y hWidth
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    dsimp [a]
    have hi : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    linarith
  have hh : 23/8 ≤ h := by dsimp only [h]; linarith
  have hβn : β*(2*n-1) = a*h := by
    dsimp [β,a]
    field_simp
  have hsX : X s ≤ s := by
    simpa only [X,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hs hs1 (show 1 ≤ h by linarith)
  have hsY : Y ≤ Cw^(2*n-1)*s := by
    have hi := Real.rpow_le_rpow hy.le hWidth (show 0 ≤ 2*n-1 by linarith)
    rw [Real.mul_rpow hCw.le (by positivity),← Real.rpow_mul hs.le,hβn] at hi
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hp := mul_le_mul ha hh (by norm_num : 0 ≤ (23/8 : ℝ)) (by linarith : 0 ≤ a)
    have hExp : 1 ≤ a*h := by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1 hExp
  have hsum : X s+Y ≤ (1+Cw^(2*n-1))*s := by linarith only [hsX,hsY]
  have hroot : Real.sqrt (s/x) = s^(1/2 : ℝ)*x^(-(1/2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hs.le hx.le,Real.rpow_neg hx.le,div_eq_mul_inv]
  have hpow : s^(1/2 : ℝ)*s^(a-loss)*s = s^(a+3/2-loss) := by
    conv_lhs => arg 2; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs,← Real.rpow_add hs]
    congr 1
    ring
  calc
    _ = (x^(-(1/2 : ℝ))*(X s+Y)*s^(1/2 : ℝ)*s^(a-loss)/(X x+Y)^2)*(X s+Y) := by
      rw [hroot,div_pow]
      ring
    _ ≤ (x^(-(1/2 : ℝ))*(X s+Y)*s^(1/2 : ℝ)*s^(a-loss)/(X x+Y)^2)*
        ((1+Cw^(2*n-1))*s) := by
      apply mul_le_mul_of_nonneg_left hsum
      dsimp [X,Y]
      positivity
    _ = _ := by
      rw [← hpow]
      ring

/-- The corrected background jet envelope gives a (25/4) bound for the full
coefficient contribution, once weighted by the retained lapse moment. -/
theorem d2sharp_coefficient_integral {n loss Cw k : ℝ}
    (hn : 4 ≤ n) (hCw : 0 < Cw) (hk : 0 < k) (hloss : 0 < loss) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    loss ≤ β/8 →
    ∃ C > 0, ∀ u b W A : ℝ, u ≤ b → b < 0 → -u ≤ 1 → 0 < W → W ≤ 1 →
      0 < A → W ≤ Cw*(-b)^β → W ≤ Cw*(-u)^β →
      let Y := W^(2*n-1)
      let X := fun s : ℝ => s^h
      let damp := fun t => (-u)^(-(1/2 : ℝ))*(X (-t)+Y)*(-t)^(a+3/2-loss)/(X (-u)+Y)^2
      let Θ := fun t : ℝ =>
        let s := -t
        let T := X s
        s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/T)^2) +
          if Y < T then T^(-(2 : ℝ))*(k*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
            (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc u b) →
        (∀ t ∈ Icc u b, f t ≤ A*damp t*Θ t) →
        (∫ t in u..b, f t) ≤ C*A*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
  intro a h β hsmall
  have hn0 : 0 < n := by linarith
  have hβ : 0 < β := by linarith only [hloss, hsmall]
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*n)).2
    dsimp [h,a]
    linarith [show 0 ≤ 1/(2*n) by positivity]
  let Q := Cw^(loss/β)*Cw^(n-3-loss/β)/loss
  let C := 1+2*Q+k^(-(1/2 : ℝ))*(2+2*Q)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hQ, show 0 ≤ k^(-(1/2 : ℝ))*(2+2*Q) by positivity]
  refine ⟨C,by linarith,?_⟩
  intro u b W A hub hb hu1 hW hW1 hA hcurve hwidth Y X damp Θ f cf hF
  have hU : 0 < -u := neg_pos.mpr (hub.trans_lt hb)
  have hη' : loss ≤ (23/64 : ℝ) := by linarith
  have hratio : loss/β ≤ n-3 :=
    (div_le_iff₀ hβ).2 (by
      have h := mul_le_mul_of_nonneg_right (show (1/8 : ℝ) ≤ n-3 by linarith) hβ.le
      linarith)
  have hI := retained_lapse_envelope_integral hn hub hb hu1 hW hW1 hCw hCw hk
    hloss hη' hcurve hwidth hratio (fun t => f t/A) (cf.div_const _) (by
      intro t ht
      have hs : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
      have hT : 0 ≤ X (-t) := Real.rpow_nonneg hs.le _
      have hh : X (-t)^(-(2 : ℝ)) = (X (-t))⁻¹^2 := by
        rw [Real.rpow_neg hT,Real.rpow_two,inv_pow]
      have eh : 3-1/(2*n) = h := by dsimp [h,a]; ring
      have H := (div_le_iff₀ hA).2 ((hF t ht).trans_eq
        (show A*damp t*Θ t = (damp t*Θ t)*A by ring))
      simpa only [damp, Θ, hh, X, eh, Y, a] using H)
  have hI' : (∫ t in u..b, f t)/A ≤ (-u)^(-2-loss)+(C-1)*W*(-u)^(-(25/4 : ℝ)) := by
    have eh : 3-1/(2*n) = h := by dsimp [h,a]; ring
    have eC : C-1 = 2*Q+k^(-(1/2 : ℝ))*(2+2*Q) := by dsimp only [C]; ring
    simpa only [intervalIntegral.integral_div, eC, Q, β, eh] using hI
  apply ((div_le_iff₀ hA).1 hI').trans
  have h₁ : 0 ≤ (-u)^(-2-loss) := Real.rpow_nonneg hU.le _
  have h₂ : 0 ≤ W*(-u)^(-(25/4 : ℝ)) := by positivity
  have hle : (-u)^(-2-loss)+(C-1)*W*(-u)^(-(25/4 : ℝ)) ≤
      C*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) h₁,h₂]
  exact (mul_le_mul_of_nonneg_right hle hA.le).trans_eq (by ring)

end CriticalCollapse.Cond.FirstStripD2
