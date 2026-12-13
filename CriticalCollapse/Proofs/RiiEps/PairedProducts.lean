module

public import CriticalCollapse.Proofs.RiiEps.BondiAlgebra
public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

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

end CriticalCollapse.RiiEps
