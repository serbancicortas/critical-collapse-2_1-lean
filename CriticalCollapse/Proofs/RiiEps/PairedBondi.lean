module

public import CriticalCollapse.Proofs.RiiEps.PairedProducts
public import CriticalCollapse.Proofs.RiiEps.BondiJets

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (RIIE1-CLOSE, six families): both nontrivial
gamma derivative polynomials have explicit primary-difference majorants.
The mixed term uses only background q and the paired q difference. -/
theorem paired_gamma_majorants {eps gE g rE r pE p qE q G R P Q Dg Dr Dp Dq : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hgE : |gE| ≤ G) (hg : |g| ≤ G) (hrE : |rE| ≤ R) (hr : |r| ≤ R)
    (hpE : |pE| ≤ P) (hp : |p| ≤ P) (hq : |q| ≤ Q)
    (hdg : |gE-g| ≤ Dg) (hdr : |rE-r| ≤ Dr)
    (hdp : |pE-(1-eps)*p| ≤ Dp) (hdq : |qE-(1-eps)*q| ≤ Dq) :
    |gE*rE*pE^2-g*r*p^2| ≤
      G*R*(Dp*2*P)+(Dg*R+G*Dr)*P^2+2*eps*G*R*P^2 ∧
    |gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q)| ≤
      (G*R^2*(Dp*4*P^3)+(Dg*R^2+G*Dr*2*R)*P^4+4*eps*G*R^2*P^4)+
      (G*(Dp*2*P)+Dg*P^2+2*eps*G*P^2)+
      2*(G*R*P*Dq+Q*(G*R*Dp+(Dg*R+G*Dr)*P)+2*eps*G*R*P*Q) := by
  have h1 := paired_product_power he0 he1 hgE hg hrE hr hpE hp hdg hdr hdp 1 2
  have h4 := paired_product_power he0 he1 hgE hg hrE hr hpE hp hdg hdr hdp 2 4
  have h2 := paired_product_power he0 he1 hgE hg hrE hr hpE hp hdg hdr hdp 0 2
  have hm := paired_second_scalar_product he0 he1 hgE hg hrE hr hpE hp hq hdg hdr hdp hdq
  norm_num at h1 h4 h2
  refine ⟨by simpa only [mul_assoc,mul_left_comm,mul_comm] using h1,?_⟩
  have he : gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q) =
      (gE*rE^2*pE^4-g*r^2*p^4)+(gE*pE^2-g*p^2)+2*(gE*rE*pE*qE-g*r*p*q) := by ring
  rw [he]
  have ht := (abs_add_le
    ((gE*rE^2*pE^4-g*r^2*p^4)+(gE*pE^2-g*p^2))
    (2*(gE*rE*pE*qE-g*r*p*q))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  have habs : |(2 : ℝ)*(gE*rE*pE*qE-g*r*p*q)| = 2*|gE*rE*pE*qE-g*r*p*q| := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [habs] at ht
  exact ht.trans (add_le_add (add_le_add h4 h2) (mul_le_mul_of_nonneg_left hm (by norm_num)))

/-- Graph node RIIE1-BD (RIIE1-CLOSE, gammabar families): telescope
the first and second radial equations with their exact Lambda coefficient. -/
theorem paired_gammabar_majorants {eps L gE g rE r pE p G R P Dg Dr Dp : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hgE : |gE| ≤ G) (hg : |g| ≤ G) (hrE : |rE| ≤ R) (hr : |r| ≤ R)
    (hpE : |pE| ≤ P) (hp : |p| ≤ P)
    (hdg : |gE-g| ≤ Dg) (hdr : |rE-r| ≤ Dr) (hdp : |pE-(1-eps)*p| ≤ Dp) :
    |(-L*gE*rE)-(-L*g*r)| ≤ |L| * (Dg*R+G*Dr) ∧
    |(-L*(gE+gE*rE^2*pE^2))-(-L*(g+g*r^2*p^2))| ≤
      |L| * (Dg+G*R^2*(Dp*2*P)+(Dg*R^2+G*Dr*2*R)*P^2+2*eps*G*R^2*P^2) := by
  have hcoef := paired_coefficient_power hgE hg hrE hr hdg hdr 1
  have hprod := paired_product_power he0 he1 hgE hg hrE hr hpE hp hdg hdr hdp 2 2
  norm_num at hcoef hprod
  constructor
  · have he : -L*gE*rE-(-L*g*r) = -L*(gE*rE-g*r) := by ring
    rw [he,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hcoef (abs_nonneg L)
  · have he : -L*(gE+gE*rE^2*pE^2)-(-L*(g+g*r^2*p^2)) =
        -L*((gE-g)+(gE*rE^2*pE^2-g*r^2*p^2)) := by ring
    rw [he,abs_mul,abs_neg]
    have hh := (abs_add_le (gE-g) (gE*rE^2*pE^2-g*r^2*p^2)).trans (add_le_add hdg hprod)
    convert mul_le_mul_of_nonneg_left hh (abs_nonneg L) using 1 <;> ring

/-- Graph node RIIE1-BD (RIIE1-CLOSE, nphi family): a normalized
linear scalar product has no nonlinear rescaling remainder. -/
theorem paired_linear_product {eps AE A xE x S X DA Dx : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hAE : |AE| ≤ S) (hx : |x| ≤ X)
    (hDA : |AE-A| ≤ DA) (hDx : |xE-(1-eps)*x| ≤ Dx) :
    |AE*xE-(1-eps)*A*x| ≤ S*Dx+X*DA := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hAE
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hD : 0 ≤ DA := (abs_nonneg _).trans hDA
  have hD' : 0 ≤ Dx := (abs_nonneg _).trans hDx
  have hs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]; linarith
  calc
    _ = |AE*(xE-(1-eps)*x)+(1-eps)*x*(AE-A)| := by congr 1; ring
    _ ≤ |AE| * |xE-(1-eps)*x|+|1-eps| * |x| * |AE-A| := by
      simpa only [abs_mul] using abs_add_le (AE*(xE-(1-eps)*x)) ((1-eps)*x*(AE-A))
    _ ≤ S*Dx+1*X*DA := by gcongr
    _ = _ := by ring

/-- Graph node RIIE1-BD (review C-EXP; source L.765): the exact nphi
radial polynomial, including the factor 2 from the scalar wave equation,
has a primary-difference majorant. Only background N needs a size bound. -/
theorem paired_null_majorant {eps bE b pE p NE N zE z B P H Z Db Dp DN Dz : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hbE : |bE| ≤ B) (hb : |b| ≤ B) (hp : |p| ≤ P) (hN : |N| ≤ H)
    (hzE : |zE| ≤ Z) (hz : |z| ≤ Z)
    (hDb : |bE-b| ≤ Db) (hDp : |pE-(1-eps)*p| ≤ Dp)
    (hDN : |NE-(1-eps)*N| ≤ DN) (hDz : |zE-z| ≤ Dz) :
    |(bE*pE*zE/4-NE*zE/2)-(1-eps)*(b*p*z/4-N*z/2)| ≤
      (B*Z*Dp+P*(Db*Z+B*Dz))/4+(Z*DN+H*Dz)/2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hZ : 0 ≤ Z := (abs_nonneg _).trans hz
  have hDb0 : 0 ≤ Db := (abs_nonneg _).trans hDb
  have hDz0 : 0 ≤ Dz := (abs_nonneg _).trans hDz
  have hcoef : |bE*zE-b*z| ≤ Db*Z+B*Dz := by
    simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,mul_one] using
      paired_coefficient_power hbE hb hzE hz hDb hDz 1
  have hsize : |bE*zE| ≤ B*Z := by rw [abs_mul]; gcongr
  have hpterm := paired_linear_product he0 he1 hsize hp hcoef hDp
  have hNterm := paired_linear_product he0 he1 hzE hN hDz hDN
  have he : (bE*pE*zE/4-NE*zE/2)-(1-eps)*(b*p*z/4-N*z/2) =
      (bE*zE*pE-(1-eps)*(b*z)*p)/4-(zE*NE-(1-eps)*z*N)/2 := by ring
  rw [he]
  have ht := abs_sub ((bE*zE*pE-(1-eps)*(b*z)*p)/4) ((zE*NE-(1-eps)*z*N)/2)
  norm_num only [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  exact ht.trans (add_le_add (div_le_div_of_nonneg_right hpterm (by norm_num))
    (div_le_div_of_nonneg_right hNterm (by norm_num)))

end CriticalCollapse.RiiEps
