module

public import CriticalCollapse.Proofs.RrChainB.GammaSecond

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.494–517): all five
terms in the second logarithmic difference have the reviewed weight.
In the source application K=theta inverse, Q=X^theta, H=X^(-1/2),
S=X^(c^2), and U=|u|, V=|v|. These are explicit analytic majorants,
not abbreviated named graph-predecessor conclusions. -/
theorem rr63Dc2E2_logSecondMajorant
    {r U V X H S Q K B CS eps qr qrv t tv a av p ps pv psv ell2 : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (hr1 : r ≤ 1)
    (hV : 0 < V) (hX : 0 < X) (hU : U = V*X)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hH2 : X*H^2 = 1)
    (hS : 0 ≤ S) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hCS : 0 ≤ CS) (heps : 0 ≤ eps)
    (hsmall : r^2*S ≤ CS)
    (hqr : |qr| ≤ B*eps*(r^2*U+r^3*S*Q))
    (hqrv : |qrv| ≤ B*eps*K*r/V*Q)
    (ht : |t| ≤ B*r) (htv : |tv| ≤ B*X)
    (ha : |a| ≤ B*eps*K*r^2/V*S*H*Q)
    (hav : |av| ≤ B*eps*K^2*r/V*S*Q)
    (hp : |p| ≤ B/V*H) (hps : |ps| ≤ B/V*H)
    (hpv : |pv| ≤ B*K^2/V^2*H*Q) (hpsv : |psv| ≤ B*K^2/V^2*H*Q)
    (heq : ell2 = qrv*p^2+2*qr*p*pv+tv*a*(p+ps)+t*av*(p+ps)+t*a*(pv+psv)) :
    |ell2| ≤ (3+8*CS)*B^3*eps*K^3/V^2*Q^2 := by
  have hUp : 0 < U := by rw [hU]; positivity
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hK2 : K ≤ K^2 := by nlinarith only [hK]
  have hK3 : K^2 ≤ K^3 := by nlinarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  have hQ2 : Q ≤ Q^2 := by nlinarith only [hQ]
  have hHsq : H^2 = V/U := by
    apply (eq_div_iff hUp.ne').mpr
    rw [hU]
    linear_combination V*hH2
  have hr2 : r^2 ≤ 1 := by nlinarith only [hr,hr1]
  have hrSU : r^3*S/U ≤ CS := by
    calc
      _ = (r/U)*(r^2*S) := by ring
      _ ≤ 1*CS := mul_le_mul ((div_le_one hUp).mpr hrU) hsmall
        (by positivity) (by norm_num)
      _ = CS := one_mul _
  have hpSum : |p+ps| ≤ 2*(B/V*H) := by
    linarith only [abs_add_le p ps,hp,hps]
  have hpvSum : |pv+psv| ≤ 2*(B*K^2/V^2*H*Q) := by
    linarith only [abs_add_le pv psv,hpv,hpsv]
  let T := B^3*eps*K^3/V^2*Q^2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hfirst : |qrv*p^2| ≤ T := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ (B*eps*K*r/V*Q)*(B/V*H)^2 := by gcongr
      _ = (B^3*eps/V^2)*(K*Q)*(r/U) := by rw [mul_pow,hHsq]; field_simp
      _ ≤ (B^3*eps/V^2)*(K^3*Q^2)*1 := by
        gcongr
        · exact hK2.trans hK3
        · exact (div_le_one hUp).mpr hrU
      _ = T := by dsimp [T]; ring
  have hsecond : |qr*p*pv| ≤ (1+CS)*T := by
    simp only [abs_mul]
    calc
      _ ≤ (B*eps*(r^2*U+r^3*S*Q))*(B/V*H)*(B*K^2/V^2*H*Q) := by gcongr
      _ = (B^3*eps*K^2/V^2)*Q*(r^2+r^3*S/U*Q) := by
        rw [show (B*eps*(r^2*U+r^3*S*Q))*(B/V*H)*(B*K^2/V^2*H*Q) =
          (B^3*eps*K^2/V^3)*Q*(r^2*U+r^3*S*Q)*H^2 by ring]
        rw [hHsq]
        field_simp
      _ ≤ (B^3*eps*K^3/V^2)*Q*(1+CS*Q) := by gcongr
      _ ≤ (B^3*eps*K^3/V^2)*Q*((1+CS)*Q) := by gcongr; linarith only [hQ]
      _ = (1+CS)*T := by dsimp [T]; ring
  have hthird : |tv*a*(p+ps)| ≤ 2*CS*T := by
    simp only [abs_mul]
    calc
      _ ≤ (B*X)*(B*eps*K*r^2/V*S*H*Q)*(2*(B/V*H)) := by gcongr
      _ = 2*(B^3*eps/V^2)*(K*Q)*(r^2*S)*(X*H^2) := by ring
      _ = 2*(B^3*eps/V^2)*(K*Q)*(r^2*S) := by rw [hH2,mul_one]
      _ ≤ 2*(B^3*eps/V^2)*(K^3*Q^2)*CS := by gcongr; exact hK2.trans hK3
      _ = 2*CS*T := by dsimp [T]; ring
  have hfourth : |t*av*(p+ps)| ≤ 2*CS*T := by
    simp only [abs_mul]
    calc
      _ ≤ (B*r)*(B*eps*K^2*r/V*S*Q)*(2*(B/V*H)) := by gcongr
      _ = 2*(B^3*eps/V^2)*(K^2*Q)*(r^2*S)*H := by ring
      _ ≤ 2*(B^3*eps/V^2)*(K^3*Q^2)*CS*1 := by gcongr
      _ = 2*CS*T := by dsimp [T]; ring
  have hfifth : |t*a*(pv+psv)| ≤ 2*CS*T := by
    simp only [abs_mul]
    calc
      _ ≤ (B*r)*(B*eps*K*r^2/V*S*H*Q)*(2*(B*K^2/V^2*H*Q)) := by gcongr
      _ = 2*(B^3*eps*K^3/V^2*Q^2)*(r^3*S/U) := by
        rw [show (B*r)*(B*eps*K*r^2/V*S*H*Q)*(2*(B*K^2/V^2*H*Q)) =
          2*(B^3*eps*K^3/V^3*Q^2)*(r^3*S)*H^2 by ring]
        rw [hHsq]
        field_simp
      _ ≤ 2*(B^3*eps*K^3/V^2*Q^2)*CS := by gcongr
      _ = 2*CS*T := by dsimp [T]; ring
  have h2 : |2*qr*p*pv| = 2*|qr*p*pv| := by
    rw [show 2*qr*p*pv = 2*(qr*p*pv) by ring,abs_mul]
    norm_num
  rw [heq]
  have H1 := abs_add_le (qrv*p^2) (2*qr*p*pv)
  have H2 := abs_add_le (qrv*p^2+2*qr*p*pv) (tv*a*(p+ps))
  have H3 := abs_add_le (qrv*p^2+2*qr*p*pv+tv*a*(p+ps)) (t*av*(p+ps))
  have H4 := abs_add_le (qrv*p^2+2*qr*p*pv+tv*a*(p+ps)+t*av*(p+ps)) (t*a*(pv+psv))
  rw [h2] at H1
  have H : |qrv*p^2+2*qr*p*pv+tv*a*(p+ps)+t*av*(p+ps)+t*a*(pv+psv)| ≤
      (3+8*CS)*T := by linarith only [H1,H2,H3,H4,hfirst,hsecond,hthird,hfourth,hfifth]
  convert H using 1
  dsimp [T]
  ring

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4): apply the five-term
majorant to the actual within-domain second derivative. The first
logarithmic equation is differentiated in the proof; its second-jet
estimate is not assumed. Qr,T,A,P,Ps are the source quantities defined
in that section. Source-family instantiation remains a separate goal. -/
theorem rr63Dc2E2_logSecondOnDomain
    {D : Set (ℝ × ℝ)} {ell Qr T A P Ps : ℝ × ℝ → ℝ}
    {z : ℝ × ℝ} (hz : z ∈ D) (hD : UniqueDiffWithinAt ℝ D z)
    (dQr : DifferentiableWithinAt ℝ Qr D z)
    (dT : DifferentiableWithinAt ℝ T D z)
    (dA : DifferentiableWithinAt ℝ A D z)
    (dP : DifferentiableWithinAt ℝ P D z)
    (dPs : DifferentiableWithinAt ℝ Ps D z)
    (heq : EqOn (partialV D ell)
      (fun q => Qr q*(P q)^2+T q*A q*(P q+Ps q)) D)
    {r U V X H S Q K B CS eps : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (hr1 : r ≤ 1)
    (hV : 0 < V) (hX : 0 < X) (hU : U = V*X)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hH2 : X*H^2 = 1)
    (hS : 0 ≤ S) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hCS : 0 ≤ CS) (heps : 0 ≤ eps)
    (hsmall : r^2*S ≤ CS)
    (hQr : |Qr z| ≤ B*eps*(r^2*U+r^3*S*Q))
    (hQrv : |partialV D Qr z| ≤ B*eps*K*r/V*Q)
    (hT : |T z| ≤ B*r) (hTv : |partialV D T z| ≤ B*X)
    (hA : |A z| ≤ B*eps*K*r^2/V*S*H*Q)
    (hAv : |partialV D A z| ≤ B*eps*K^2*r/V*S*Q)
    (hP : |P z| ≤ B/V*H) (hPs : |Ps z| ≤ B/V*H)
    (hPv : |partialV D P z| ≤ B*K^2/V^2*H*Q)
    (hPsv : |partialV D Ps z| ≤ B*K^2/V^2*H*Q) :
    |partialV D (partialV D ell) z| ≤ (3+8*CS)*B^3*eps*K^3/V^2*Q^2 := by
  apply rr63Dc2E2_logSecondMajorant hr hrU hr1 hV hX hU hH hH1 hH2
    hS hQ hK hB hCS heps hsmall hQr hQrv hT hTv hA hAv hP hPs hPv hPsv
  exact (partialV_congr heq hz).trans (rr63Dc2E2_fiveTerms hD dQr dT dA dP dPs)

end CriticalCollapse.RrChainB
