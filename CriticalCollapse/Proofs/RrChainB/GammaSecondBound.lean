module

public import CriticalCollapse.Proofs.RrChainB.GammaSecond

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.519–528): the
three-term exponential expansion, including the square of Xi_v, has
the reviewed weight with loss 2 theta. All constants are numerical;
the actual source uniformity of the displayed majorants is a supplier
obligation, not an additional named predecessor contract. -/
theorem rr63Dc2E2_secondGammaBound
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 g D)
    (hGE : ContDiffOn ℝ 2 ge D)
    (hg : ∀ q ∈ D, 0 < g q) (he : ∀ q ∈ D, 0 < ge q)
    {p : ℝ × ℝ} (hp : p ∈ D)
    {X V s theta eps B M : ℝ} (hX : 1 ≤ X) (hV : 0 < V)
    (ht : 0 < theta) (ht1 : theta ≤ 1)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hB : 0 ≤ B)
    (hgamma : |g p| ≤ B*X^s)
    (hgammav : |partialV D g p| ≤ B*X^s/V)
    (hgammavv : |partialV D (partialV D g) p| ≤ B*X^s/V^2)
    (hXi : |Real.log (ge p)-Real.log (g p)| ≤ B*eps*(1+Real.log X))
    (hXiM : |Real.log (ge p)-Real.log (g p)| ≤ M)
    (hXiv : |partialV D (fun q => Real.log (ge q)-Real.log (g q)) p| ≤ B*eps/V)
    (hXivv : |partialV D (partialV D (fun q => Real.log (ge q)-Real.log (g q))) p| ≤
      B*eps*theta⁻¹^3/V^2*X^(2*theta)) :
    |partialV D (partialV D (fun q => ge q-g q)) p| ≤
      (4+B)*B^2*Real.exp M*eps*theta⁻¹^3/V^2*X^(s+2*theta) := by
  let Xi := fun q => Real.log (ge q)-Real.log (g q)
  let S := X^s
  let Q := X^theta
  let K := theta⁻¹
  let T := B^2*Real.exp M*eps*K^3/V^2*S*Q^2
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hS : 0 ≤ S := Real.rpow_nonneg hx.le _
  have hQ : 1 ≤ Q := Real.one_le_rpow hX ht.le
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hK : 1 ≤ K := (one_le_inv₀ ht).mpr ht1
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hK2 : K ≤ K^2 := by nlinarith only [hK]
  have hK3 : K^2 ≤ K^3 := by nlinarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  have hQ2 : Q ≤ Q^2 := by nlinarith only [hQ]
  have hfac : 1 ≤ K^3*Q^2 := by
    calc
      1 = (1 : ℝ)*1 := by ring
      _ ≤ K^3*Q^2 := mul_le_mul (hK.trans (hK2.trans hK3)) (hQ.trans hQ2)
        (by norm_num) (by positivity)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hEE : Real.exp (Xi p) ≤ Real.exp M :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hXiM)
  have hE : |Real.exp (Xi p)-1| ≤ Real.exp M*B*eps*K*Q := by
    calc
      _ ≤ Real.exp M*|Xi p| := RiEps.exp_sub_one_le_of_abs_le hXiM
      _ ≤ Real.exp M*(B*eps*(1+Real.log X)) := by gcongr
      _ ≤ Real.exp M*(B*eps*(K*Q)) := by
        gcongr
        exact RiEps.one_add_log_le_rpow hX ht ht1
      _ = _ := by ring
  have hXivv' : |partialV D (partialV D Xi) p| ≤ B*eps*K^3/V^2*Q^2 := by
    have hpow : X^(2*theta) = Q^2 := by
      dsimp only [Q]
      rw [show 2*theta = theta*2 by ring,Real.rpow_mul hx.le,Real.rpow_two]
    simpa only [Xi,K,hpow] using hXivv
  have h1 : |partialV D (partialV D g) p*(Real.exp (Xi p)-1)| ≤ T := by
    rw [abs_mul]
    calc
      _ ≤ (B*S/V^2)*(Real.exp M*B*eps*K*Q) := by gcongr
      _ = (B^2*Real.exp M*eps/V^2)*S*(K*Q) := by ring
      _ ≤ (B^2*Real.exp M*eps/V^2)*S*(K^3*Q^2) := by
        gcongr
        exact hK2.trans hK3
      _ = T := by dsimp [T]; ring
  have h2 : |partialV D g p*Real.exp (Xi p)*partialV D Xi p| ≤ T := by
    simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (B*S/V)*Real.exp M*(B*eps/V) := by gcongr
      _ = (B^2*Real.exp M*eps/V^2)*S*1 := by ring
      _ ≤ (B^2*Real.exp M*eps/V^2)*S*(K^3*Q^2) := by gcongr
      _ = T := by dsimp [T]; ring
  have h3 : |g p*Real.exp (Xi p)*partialV D (partialV D Xi) p| ≤ T := by
    simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (B*S)*Real.exp M*(B*eps*K^3/V^2*Q^2) := by gcongr
      _ = T := by dsimp [T]; ring
  have h4 : |g p*Real.exp (Xi p)*(partialV D Xi p)^2| ≤ B*T := by
    simp only [abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (B*S)*Real.exp M*(B*eps/V)^2 := by gcongr
      _ = (B^3*Real.exp M*S/V^2)*eps^2 := by ring
      _ ≤ (B^3*Real.exp M*S/V^2)*eps := by gcongr; nlinarith only [heps,heps1]
      _ ≤ (B^3*Real.exp M*S/V^2)*eps*(K^3*Q^2) :=
        le_mul_of_one_le_right (by positivity) hfac
      _ = B*T := by dsimp [T]; ring
  have H := rr63Dc2E2_secondGammaIdentity hD hG hGE hg he hp
  change partialV D (partialV D (fun q => ge q-g q)) p =
    partialV D (partialV D g) p*(Real.exp (Xi p)-1)+
    2*partialV D g p*Real.exp (Xi p)*partialV D Xi p+
    g p*Real.exp (Xi p)*(partialV D (partialV D Xi) p+(partialV D Xi p)^2) at H
  have h2' : |2*partialV D g p*Real.exp (Xi p)*partialV D Xi p| =
      2*|partialV D g p*Real.exp (Xi p)*partialV D Xi p| := by
    rw [show 2*partialV D g p*Real.exp (Xi p)*partialV D Xi p =
      2*(partialV D g p*Real.exp (Xi p)*partialV D Xi p) by ring,abs_mul]
    norm_num
  have H' : |partialV D (partialV D (fun q => ge q-g q)) p| ≤ (4+B)*T := by
    rw [H,mul_add]
    have h12 := abs_add_le
      (partialV D (partialV D g) p*(Real.exp (Xi p)-1))
      (2*partialV D g p*Real.exp (Xi p)*partialV D Xi p)
    have h34 := abs_add_le (g p*Real.exp (Xi p)*partialV D (partialV D Xi) p)
      (g p*Real.exp (Xi p)*(partialV D Xi p)^2)
    have hall := abs_add_le
      (partialV D (partialV D g) p*(Real.exp (Xi p)-1)+
        2*partialV D g p*Real.exp (Xi p)*partialV D Xi p)
      (g p*Real.exp (Xi p)*partialV D (partialV D Xi) p+
        g p*Real.exp (Xi p)*(partialV D Xi p)^2)
    rw [h2'] at h12
    linarith only [h12,h34,hall,h1,h2,h3,h4]
  have hpow : X^(s+2*theta) = S*Q^2 := by
    dsimp only [S,Q]
    rw [Real.rpow_add hx,show 2*theta = theta*2 by ring,Real.rpow_mul hx.le,Real.rpow_two]
  rw [hpow]
  convert H' using 1
  dsimp only [T,K]
  ring

end CriticalCollapse.RrChainB
