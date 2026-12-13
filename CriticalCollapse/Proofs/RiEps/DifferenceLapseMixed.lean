module

public import CriticalCollapse.Proofs.RiEps.DifferenceLapseSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 2): the mixed
log-lapse difference has its exact scalar-product source. The scaled
scalar difference and the eps(2-eps) term are both retained. -/
theorem lapseDifference_mixed_source
    {D : Set (ℝ × ℝ)} {Lambda eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let DL := fun q => Real.log (OE q)-Real.log (O q)
    let dp := scalarDifference phi phiE eps
    partialU D (partialV D DL) p =
      -(partialU D dp p*partialV D phiE p+
        (1-eps)*partialU D phi p*partialV D dp p-
        eps*(2-eps)*partialU D phi p*partialV D phi p)+
      (Lambda/2)*(OE p-O p) := by
  intro DL dp
  have hL : ContDiffOn ℝ 2 (fun q => Real.log (O q)) D :=
    (hs.2.2.1.of_le (by norm_num)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hLE : ContDiffOn ℝ 2 (fun q => Real.log (OE q)) D :=
    (he.2.2.1.of_le (by norm_num)).log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  have ev : EqOn (partialV D DL)
      (fun q => partialV D (fun q => Real.log (OE q)) q-
        partialV D (fun q => Real.log (O q)) q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq) (hLE.differentiableOn (by norm_num) q hq)
      (hL.differentiableOn (by norm_num) q hq)
  rw [partialU_congr ev hp,partialU_sub (hs.2.1 p hp)
    (differentiableWithinAt_partialV hLE hs.2.1 hp) (differentiableWithinAt_partialV hL hs.2.1 hp)]
  obtain ⟨e1,e2,_,_⟩ := scalarDifference_lapse_jets hs.2.1 hs.2.2.2.2.1 he.2.2.2.2.1 (eps := eps) hp
  change partialU D dp p = _ at e1
  change partialV D dp p = _ at e2
  rw [e1,e2]
  have hw := (hs.2.2.2.2.2.2 p hp).2.2.1
  have hwE := (he.2.2.2.2.2.2 p hp).2.2.1
  nlinarith only [hw,hwE]

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 2): lower scalar
and squared-lapse difference rows bound the mixed lapse source. The
scale A*U^2 keeps its gain before conversion to X/(U^2). -/
theorem lapseDifference_mixed_algebra
    {B U W T A eps theta du pvE pu a pv dO k : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W) (hT : 1 ≤ T)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hA : A*U^2 ≤ B*W^2) (hk : |k| ≤ B)
    (hdu : |du| ≤ B*eps) (hpvE : |pvE| ≤ B/U*W)
    (hpu : |pu| ≤ B/U) (ha : |a| ≤ B*(eps/theta)/U*W*T)
    (hpv : |pv| ≤ B/U*W) (hdO : |dO| ≤ B*(eps/theta)*A*T) :
    |-(du*pvE+(1-eps)*pu*a-eps*(2-eps)*pu*pv)+k*dO| ≤
      (4*B^2+B^3)*(eps/theta)/U^2*W^2*T := by
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  have he' : eps ≤ eps/theta := (le_div_iff₀ ht).2
    (by nlinarith only [mul_nonneg he (sub_nonneg.mpr ht1)])
  have hW2 : W ≤ W^2 := by nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hW)]
  have hUT : U ≤ T := hU1.trans hT
  have hA' : A ≤ B*W^2/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2 hA
  have hdO' : |dO| ≤ B^2*(eps/theta)/U^2*W^2*T := by
    calc
      _ ≤ B*(eps/theta)*A*T := hdO
      _ ≤ B*(eps/theta)*(B*W^2/U^2)*T := by gcongr
      _ = _ := by ring
  have h1e : |1-eps| ≤ 1 := abs_le.mpr ⟨by linarith only [he1],by linarith only [he]⟩
  have h2e : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg he (by linarith only [he1]))]
    nlinarith only [sq_nonneg eps]
  calc
    _ ≤ |du| *|pvE|+|1-eps| *|pu| *|a|+|eps*(2-eps)| *|pu| *|pv|+|k| *|dO| := by
      have h1 := abs_add_le (du*pvE) ((1-eps)*pu*a)
      have h2 := abs_sub (du*pvE+(1-eps)*pu*a) (eps*(2-eps)*pu*pv)
      have h3 := abs_add_le (-(du*pvE+(1-eps)*pu*a-eps*(2-eps)*pu*pv)) (k*dO)
      simp only [abs_mul,abs_neg] at h1 h2 h3 ⊢
      linarith only [h1,h2,h3]
    _ ≤ (B*eps)*(B/U*W)+1*(B/U)*(B*(eps/theta)/U*W*T)+
        (2*eps)*(B/U)*(B/U*W)+B*(B^2*(eps/theta)/U^2*W^2*T) := by gcongr
    _ = B^2*eps/U^2*W*U+B^2*(eps/theta)/U^2*W*T+
        2*B^2*eps/U^2*W+B^3*(eps/theta)/U^2*W^2*T := by field_simp
    _ ≤ B^2*(eps/theta)/U^2*W^2*T+B^2*(eps/theta)/U^2*W^2*T+
        2*B^2*(eps/theta)/U^2*W^2*T+B^3*(eps/theta)/U^2*W^2*T := by
      apply add_le_add (add_le_add (add_le_add (by gcongr) (by gcongr)) ?_) le_rfl
      calc
        _ = 2*B^2*eps/U^2*W*1 := by ring
        _ ≤ _ := by gcongr
    _ = _ := by ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 2): the actual
mixed lapse difference has the eps/theta/(UV) weight from lower scalar
and squared-lapse differences. Its source equation is proved internally. -/
theorem lapseDifference_mixed_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda eps theta : ℝ}
      {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V : ℝ},
      0 < U → U ≤ 1 → 0 < V → V ≤ U →
      0 ≤ eps → eps ≤ 1 → 0 < theta → theta ≤ 1 → |Lambda/2| ≤ B →
      let X := U/V
      let dp := scalarDifference phi phiE eps
      |partialU D dp p| ≤ B*eps → |partialV D phiE p| ≤ B/U*X^(1/2:ℝ) →
      |partialU D phi p| ≤ B/U → |partialV D dp p| ≤ B*(eps/theta)/U*X^(1/2:ℝ)*X^theta →
      |partialV D phi p| ≤ B/U*X^(1/2:ℝ) →
      ∀ A : ℝ, A*U^2 ≤ B*X → |OE p-O p| ≤ B*(eps/theta)*A*X^theta →
      |partialU D (partialV D (fun q => Real.log (OE q)-Real.log (O q))) p| ≤
        C*eps*theta⁻¹/(U*V)*X^theta := by
  let K := 4*B^2+B^3
  let C := 1+K
  have hKC : K ≤ C := by dsimp [C]; linarith only []
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro D Lambda eps theta O r phi OE rE phiE hs he p hp U V hU hU1 hV hVU
    heps heps1 ht ht1 hl X dp hdu hpvE hpu ha hpv A hA hdO
  have hX : 1 ≤ X := (one_le_div hV).2 hVU
  have hX0 : 0 < X := div_pos hU hV
  have hW2 : (X^(1/2:ℝ))^2 = X := by rw [← Real.rpow_mul_natCast hX0.le]; norm_num
  rw [lapseDifference_mixed_source hs he hp]
  have H := lapseDifference_mixed_algebra hB hU hU1
    (Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/2)) (Real.one_le_rpow hX ht.le)
    heps heps1 ht ht1 (by rwa [hW2]) hl hdu hpvE hpu ha hpv hdO
  calc
    _ ≤ K*(eps/theta)/U^2*(X^(1/2:ℝ))^2*X^theta := H
    _ = K*eps*theta⁻¹/(U*V)*X^theta := by rw [hW2]; dsimp [X]; field_simp
    _ ≤ C*eps*theta⁻¹/(U*V)*X^theta := by gcongr

end CriticalCollapse.RiEps
