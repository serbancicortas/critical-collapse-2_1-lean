module

public import CriticalCollapse.Proofs.RrChainB.LogGammaMajorant
public import CriticalCollapse.Proofs.RrChainB.DeltaSystem

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.494–517):
the actual source delta-log-gamma second jet follows from the scalar
and radius majorants. The field equations supply its first derivative
identity; quotient typing and both T=r/r_v estimates are proved inside.
The remaining numerical majorants are explicit analytic suppliers,
not fragments named after graph predecessors. -/
theorem rr63Dc2E2_sourceLogSecond
    {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L eps : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hv : ∀ q ∈ D, 0 < partialV D r q)
    (hve : ∀ q ∈ D, 0 < partialV D rE q)
    {z : ℝ × ℝ} (hz : z ∈ D)
    {U V X H S Q K B CS : ℝ}
    (hr : 0 ≤ r z) (hrU : r z ≤ U) (hr1 : r z ≤ 1)
    (hV : 0 < V) (hX : 1 ≤ X) (hU : U = V*X)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hH2 : X*H^2 = 1)
    (hS : 0 ≤ S) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hCS : 0 ≤ CS) (heps : 0 ≤ eps)
    (hsmall : (r z)^2*S ≤ CS) (hp : 1/4 ≤ partialV D r z)
    (hrr : |partialV D (partialV D r) z| ≤ B*r z*X*S) :
    let Qr := fun q => rE q/partialV D rE q-r q/partialV D r q
    let A := partialV D (scalarDifference phi phiE eps)
    let P := partialV D phiE
    let Ps := partialV D (fun q => (1-eps)*phi q)
    (|Qr z| ≤ B*eps*((r z)^2*U+(r z)^3*S*Q)) →
    (|partialV D Qr z| ≤ B*eps*K*r z/V*Q) →
    (|A z| ≤ B*eps*K*(r z)^2/V*S*H*Q) →
    (|partialV D A z| ≤ B*eps*K^2*r z/V*S*Q) →
    (|P z| ≤ B/V*H) → (|Ps z| ≤ B/V*H) →
    (|partialV D P z| ≤ B*K^2/V^2*H*Q) →
    (|partialV D Ps z| ≤ B*K^2/V^2*H*Q) →
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    |partialV D (partialV D (logarithmicGammaDifference g ge eps)) z| ≤
      (3+8*CS)*(6+B+16*B*CS)^3*eps*K^3/V^2*Q^2 := by
  intro Qr A P Ps hQr hQrv hA hAv hP hPs hPv hPsv g ge
  let T := fun q => r q/partialV D r q
  let BC := 6+B+16*B*CS
  have hBC : 0 ≤ BC := by dsimp [BC]; positivity
  have hBbc : B ≤ BC := by dsimp [BC]; nlinarith only [mul_nonneg hB hCS]
  have h4bc : 4 ≤ BC := by dsimp [BC]; nlinarith only [hB,mul_nonneg hB hCS]
  have htbc : 1+16*B*CS ≤ BC := by dsimp [BC]; linarith only [hB]
  have hU0 : 0 ≤ U := hr.trans hrU
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hp0 := hv z hz
  have hi : (partialV D r z)⁻¹ ≤ 4 := by
    rw [← one_div]
    apply (div_le_iff₀ hp0).mpr
    linarith only [hp]
  have hi0 : 0 ≤ (partialV D r z)⁻¹ := inv_nonneg.mpr hp0.le
  have hi2 : ((partialV D r z)^2)⁻¹ ≤ (4 : ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hi0 hi 2
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hre2 : ContDiffOn ℝ 2 rE D := he.2.2.2.1.of_le (by norm_num)
  have dr := hr2.differentiableOn (by norm_num) z hz
  have dre := hre2.differentiableOn (by norm_num) z hz
  have drv := differentiableWithinAt_partialV hr2 hs.2.1 hz
  have drev := differentiableWithinAt_partialV hre2 hs.2.1 hz
  have dT : DifferentiableWithinAt ℝ T D z := Cont180.dwa_div dr drv hp0.ne'
  have dQr : DifferentiableWithinAt ℝ Qr D z :=
    (Cont180.dwa_div dre drev (hve z hz).ne').sub dT
  have hf : ContDiffOn ℝ 2 (scalarDifference phi phiE eps) D :=
    (he.2.2.2.2.1.of_le (by norm_num)).sub
      (contDiffOn_const.mul (hs.2.2.2.2.1.of_le (by norm_num)))
  have dA : DifferentiableWithinAt ℝ A D z := differentiableWithinAt_partialV hf hs.2.1 hz
  have dP : DifferentiableWithinAt ℝ P D z := differentiableWithinAt_partialV
    (he.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hz
  have dPs : DifferentiableWithinAt ℝ Ps D z := differentiableWithinAt_partialV
    (contDiffOn_const.mul (hs.2.2.2.2.1.of_le (by norm_num)) :
      ContDiffOn ℝ 2 (fun q => (1-eps)*phi q) D) hs.2.1 hz
  have hT : |T z| ≤ BC*r z := by
    change |r z/partialV D r z| ≤ _
    rw [abs_div,abs_of_nonneg hr,abs_of_pos hp0]
    calc
      _ = r z*(partialV D r z)⁻¹ := by ring
      _ ≤ r z*4 := by gcongr
      _ ≤ BC*r z := by nlinarith only [mul_le_mul_of_nonneg_right h4bc hr]
  have hTvId : partialV D T z =
      1-r z*partialV D (partialV D r) z/(partialV D r z)^2 := by
    rw [Cont180.partialV_div' (hs.2.1 z hz) hp0.ne' dr drv]
    field_simp
  have hTv : |partialV D T z| ≤ BC*X := by
    rw [hTvId]
    calc
      _ ≤ 1+|r z*partialV D (partialV D r) z/(partialV D r z)^2| := by
        simpa only [abs_one] using abs_sub (1 : ℝ)
          (r z*partialV D (partialV D r) z/(partialV D r z)^2)
      _ = 1+r z* |partialV D (partialV D r) z| *((partialV D r z)^2)⁻¹ := by
        rw [abs_div,abs_mul,abs_of_nonneg hr,abs_pow,abs_of_pos hp0]
        ring
      _ ≤ 1+r z*(B*r z*X*S)*(4 : ℝ)^2 := by gcongr
      _ = 1+16*B*X*((r z)^2*S) := by ring
      _ ≤ 1+16*B*X*CS := by gcongr
      _ ≤ (1+16*B*CS)*X := by nlinarith only [hX]
      _ ≤ BC*X := by gcongr
  apply rr63Dc2E2_logSecondOnDomain hz (hs.2.1 z hz) dQr dT dA dP dPs
    (fun q hq => rrF1D_logGamma hs he hq (hv q hq).ne' (hve q hq).ne')
    hr hrU hr1 hV hx hU hH hH1 hH2 hS hQ hK hBC hCS heps hsmall
  · exact hQr.trans (by gcongr)
  · exact hQrv.trans (by gcongr)
  · exact hT
  · exact hTv
  · exact hA.trans (by gcongr)
  · exact hAv.trans (by gcongr)
  · exact hP.trans (by gcongr)
  · exact hPs.trans (by gcongr)
  · exact hPv.trans (by gcongr)
  · exact hPsv.trans (by gcongr)

end CriticalCollapse.RrChainB
