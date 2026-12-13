module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripGammaIdentity
public import CriticalCollapse.Proofs.MiscBGB.GammaQuantitative

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 NCData

/-- IIF-GAM radius normalization (II-F-CLOSE section 5):
the sharp radius difference gives the relative radius row and keeps
the epsilon radius positive after a uniform epsilon restriction. -/
theorem iifGam_radius_relative {U a theta Br eps r re : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < theta) (ht1 : 4*theta ≤ 1)
    (ha : 7/8 ≤ a) (hBr : 0 < Br) (he : 0 ≤ eps) (heCut : eps ≤ (6*Br)⁻¹)
    (hr : U/3 ≤ r) (hDiff : |re-r| ≤ Br*eps*U^(a+2-theta)) :
    0 < re ∧ |(re-r)/r| ≤ 3*Br*eps*(1+Real.log (1/U)) := by
  have hr0 : 0 < r := (by positivity : 0 < U/3).trans_le hr
  have hp : U^(a+2-theta) ≤ U := by
    rw [← Real.rpow_one U]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hU hU1 (show (1:ℝ) ≤ a+2-theta by linarith)
  have heR := mul_le_mul_of_nonneg_left heCut hBr.le
  have heq : Br*(6*Br)⁻¹ = 1/6 := by field_simp
  rw [heq] at heR
  have hR := hDiff.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hBr.le he))
  have hsmall := hR.trans (mul_le_mul_of_nonneg_right heR hU.le)
  have hlog : 0 ≤ Real.log (1/U) := Real.log_nonneg ((one_le_div hU).2 hU1)
  refine ⟨by linarith only [hU,hr,(abs_le.mp hsmall).1],?_⟩
  rw [abs_div,abs_of_pos hr0]
  apply (div_le_iff₀ hr0).2
  calc
    |re-r| ≤ Br*eps*U := hR
    _ ≤ Br*eps*(3*r) := mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)
    _ = 3*Br*eps*r := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 1+Real.log (1/U) by linarith only [hlog])
        (show 0 ≤ 3*Br*eps*r by positivity)
      nlinarith only [hh]

/-- IIF-GAM estimate in the common chart (II-F-CLOSE section 5):
the common-chart solution equations and the exact radius identity
supply the bracket identity and the epsilon radial sign. The printed
two-loss estimate follows from the quantitative bracket bound. -/
theorem iifGam_common_chart_estimate {n : ℕ} {Λ a theta eta beta A B M R L Z : ℝ}
    (hΛ : Λ ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (ht : 0 < theta) (ht1 : 4*theta ≤ 1) (he : 0 < eta)
    (he4 : eta ≤ 4) (hZ : 0 ≤ Z) (hte : 4*theta ≤ eta)
    (hwidthExp : 4*theta ≤ beta*(eta/2)) :
    ∃ C > 0, ∀ (D : Set (ℝ × ℝ)) (O r φ Oe re φe : ℝ × ℝ → ℝ)
      (p : ℝ × ℝ) (eps : ℝ),
      IsDoubleNullSolution 2 Λ D O r φ → IsDoubleNullSolution 2 Λ D Oe re φe →
      p ∈ D → p ∈ closure (interior D) →
      0 < r p → 0 < re p → 0 < partialV D r p → 0 < vEpsFactor n eps p.2 →
      0 < |p.1| → |p.1| ≤ 1 → 0 < |p.2| → |p.2| ≤ 1 →
      |p.2| ≤ Z*|p.1|^beta → 0 ≤ eps → eps ≤ 1 →
      eps*(1+Real.log (1/|p.1|)) ≤ L →
      let g := bondiGamma D O r
      let ge := bondiGamma D Oe re
      let rv := partialV D r p
      let ve := vEpsFactor n eps p.2 * partialV D re p
      let P := differenceV D n eps φe (fun q => (1-eps)*φ q) p
      let W := g p * r p / rv
      let kappa := (1+(ge p/g p-1))*(1+(re p-r p)/r p)*
        Real.exp (-(Real.log ve-Real.log rv))-1
      W ≤ A*|p.1|^(a+1)/(|p.1|^(a+2)+|p.2|^(2*(n:ℝ)-1))^2 →
      |Real.log (ge p/g p)| ≤ M*eps*(1+Real.log (1/|p.1|)) →
      |Real.log ve-Real.log rv| ≤ M*eps*(1+Real.log (1/|p.1|)) →
      |(re p-r p)/r p| ≤ R*eps*(1+Real.log (1/|p.1|)) →
      |partialV D φ p| ≤ A*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(a+1)) →
      |P| ≤ B*eps*(|p.1|^(a+1-2*theta)+(1+Real.log (1/|p.2|))*
        |p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)) →
      differenceV D n eps (partialU D re) (partialU D r) p =
        (Λ/2)*g p*r p*rv*
          ((1+(ge p/g p-1))*(1+(re p-r p)/r p)*Real.exp (Real.log ve-Real.log rv)-1) →
      |differenceV D n eps ge g p| ≤ C*eps*(|p.1|^(a-1-eta)+|p.2|^(2*(n:ℝ)-2-eta)*|p.1|^(-a-4)) ∧
      differenceV D n eps ge g p =
        W * (((1+kappa)*(1-eps)^2-1)*(partialV D φ p)^2+
          (1+kappa)*(2*(1-eps)*P*partialV D φ p+P^2)) := by
  let K := Real.exp (2*M*L)*(2*M+R)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C,hC,H⟩ := iifGam_quantitative_bracket hA hB hK hL ht ht1 he he4 hZ hte hwidthExp
  refine ⟨C,hC,?_⟩
  intro D O r φ Oe re φe p eps hs hse hp hi hr hre hv hmu hU hU1 hV hV1 hwidth
    heps heps1 hScale g ge rv ve P W kappa hW hG hRad hR' hφ hP hRadius
  have heV := iifGam_radialSign_from_radiusIdentity hs hse hp hi hΛ hr hre hv hmu hRadius
  have hg : 0 < g p := div_pos (hs.2.2.2.2.2.1 p hp) hv
  have hge : 0 < ge p := div_pos (hse.2.2.2.2.2.1 p hp) heV
  have hve : 0 < ve := mul_pos hmu heV
  have hW0 : 0 ≤ W := (div_pos (mul_pos hg hr) hv).le
  have hk := iifGam_kappa_from_logs hg hge hr hv hve hM hScale hG hRad hR'
  have hd := iifGam_common_chart_identity hs hse hp hr.ne' hv heV hmu
  exact ⟨H |p.1| |p.2| a n eps W (partialV D φ p) P kappa
    (differenceV D n eps ge g p) hU hU1 hV hV1 hwidth heps heps1 hScale hW0 hW hφ hP hk hd,hd⟩

end CriticalCollapse.MiscBGB
