module

public import CriticalCollapse.Proofs.MiscBGA.ThetaSource
public import CriticalCollapse.Proofs.MiscBGA.ThetaTransport
public import CriticalCollapse.Proofs.MiscBGA.ThetaEndpoint

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory

/-- Analytic source estimate for Graph node BTHETA: the actual W and BTheta-prime pointwise bounds give the complete
Duhamel integral estimate. All constants, including the comparison-curve
coefficient k and theta, are fixed before epsilon and the endpoints.
Applying the estimate to the background fields requires the full preceding
results. The proof here derives the bounds on the integrated terms. -/
theorem btheta_of_pointwiseBounds {n d k t C : ℝ}
    (hn : 4 ≤ n) (hd : 7/8 ≤ d) (hd1 : d < 1)
    (hk : 0 < k) (ht : 0 < t) (ht1 : t ≤ 1/3) (hC : 0 ≤ C) :
    ∃ M > 0, ∀ eps U V a : ℝ, 0 ≤ eps → 0 < U → U ≤ 1 → 0 < V → V ≤ 1 →
      k*V^(2*n/(d+2)) ≤ a → a ≤ U → ∀ W Theta : ℝ → ℝ,
      (∀ s ∈ Icc a U, W s ≤ C*((s^(d+2)+V^(2*n-1))*s^(d+2)/
        ((U^(d+2)+V^(2*n-1))^2*s))) →
      (∀ s ∈ Icc a U, |Theta s| ≤ C*
        (s^(-2:ℝ)+s^(-(1/2):ℝ)*V^(-3*n)*min 1 ((V^(2*n-1)/s^(d+2))^2)+
          if V^(2*n-1) < s^(d+2) then
            (s^(d+2))⁻¹^2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)*
              (s^(d+1)+s^(-(1/2):ℝ)*V^(n-1)) else 0)) →
      C*eps*(∫ s in a..U, (s/U)^(1/2:ℝ)*W s*thetaEll s*|Theta s|) ≤
        M*eps*thetaEll U*U^(-2:ℝ)+M*eps*V*U^(-9:ℝ) := by
  obtain ⟨M0,hM0,H⟩ := btheta_integratedMajorant hn hd hd1 hk ht ht1
  let M := C^3*M0+1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro eps U V a heps hU hU1 hV hV1 ha haU W Theta hW hTheta
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hell : 0 ≤ thetaEll U := by
    have := Real.log_nonneg (show 1 ≤ 1/U by rw [le_div_iff₀ hU]; simpa using hU1)
    dsimp [thetaEll]; linarith
  let A := 1/(U^(1/2:ℝ)*U^(d+2))
  let B := 2*V^(n-2)/(U^(1/2:ℝ)*(U^(d+2))^2)
  let D := 2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/(U^(1/2:ℝ)*(U^(d+2))^2)
  let E := 2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(2*n-2)/(U^(1/2:ℝ)*(U^(d+2))^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hi := btheta_transportIntegral (f := fun s => (s/U)^(1/2:ℝ)*W s*thetaEll s*|Theta s|)
    (A := C^2*A) (B := C^2*B) (D := C^2*D) (E := C^2*E)
    ha0 haU hU1 hd ht ht1 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun s hs => by
      have hs0 : 0 < s := ha0.trans_le hs.1
      have hells : 0 ≤ thetaEll s := by
        have := Real.log_nonneg (show 1 ≤ 1/s by
          rw [le_div_iff₀ hs0]; simpa using hs.2.trans hU1)
        dsimp [thetaEll]; linarith
      have hb := btheta_sourceMajorant hU hV hs0 hs.2 (by linarith : 0 ≤ d+2) hk hC
        (hW s hs) (hTheta s hs)
      have hm := mul_le_mul_of_nonneg_right hb hells
      dsimp only [A,B,D,E]
      convert hm using 1 <;> ring)
  have hend := H U V a hU hU1 hV hV1 ha
  dsimp only at hend
  have hi' : (∫ s in a..U, (s/U)^(1/2:ℝ)*W s*thetaEll s*|Theta s|) ≤
      C^2*(A*(1+t⁻¹)*thetaEll U*U^(d+1/2)+
      (B+E)*(1+t⁻¹)*a^(-t)/t+D*(1+t⁻¹)*thetaEll U*U^(d+3/2)) := by
    convert hi using 1
    simp only [div_eq_mul_inv]
    ring
  have hi'' := mul_le_mul_of_nonneg_left hend (sq_nonneg C)
  change _ ≤ C^2*(M0*thetaEll U*U^(-2:ℝ)+M0*V*U^(-9:ℝ)) at hi''
  have hfinal := mul_le_mul_of_nonneg_left (hi'.trans hi'') (mul_nonneg hC heps)
  calc
    _ ≤ (C*eps)*(C^2*(M0*thetaEll U*U^(-2:ℝ)+M0*V*U^(-9:ℝ))) := hfinal
    _ ≤ M*eps*thetaEll U*U^(-2:ℝ)+M*eps*V*U^(-9:ℝ) := by
      dsimp only [M]
      nlinarith [mul_nonneg heps (show 0 ≤ thetaEll U*U^(-2:ℝ) by positivity),
        mul_nonneg heps (show 0 ≤ V*U^(-9:ℝ) by positivity)]

/-- Graph node BTHETA,: convert the completed
integral estimate to the RR-O2 section 8 verdict. The new constant is fixed
from M and eta before epsilon, U,V or the integral value. -/
theorem btheta_rrO2_verdict {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 < eta) :
    ∃ N > 0, ∀ eps U V I : ℝ, 0 ≤ eps → 0 < U → U ≤ 1 → 0 ≤ V →
      I ≤ M*eps*thetaEll U*U^(-2:ℝ)+M*eps*V*U^(-9:ℝ) →
      I ≤ N*eps*U^(-2-eta)+N*eps*V*U^(-10:ℝ) := by
  let N := M*(1+eta⁻¹)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hMN : M ≤ N := by
    dsimp [N]
    nlinarith [mul_nonneg hM (inv_nonneg.mpr heta.le)]
  refine ⟨N,hN,?_⟩
  intro eps U V I heps hU hU1 hV hI
  have hell := btheta_logWeight hU hU1 heta
  have hp : U^(-9:ℝ) ≤ U^(-10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
  have hA := mul_le_mul_of_nonneg_left hell (show 0 ≤ M*eps*U^(-2:ℝ) by positivity)
  have heq : (M*eps*U^(-2:ℝ))*((1+eta⁻¹)*U^(-eta)) =
      (M*(1+eta⁻¹))*eps*U^(-2-eta) := by
    rw [show -2-eta=(-2)+(-eta) by ring,Real.rpow_add hU]
    ring
  rw [heq] at hA
  have hAA := mul_le_mul_of_nonneg_right (show M*(1+eta⁻¹) ≤ N by dsimp [N]; linarith)
    (show 0 ≤ eps*U^(-2-eta) by positivity)
  have hB := mul_le_mul_of_nonneg_left hp (show 0 ≤ M*eps*V by positivity)
  have hBB := mul_le_mul_of_nonneg_right hMN (show 0 ≤ eps*V*U^(-10:ℝ) by positivity)
  dsimp only [thetaEll] at hI
  nlinarith only [hI,hA,hAA,hB,hBB]

end CriticalCollapse.MiscBGA
