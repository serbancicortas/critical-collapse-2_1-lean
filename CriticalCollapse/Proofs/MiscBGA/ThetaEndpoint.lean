module

public import CriticalCollapse.Proofs.MiscBGA.ThetaIntegral

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory

/-- Graph node BTHETA: the
actual lower comparison-curve endpoint pays for the logarithmic integral.
The constant depends on its fixed coefficient k and theta, before U,V,a. -/
theorem btheta_lowerEndpoint {n d k t V a : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hV : 0 < V)
    (ha : k*V^(2*n/(d+2)) ≤ a) :
    a^(-t) ≤ k^(-t)*V^(-(2*n*t/(d+2))) := by
  have h := Real.rpow_le_rpow_of_nonpos
    (show 0 < k*V^(2*n/(d+2)) by positivity) ha (neg_nonpos.mpr ht.le)
  rw [Real.mul_rpow hk.le (by positivity), ← Real.rpow_mul hV.le] at h
  convert h using 2
  congr 1
  ring

private theorem theta_ratioPower {U : ℝ} (hU : 0 < U) (p a b : ℝ) :
    U^p/(U^a*(U^b)^2)=U^(p-a-2*b) := by
  rw [show p-a-2*b=p-(a+b*2) by ring, Real.rpow_sub hU,
    Real.rpow_add hU, Real.rpow_mul hU.le, Real.rpow_two]

private theorem theta_inversePower {U : ℝ} (hU : 0 < U) (a b : ℝ) :
    1/(U^a*(U^b)^2)=U^(-a-2*b) := by
  simpa only [Real.rpow_zero, zero_sub] using theta_ratioPower hU 0 a b

/-- Graph node BTHETA: all four integrated
monomials are bounded by one endpoint-log term plus three terms V U^-9.
Every coefficient is fixed before the endpoints, epsilon and initial cone.
This includes the full lower-curve coefficient k, with no normalization k=1. -/
theorem btheta_integratedMajorant {n d k t : ℝ}
    (hn : 4 ≤ n) (hd : 7/8 ≤ d) (hd1 : d < 1)
    (hk : 0 < k) (ht : 0 < t) (ht1 : t ≤ 1/3) :
    ∃ M > 0, ∀ U V a : ℝ, 0 < U → U ≤ 1 → 0 < V → V ≤ 1 →
      k*V^(2*n/(d+2)) ≤ a →
      let L := 1+t⁻¹
      let Z := (k*V^(2*n/(d+2)))^(-(1/2):ℝ)
      let T := U^(1/2:ℝ)*(U^(d+2))^2
      (1/(U^(1/2:ℝ)*U^(d+2)))*L*thetaEll U*U^(d+1/2)+
        (2*V^(n-2)/T+2*Z*V^(2*n-2)/T)*L*a^(-t)/t+
        (2*Z*V^(n-1)/T)*L*thetaEll U*U^(d+3/2) ≤
      M*thetaEll U*U^(-2:ℝ)+M*V*U^(-9:ℝ) := by
  let L := 1+t⁻¹
  let Kb := 2*L*k^(-t)/t
  let Kc := 2*L^2*k^(-(1/2):ℝ)
  let Ke := 2*L*k^(-(1/2)-t)/t
  let M := L+Kb+Kc+Ke
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 ≤ Kb := by dsimp [Kb]; positivity
  have hc : 0 ≤ Kc := by dsimp [Kc]; positivity
  have he : 0 ≤ Ke := by dsimp [Ke]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro U V a hU hU1 hV hV1 ha
  dsimp only
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hell : 0 ≤ thetaEll U := by
    have := Real.log_nonneg (show 1 ≤ 1/U by rw [le_div_iff₀ hU]; simpa using hU1)
    dsimp [thetaEll]; linarith
  have hellB : thetaEll U ≤ L*U^(-t) := btheta_logWeight hU hU1 ht
  have haB := btheta_lowerEndpoint hk ht hV ha
  obtain ⟨mB,mC,mE,mU,-⟩ := btheta_exponentMargins hn hd hd1 ht1
  have hUexp : d+3+t ≤ 9 := by linarith
  have hPB := btheta_absorbPowers hU hU1 hV hV1 mB mU.le
  have hPC := btheta_absorbPowers hU hU1 hV hV1 mC.le hUexp
  have hPE := btheta_absorbPowers hU hU1 hV hV1 mE mU.le
  have hZ : (k*V^(2*n/(d+2)))^(-(1/2):ℝ) =
      k^(-(1/2):ℝ)*V^(-(n/(d+2))) := by
    rw [Real.mul_rpow hk.le (by positivity), ← Real.rpow_mul hV.le]
    congr 2
    ring
  have hT : 1/(U^(1/2:ℝ)*(U^(d+2))^2)=U^(-(2*d+9/2)) := by
    rw [theta_inversePower hU]
    congr 1
    ring
  have hA : (1/(U^(1/2:ℝ)*U^(d+2)))*L*thetaEll U*U^(d+1/2) =
      L*thetaEll U*U^(-2:ℝ) := by
    have hp : U^(d+1/2)=U^(-2:ℝ)*(U^(1/2:ℝ)*U^(d+2)) := by
      rw [← Real.rpow_add hU, ← Real.rpow_add hU]
      congr 1
      ring
    rw [hp]
    field_simp
  have hB : (2*V^(n-2)/(U^(1/2:ℝ)*(U^(d+2))^2))*L*a^(-t)/t ≤
      Kb*V*U^(-9:ℝ) := by
    calc
      _ ≤ (2*V^(n-2)/(U^(1/2:ℝ)*(U^(d+2))^2))*L*
          (k^(-t)*V^(-(2*n*t/(d+2))))/t := by gcongr
      _ = Kb*(V^(n-2-2*n*t/(d+2))*U^(-(2*d+9/2))) := by
        rw [show n-2-2*n*t/(d+2)=(n-2)+(-(2*n*t/(d+2))) by ring, Real.rpow_add hV]
        dsimp only [Kb]
        rw [div_eq_mul_one_div (2*V^(n-2)) _,hT]
        ring
      _ ≤ Kb*(V*U^(-9:ℝ)) := mul_le_mul_of_nonneg_left hPB hb
      _ = _ := by ring
  have hC : (2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/
      (U^(1/2:ℝ)*(U^(d+2))^2))*L*thetaEll U*U^(d+3/2) ≤ Kc*V*U^(-9:ℝ) := by
    calc
      _ ≤ (2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/
          (U^(1/2:ℝ)*(U^(d+2))^2))*L*(L*U^(-t))*U^(d+3/2) := by gcongr
      _ = Kc*(V^(n-1-n/(d+2))*U^(-(d+3+t))) := by
        rw [hZ,div_eq_mul_one_div (2*(k^(-(1/2):ℝ)*V^(-(n/(d+2))))*V^(n-1)) _,hT]
        dsimp only [Kc]
        conv_rhs => rw [show n-1-n/(d+2)=(-(n/(d+2)))+(n-1) by ring,Real.rpow_add hV,
          show -(d+3+t)=-(2*d+9/2)+(-t)+(d+3/2) by ring,
          Real.rpow_add hU,Real.rpow_add hU]
        ring
      _ ≤ Kc*(V*U^(-9:ℝ)) := mul_le_mul_of_nonneg_left hPC hc
      _ = _ := by ring
  have hE : (2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(2*n-2)/
      (U^(1/2:ℝ)*(U^(d+2))^2))*L*a^(-t)/t ≤ Ke*V*U^(-9:ℝ) := by
    calc
      _ ≤ (2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(2*n-2)/
          (U^(1/2:ℝ)*(U^(d+2))^2))*L*(k^(-t)*V^(-(2*n*t/(d+2))))/t := by gcongr
      _ = Ke*(V^(2*n-2-(1+2*t)*n/(d+2))*U^(-(2*d+9/2))) := by
        rw [hZ,div_eq_mul_one_div (2*(k^(-(1/2):ℝ)*V^(-(n/(d+2))))*V^(2*n-2)) _,hT]
        dsimp only [Ke]
        conv_rhs => rw [show 2*n-2-(1+2*t)*n/(d+2)=
          (-(n/(d+2)))+(2*n-2)+(-(2*n*t/(d+2))) by ring,
          Real.rpow_add hV,Real.rpow_add hV,
          show -(1/2)-t=(-(1/2))+(-t) by ring,Real.rpow_add hk]
        ring
      _ ≤ Ke*(V*U^(-9:ℝ)) := mul_le_mul_of_nonneg_left hPE he
      _ = _ := by ring
  rw [hA]
  have hLM : L ≤ M := by dsimp [M]; linarith
  have hrest : Kb+Kc+Ke ≤ M := by dsimp [M]; linarith
  have hlogM := mul_le_mul_of_nonneg_right hLM (show 0 ≤ thetaEll U*U^(-2:ℝ) by positivity)
  have hpowM := mul_le_mul_of_nonneg_right hrest (show 0 ≤ V*U^(-9:ℝ) by positivity)
  simp only [div_eq_mul_inv] at hB hC hE ⊢
  dsimp only [L] at hlogM hB hC hE
  nlinarith only [hB,hC,hE,hlogM,hpowM]

end CriticalCollapse.MiscBGA
