module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277

/-- Graph node C3-UPG(iv), radius affine arithmetic
(619–622): the fourth chart cap is linear in the two
piece Holder caps. All factors multiplying them are low data. -/
theorem c3Upg_radius_numeric_affine (K H eta v z : ℝ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hη : 0 < eta) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T Q : ℝ, 0 ≤ T → 0 ≤ Q →
      K^5*(2*H/eta+(2*max (16*T) (16*Q)+2*z*(4*H/eta+(16*T+16*Q)*v))*v)+
        10*H^2*K^6+15*H^3*K^7 ≤ A*(1+T+Q) := by
  let F := 32+2*z*(4*H/eta+16*v)
  let A := K^5*(2*H/eta+F*v)+10*H^2*K^6+15*H^3*K^7
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro T Q hT hQ
  let E := 1+T+Q
  have hE : 1 ≤ E := by dsimp [E]; linarith
  have hTQE : T+Q ≤ E := by dsimp [E]; linarith
  have hm : max (16*T) (16*Q) ≤ 16*E := by
    apply max_le <;> dsimp [E] <;> linarith
  have hlin : 2*max (16*T) (16*Q)+2*z*(4*H/eta+(16*T+16*Q)*v) ≤ F*E := by
    have h0 : 4*H/eta ≤ (4*H/eta)*E := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*H/eta by positivity)
    calc
      _ ≤ 2*(16*E)+2*z*((4*H/eta)*E+(16*E)*v) := by gcongr; linarith
      _ = F*E := by dsimp [F]; ring
  have h0 : 2*H/eta ≤ (2*H/eta)*E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*H/eta by positivity)
  have h1 : 10*H^2*K^6 ≤ (10*H^2*K^6)*E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 10*H^2*K^6 by positivity)
  have h2 : 15*H^3*K^7 ≤ (15*H^3*K^7)*E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 15*H^3*K^7 by positivity)
  calc
    _ ≤ K^5*((2*H/eta)*E+(F*E)*v)+(10*H^2*K^6)*E+(15*H^3*K^7)*E := by gcongr
    _ = A*E := by dsimp [A]; ring

/-- Graph node C3-UPG(iv), physical trace affine arithmetic
(619–622): the full physical scalar trace cap is
linear in the old scalar and far sizes. -/
theorem c3Upg_trace_numeric_affine (B eta g h j s e : ℝ)
    (hB : 0 ≤ B) (hη : 0 < eta) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hj : 0 ≤ j) (hs : 0 ≤ s) (he : 0 ≤ e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q →
      g*((B+2*B/eta+8*P*h+(181/100)*P)+(B+4*B/eta+j*Q*e))+s*(j*Q) ≤ A*(1+P+Q) := by
  let a := g*(2*B+6*B/eta)
  let b := g*(8*h+(181/100))
  let c := (g*e+s)*j
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨a+b+c,by positivity,?_⟩
  intro P Q hP hQ
  let E := 1+P+Q
  have hE : 1 ≤ E := by dsimp [E]; linarith
  have hPE : P ≤ E := by dsimp [E]; linarith
  have hQE : Q ≤ E := by dsimp [E]; linarith
  calc
    _ = a+b*P+c*Q := by dsimp [a,b,c]; ring
    _ ≤ a*E+b*E+c*E := add_le_add
      (add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE ha)
        (mul_le_mul_of_nonneg_left hPE hb)) (mul_le_mul_of_nonneg_left hQE hc)
    _ = _ := by ring

/-- Graph node C3-UPG(iv), full canonical restart arithmetic
(619–622): all inverse-radius and gluing factors
are low data, and the full canonical bound is affine in old scalar P,
old radius T and far size Q. -/
theorem c3Upg_canonical_numeric_affine (K H B0 eta α : ℝ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hB0 : 0 ≤ B0) (hη : 0 < eta) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ P T Q : ℝ, 0 ≤ P → 0 ≤ T → 0 ≤ Q →
      let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
        (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
      let T4 := 2*H/eta+F*(8*eta)^(α-1/2)
      let H3 := 8*eta+K+H*K^3+H*K^4+3*H^2*K^5
      let H4 := K^5*T4+10*H^2*K^6+15*H^3*K^7
      let C := B0+2*B0/eta+8*P*eta^(α-1/2)+(181/100)*P
      let J := 8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))*Q
      let B := B0+4*B0/eta+J*(8*eta)^α
      let Y := (2+2*(8*eta)^(1/2:ℝ)*(eta/2)^(-α))*(C+B)+(8*eta)^(1/2:ℝ)*J
      16*K^6*(1+H3)^3*Y+H4*B0 ≤ A*(1+P+T+Q) := by
  obtain ⟨AY,hAY,hY⟩ := c3Upg_trace_numeric_affine B0 eta
    (2+2*(8*eta)^(1/2:ℝ)*(eta/2)^(-α)) (eta^(α-1/2))
    (8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))) ((8*eta)^(1/2:ℝ)) ((8*eta)^α)
    hB0 hη (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  obtain ⟨AR,hAR,hR⟩ := c3Upg_radius_numeric_affine K H eta
    ((8*eta)^(α-1/2)) ((2/eta)^(α-1/2)) hK hH hη (by positivity) (by positivity)
  let D := 16*K^6*(1+(8*eta+K+H*K^3+H*K^4+3*H^2*K^5))^3
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*AY+AR*B0,by positivity,?_⟩
  intro P T Q hP hT hQ
  dsimp only
  have hpq : 1+P+Q ≤ 1+P+T+Q := by linarith
  have htq : 1+T+Q ≤ 1+P+T+Q := by linarith
  calc
    _ ≤ D*(AY*(1+P+Q))+(AR*(1+T+Q))*B0 :=
      add_le_add (mul_le_mul_of_nonneg_left (hY P Q hP hQ) hD)
        (mul_le_mul_of_nonneg_right (hR T Q hT hQ) hB0)
    _ ≤ D*(AY*(1+P+T+Q))+(AR*(1+P+T+Q))*B0 := by gcongr
    _ = _ := by ring

end CriticalCollapse.Upg277
