module

public import CriticalCollapse.Proofs.RiEps.GammaOneNFromLapse

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: the radius equation and its outgoing derivative supply
the two sharp mixed radius inputs to the Bondi conversion. -/
theorem bondi_mixedRadius_from_lapse {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 3 L D O r f)
    {p : ℝ × ℝ} (hp : p ∈ D) {B A U V X s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hV : 0 < V) (hX : 1 ≤ X) (hXV : X = U/V)
    (hr0 : 0 ≤ r p) (hrU : r p ≤ U) (hP : |partialV D r p| ≤ 1)
    (hO : |O p| ≤ B*X^s)
    (hlog : |partialV D (fun q => Real.log (O q)) p| ≤ A/V) :
    |partialU D (partialV D r) p| ≤ (|L/2| *B)*r p*X^s ∧
    |partialV D (partialU D (partialV D r)) p| ≤ (|L/2| *B*(A+1))*X^(s+1) := by
  let l := |L/2|
  have hx0 : 0 < X := zero_lt_one.trans_le hX
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have hOp := hs.2.2.2.2.2.1 p hp
  have he : EqOn (partialU D (partialV D r)) (fun q => (L/2)*O q*r q) D := by
    intro q hq
    linarith only [(hs.2.2.2.2.2.2 q hq).2.1]
  have hder : partialV D O p = O p*partialV D (fun q => Real.log (O q)) p := by
    rw [GT03.partialV_log (hs.2.1 p hp) dO hOp.ne']
    field_simp
  have hOv : |partialV D O p| ≤ B*X^s*(A/V) := by
    rw [hder,abs_mul]
    gcongr
  refine ⟨?_,?_⟩
  · rw [he hp,abs_mul,abs_mul,abs_of_nonneg hr0]
    calc
      _ ≤ l*(B*X^s)*r p := by gcongr
      _ = _ := by ring
  · rw [partialV_congr he hp,
      partialV_mul (f := fun q => (L/2)*O q) (g := r) (hs.2.1 p hp) (dO.const_mul _) dr,
      GT03.partialV_const_mul (L/2) (hs.2.1 p hp) dO]
    calc
      _ ≤ l*|partialV D O p| *r p+l*|O p| *|partialV D r p| := by
        simpa only [abs_mul,abs_of_nonneg hr0] using abs_add_le
          ((L/2)*partialV D O p*r p) ((L/2)*O p*partialV D r p)
      _ ≤ l*(B*X^s*(A/V))*U+l*(B*X^s)*1 := by gcongr
      _ = l*B*A*X^s*X+l*B*X^s := by rw [hXV]; ring
      _ ≤ l*B*A*X^s*X+l*B*X^s*X := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (show 0 ≤ l*B*X^s by positivity) hX)
      _ = _ := by rw [Real.rpow_add hx0,Real.rpow_one]; ring

/-- RIE-BCU: differentiating the radius equation in the incoming
direction supplies the sharp third mixed radius bound from HU's lapse row. -/
theorem bondi_radiusUUV_from_lapse {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 3 L D O r f)
    {p : ℝ × ℝ} (hp : p ∈ D) {B A U X s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hU : 0 < U) (hX : 0 ≤ X)
    (hr0 : 0 ≤ r p) (hrU : r p ≤ U) (hQ : |partialU D r p| ≤ 1)
    (hO : |O p| ≤ B*X^s)
    (hlog : |partialU D (fun q => Real.log (O q)) p| ≤ A/U) :
    |partialU D (partialU D (partialV D r)) p| ≤ (|L/2| *B*(A+1))*X^s := by
  let l := |L/2|
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have hOp := hs.2.2.2.2.2.1 p hp
  have he : EqOn (partialU D (partialV D r)) (fun q => (L/2)*O q*r q) D := by
    intro q hq
    linarith only [(hs.2.2.2.2.2.2 q hq).2.1]
  have hder : partialU D O p = O p*partialU D (fun q => Real.log (O q)) p := by
    rw [GT03.partialU_log (hs.2.1 p hp) dO hOp.ne']
    field_simp
  have hOu : |partialU D O p| ≤ B*X^s*(A/U) := by
    rw [hder,abs_mul]
    gcongr
  rw [partialU_congr he hp,
    partialU_mul (f := fun q => (L/2)*O q) (g := r) (hs.2.1 p hp) (dO.const_mul _) dr,
    GT03.partialU_const_mul (L/2) (hs.2.1 p hp) dO]
  calc
    _ ≤ l*|partialU D O p| *r p+l*|O p| *|partialU D r p| := by
      simpa only [abs_mul,abs_of_nonneg hr0] using abs_add_le
        ((L/2)*partialU D O p*r p) ((L/2)*O p*partialU D r p)
    _ ≤ l*(B*X^s*(A/U))*U+l*(B*X^s)*1 := by gcongr
    _ = _ := by field_simp <;> ring

/-- RIE-BCU: recover the two outgoing null derivatives of the
first-incoming gamma field from the exact one-null chart identities. -/
theorem bondi_inverseMixed_gamma {P h a b K C U V w : ℝ}
    (hP : 0 < P) (hP1 : P ≤ 1) (hU : 0 < U) (hV : 0 < V)
    (hh : |h| ≤ K/V)
    (ha : |a/P| ≤ C*w/(U*V))
    (hb : |b/P^2-h*a/P^3| ≤ C*w/(U*V^2)) :
    |a| ≤ C*w/(U*V) ∧ |b| ≤ (1+K)*C*w/(U*V^2) := by
  have haeq : a = P*(a/P) := by field_simp
  have hbeq : b = P^2*(b/P^2-h*a/P^3)+h*(a/P) := by field_simp; ring
  have hKV : 0 ≤ K/V := (abs_nonneg h).trans hh
  have hP2 : |P|^2 ≤ 1 := by
    rw [abs_of_pos hP]
    simpa using pow_le_pow_left₀ hP.le hP1 2
  refine ⟨?_,?_⟩
  · conv_lhs => rw [haeq,abs_mul,abs_of_pos hP]
    exact (mul_le_of_le_one_left (abs_nonneg _) hP1).trans ha
  · conv_lhs => rw [hbeq]
    calc
      _ ≤ |P|^2 * |b/P^2-h*a/P^3| + |h| * |a/P| := by
        have ht := abs_add_le (P^2*(b/P^2-h*a/P^3)) (h*(a/P))
        rwa [abs_mul (P^2), abs_pow, abs_mul h] at ht
      _ ≤ 1*(C*w/(U*V^2))+(K/V)*(C*w/(U*V)) := by gcongr
      _ = _ := by field_simp <;> ring

end CriticalCollapse.RiEps
