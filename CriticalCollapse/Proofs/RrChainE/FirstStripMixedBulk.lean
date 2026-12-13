module

public import CriticalCollapse.Proofs.RrChainE.FirstStripCurveIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b2) and (q1)).
The matching-curve factors used on the Q side of Cauchy–Schwarz
integrate with powers `(c²+1)²` and `1-c⁴`.
The constants are uniform in the truncation of the outgoing interval. -/
theorem rr64c1_mixedBulkCurvePowers {n : ℕ} (hn : 4 ≤ n)
    {a K k : ℝ} (ha : a = 1-1/(2*(n : ℝ))) (hK : 0 < K) (hk : 0 < k) :
    let beta := (a+2)*(1-a)
    ∃ C > 0, ∀ {A B U : ℝ} {s : ℝ → ℝ},
      A ≤ B → B < 0 → 0 < U → |A| ≤ K*U^beta →
      ContinuousOn s (Icc A B) →
      (∀ v ∈ Icc A B, k*|v|^(1/beta) ≤ s v) →
      (∫ v in A..B, |v|^(4*(n : ℝ)-2)*(s v)^(-1-a)) ≤ C*U^((a+1)^2) ∧
      (∫ v in A..B, (s v)^(a-1)) ≤ C*U^(1-a^2) := by
  intro beta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have ha0 : 0 < a := by
    rw [ha, sub_pos]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(n : ℝ))).2 (by linarith)
  have ha1 : a < 1 := by rw [ha]; linarith [show 0 < 1/(2*(n : ℝ)) by positivity]
  have hBeta : 0 < beta := mul_pos (by linarith) (by linarith)
  have hScale : 2*(n : ℝ)*(1-a) = 1 := by
    rw [ha]
    field_simp
    ring
  let p := 4*(n : ℝ)-2+(-1-a)/beta+1
  let q := 0+(a-1)/beta+1
  have hpExact : beta*p = (a+1)^2 := by
    calc
      _ = beta*(4*(n : ℝ)-1)-1-a := by
        dsimp [p]
        field_simp [hBeta.ne']
        ring
      _ = _ := by
        dsimp [beta]
        linear_combination 2*(a+2)*hScale
  have hqExact : beta*q = 1-a^2 := by
    calc
      _ = a-1+beta := by
        dsimp [q]
        field_simp [hBeta.ne']
        ring
      _ = _ := by dsimp [beta]; ring
  have hp : 0 < p := by
    apply pos_of_mul_pos_left _ hBeta.le
    rw [mul_comm, hpExact]
    positivity
  have hq : 0 < q := by
    apply pos_of_mul_pos_left _ hBeta.le
    rw [mul_comm, hqExact]
    nlinarith only [mul_pos (show 0 < 1-a by linarith) (show 0 < 1+a by linarith)]
  let Cb := k^(-1-a)*K^p/p
  let Cq := k^(a-1)*K^q/q
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  refine ⟨max Cb Cq,hCb.trans_le (le_max_left _ _),?_⟩
  intro A B U s hAB hB hU hWidth hsc hs
  have hB2 := rr64c1_matchingCurveIntegral hAB hB hU hK hk
    (by linarith : -1-a ≤ 0) hp hWidth hs hsc
  have hQ1 := rr64c1_matchingCurveIntegral (e := 0) hAB hB hU hK hk
    (by linarith : a-1 ≤ 0) hq hWidth hs hsc
  change _ ≤ Cb*U^(beta*p) at hB2
  change _ ≤ Cq*U^(beta*q) at hQ1
  rw [hpExact] at hB2
  rw [hqExact] at hQ1
  simp only [Real.rpow_zero, one_mul] at hQ1
  exact ⟨hB2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hQ1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CriticalCollapse.RrChainE
