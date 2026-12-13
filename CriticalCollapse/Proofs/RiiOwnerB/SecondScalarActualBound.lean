module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarMajorant
public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarIntegral

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): the actual within-domain
differentiated transport integral has the literal two-term source bound.
The single coefficient precedes both signs of c, every source solution,
the initial time and the point. This analytic adapter consumes coefficient
bounds; the full named predecessor assembly is separate. -/
theorem secondScalar_actual_integral_bound (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C A B : ℝ) (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) :
    ∃ D > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ O R Φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ →
      let P := regionIIV n c Λ uIn
      (∀ p ∈ P, |p.1| / 4 ≤ R p) →
      (∀ p ∈ P, |partialV P R p| ≤ C *
        (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) →
      (∀ p ∈ P, |partialV P (partialV P R) p| ≤ C *
        (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
          (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
          |p.2| ^ (2 * (n : ℝ) - 2))) →
      (∀ p ∈ P, |partialU P Φ p| ≤ A * |p.1| ^ (-1 : ℝ)) →
      (∀ p ∈ P, |partialU P (partialV P Φ) p| ≤ B *
        (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2))) →
      ∀ p ∈ P,
        |∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          partialV P (fun q => (1 / (2 * Real.sqrt (R q))) *
            partialV P R q * partialU P Φ q) (t, p.2)| ≤
          D * (|p.1| ^ (2 * c ^ 2 + 5 / 2) +
            |p.2| ^ (2 * (n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 : ℝ)) := by
  let q := (2 * (n : ℝ) - 1) / (2 * n)
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  let G := 4 * C ^ 2 * A + C * A + C * B
  have hK : 0 < K := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨14 * G * (1 + Real.sqrt K ^ 2 + Real.sqrt K + (1 + K)), by positivity, ?_⟩
  intro c hc uIn huIn O R Φ hsol P hrad hrv hvv hpu hpuv p hp
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 1 / 2 ≤ c ^ 2 := by rw [hc]; apply (le_div_iff₀ (by positivity)).2; linarith
  have hKeq : Riid288.curveK c Λ = K := by simp only [Riid288.curveK, zC, hc]; rfl
  let a := uCurve c Λ (-|p.2| ^ (2 * n))
  have hhor := regionIIV_horizontal hn hc hΛ hp
  have hneg (z : ℝ × ℝ) (hz : z ∈ P) : z.1 < 0 ∧ z.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn z).1 hz
    exact ⟨H.2.1, H.2.2.2⟩
  have hY : 0 < |p.2| := abs_pos.mpr (hneg p hp).2.ne
  have haP : (a, p.2) ∈ P := hhor.2 a ⟨hhor.1, le_rfl⟩
  have ha : a < 0 := (hneg _ haP).1
  have hm : 0 < |a| := abs_pos.mpr ha.ne
  have hX1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hneg p hp).1]
    linarith [huIn.1, ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).1]
  have hm1 : |a| ≤ 1 := by
    rw [abs_of_neg (hneg p hp).1] at hX1
    rw [abs_of_neg ha]
    linarith [hhor.1]
  have hcurve := matching_curve_power hn hc hΛ hp
  change |p.2| ^ (2 * (n : ℝ)) = Riid288.curveK c Λ * |a| ^ (c ^ 2 + 2) at hcurve
  rw [hKeq] at hcurve
  have hcontrol := curve_sqrt_power_control hY hm hm1 hK (sq_nonneg c) hcurve
  have hYL : |p.2| ≤ 1 + K := by
    have Hpow : |p.2| ^ (2 * (n : ℝ)) ≤ K := by
      rw [hcurve]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hm.le hm1 (by positivity : 0 ≤ c ^ 2 + 2)) hK.le).trans_eq (mul_one _)
    by_cases H : |p.2| ≤ 1
    · linarith
    · have H' : |p.2| ≤ |p.2| ^ (2 * (n : ℝ)) := by
        conv_lhs => rw [← Real.rpow_one |p.2|]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ |p.2|) (by linarith)
      linarith
  apply secondScalar_integral_bound hhor.1 ha hX1 hY hq (Real.sqrt_nonneg K)
    (by positivity : 0 ≤ 1 + K) hG.le hYL hcontrol.1
  intro t ht
  have htP := hhor.2 t ht
  have hX : 0 < |t| := abs_pos.mpr (hneg _ htP).1.ne
  rw [secondScalar_integrand_expansion hsol htP ((regionIIV_calculus hn hc hΛ).2 htP)
    ((by positivity : 0 < |t| / 4).trans_le (hrad _ htP))]
  have H := secondScalar_pointwise_majorant hX hY (hrad _ htP) hC.le hA.le hB.le
    (by positivity : 0 ≤ |p.2| ^ ((n : ℝ) - 1) * |a| ^ (-(1 / 2) : ℝ))
    (hrv _ htP) (hvv _ htP) (hpu _ htP) (hpuv _ htP)
  simpa only [abs_of_neg (hneg _ htP).1] using H

end CriticalCollapse.RiiOwnerB
