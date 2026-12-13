module

public import CriticalCollapse.Proofs.O2Chain.ThirdSourceEnergy
public import CriticalCollapse.Proofs.O2Chain.Smallness

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.4): after the bootstrap and background
constants are fixed, the actual J3 source contribution has coefficient one
at kappa-star, on a smaller cone retaining any prescribed supplier cutoff.
The spare positive power removes every energy-dependent coefficient.
All source energy/profile clauses are retained explicitly; this theorem
is not a full-node predecessor assembly. -/
theorem o2Mj_thirdSource_uniform
    (n : ℕ) (hn : 4 ≤ n) (c Λ A : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hA : 0 ≤ A)
    (M1 M2 B Ubase : ℝ) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hB : 0 ≤ B)
    (hUbase : 0 < Ubase) :
    ∃ U > 0, U ≤ Ubase ∧ ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ a ∈ Ico (-U) 0, ∀ v η : ℝ,
      a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      η ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ D Ω2e re φe →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        0 < partialV D r p ∧ 0 < partialV D re p ∧
        Ω2 p ≤ B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) ∧
        |partialU D φ p| ≤ B / |p.1| ∧
        |chartVPartial n (c ^ 2) D φ p| ≤
          B * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
            |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1)) ∧
        |Real.log (Model2.renormLapse D Ω2e re p) -
          Real.log (Model2.renormLapse D Ω2 r p)| ≤ A * ε * (1 + Real.log (1 / |p.1|)) ∧
        |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
            (((1 - ε) * c) ^ 2) D re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
              A * ε * (1 + Real.log (1 / |p.1|))) →
      let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
      let δV := fun p => chartVPartial ne (((1 - ε) * c) ^ 2) D φe p -
        (1 - ε) * chartVPartial n (c ^ 2) D φ p
      let δu := fun p => partialU D φe p - (1 - ε) * partialU D φ p
      let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
      let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
      ((∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t * δV (a, t) ^ 2) +
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
          ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * δV (s, t) ^ 2 / |s|) ≤
          M1 * ε ^ 2 * |a| ^ (c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η)) →
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v,
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ t), |s| ^ (c ^ 2) * δu (s, t) ^ 2) ≤
          M2 * ε ^ 2 * |a| ^ (δ2 - 2 * η)) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          |((Λ / 2) * Ω2e (s, t) - partialU D φe (s, t) * partialV D φe (s, t)) -
            ((Λ / 2) * Ω2 (s, t) - partialU D φ (s, t) * partialV D φ (s, t))|) ≤
        ε * |a| ^ ((2 - c ^ 2 * (c ^ 2 + 1)) / 2) := by
  obtain ⟨U0, hU0, C0, hC0, hsource⟩ := o2Mj_thirdSourceEnergy n hn c Λ A hΛ hc hA
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let Q := C0 * (B + B ^ 2 + Real.sqrt M1 * B + Real.sqrt M2 * B +
    Real.sqrt M1 * Real.sqrt M2)
  have hβ : 0 < β := (o2J2_positiveGap n hn c hc).2.2
  obtain ⟨U, hU, hUb, hsmall⟩ := o2Boot_chooseSmallness (ι := Unit)
    (fun _ => Q) (fun _ => β / 4) (fun _ => by positivity)
    (min U0 Ubase) (lt_min hU0 hUbase)
  refine ⟨U, hU, hUb.trans (min_le_right _ _), ?_⟩
  intro ε hε a ha v η haε hv hstart hterminal hη
    D Ω2 r φ Ω2e re φe hSol hSole hsub hpoint ne δV δu j δ2 hB1 hB2
  have ha0 : a ∈ Ico (-U0) 0 :=
    ⟨(neg_le_neg (hUb.trans (min_le_left _ _))).trans ha.1, ha.2⟩
  have hs := hsource ε hε a ha0 v M1 M2 B η haε hv hstart hterminal
    hM1 hM2 hB hη D Ω2 r φ Ω2e re φe hSol hSole hsub hpoint hB1 hB2
  have hx : 0 < |a| := abs_pos.mpr ha.2.ne
  have hxU : |a| ≤ U := by rw [abs_of_neg ha.2]; linarith only [ha.1]
  have hsmall' := hsmall () |a| ⟨hx, hxU⟩
  change _ ≤ Q * ε * |a| ^ (3 * β / 4) at hs
  calc
    _ ≤ Q * ε * |a| ^ (3 * β / 4) := hs
    _ = (ε * |a| ^ (β / 2)) * (Q * |a| ^ (β / 4)) := by
      rw [show 3 * β / 4 = β / 2 + β / 4 by ring, Real.rpow_add hx]
      ring
    _ ≤ ε * |a| ^ (β / 2) := by
      exact (mul_le_mul_of_nonneg_left hsmall'
        (mul_nonneg hε.1.le (Real.rpow_nonneg (abs_nonneg _) _))).trans_eq (mul_one _)

end CriticalCollapse.O2Chain
