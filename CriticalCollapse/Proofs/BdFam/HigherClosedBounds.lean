module

public import CriticalCollapse.Proofs.BdFam.BackgroundComplete
public import CriticalCollapse.Proofs.BdFam.CurveWeights
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource

@[expose] public section
namespace CriticalCollapse.BdFam.Landed
open Set Gt36

/-- Graph nodes BD-AT0 and BD-SLOPE, within-domain restriction.
Two outgoing derivatives and their incoming derivative agree on the source
subset. The conclusion is derived from equality of the scalar fields. -/
theorem scalar_second_derivatives_restrict {P D : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} (hPD : P ⊆ D) (hP : UniqueDiffOn ℝ P)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (heq : EqOn f g P) :
    EqOn (partialV D (partialV D f)) (partialV P (partialV P g)) P ∧
    EqOn (partialU D (partialV D (partialV D f)))
      (partialU P (partialV P (partialV P g))) P := by
  have hV := (scalar_derivatives_restrict hPD hP hD (hf.of_le (by norm_num)) heq).1
  exact scalar_derivatives_restrict hPD hP hD
    (DoubleNull.contDiffOn_partialV (n := 2) hf hD) hV

/-- Graph nodes BD-AT0 and BD-SLOPE (arXiv v1 L.1788).
The matching-curve weight extends continuously with value zero at V=0.
The exponent is strictly positive for n at least four. -/
theorem background_curve_weight_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) :
    Continuous (fun V : ℝ => |V| ^ ((n : ℝ) - 1) *
      |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ)) := by
  obtain ⟨K,hK,H⟩ := Energy2.abs_uC_rpow_eq n (by omega) c hc Λ hΛ
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hβeq : β = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) :=
    Energy2.two_sub_alpha_eq n (by omega) c hc
  have hβ : 0 < β := by rw [hβeq]; exact div_pos (by linarith) (by positivity)
  have hδ : 0 < (n : ℝ) - 1 - 1 / (2 * β) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < 2 * β)).2
    rw [hβeq]
    rw [show (↑n - 1) * (2 * ((6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2))) =
      ((↑n - 1) * (2 * (6 * (n : ℝ) - 1))) / (4 * (n : ℝ) ^ 2) by ring]
    apply (lt_div_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)).mpr
    nlinarith [sq_nonneg ((n : ℝ) - 4)]
  have heq : (fun V : ℝ => |V| ^ ((n : ℝ) - 1) *
      |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ)) =
      (fun V : ℝ => K ^ (-1 / (2 * β)) * |V| ^ ((n : ℝ) - 1 - 1 / (2 * β))) := by
    funext V
    by_cases hz : V = 0
    · subst V
      simp only [abs_zero,Real.zero_rpow (by linarith : (n : ℝ) - 1 ≠ 0),
        Real.zero_rpow hδ.ne',zero_mul,mul_zero]
    have hV : 0 < |V| := abs_pos.mpr hz
    have hCurve : |uCurve c Λ (-|V| ^ (2 * n))| ^ β = K * |V| := by
      simpa only [uCurve, zC, alphaC, β] using H V
    have hU : 0 < |uCurve c Λ (-|V| ^ (2 * n))| := by
      by_contra h
      have hzero := le_antisymm (le_of_not_gt h) (abs_nonneg (uCurve c Λ (-|V| ^ (2 * n))))
      rw [hzero,Real.zero_rpow hβ.ne'] at hCurve
      exact (mul_pos hK hV).ne' hCurve.symm
    have hh := congrArg (fun x : ℝ => x ^ (-1 / (2 * β))) hCurve
    rw [← Real.rpow_mul hU.le, Real.mul_rpow hK.le hV.le,
      show β * (-1 / (2 * β)) = -1 / 2 by field_simp] at hh
    rw [hh,mul_left_comm,← Real.rpow_add hV]
    congr 2
    ring
  rw [heq]
  exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hδ.le))

/-- Graph nodes BD-AT0 and BD-SLOPE (arXiv v1 L.1794-1804).
Import the complete landed second-scalar theorem and extend its weighted
and mixed estimates to the closed chart. No estimate is a premise. -/
theorem backgroundSecondScalar_closed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S Ω r φ → HasCenterData S (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      ∀ (D : Set (ℝ × ℝ)) (R F : ℝ × ℝ → ℝ),
      P ⊆ D → D ⊆ closure P → UniqueDiffOn ℝ D →
      ContDiffOn ℝ 3 F D → ContinuousOn R D →
      EqOn R (fun p => r (Eiib299.chartW n p)) P →
      EqOn F (fun p => φ (Eiib299.chartW n p)) P →
      (∀ p ∈ D, p.1 ≠ 0) → ∀ p ∈ D,
        |Real.sqrt (R p) * partialV D (partialV D F) p| ≤
          C * (|p.2| ^ (n - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |partialU D (partialV D (partialV D F)) p| ≤
          C * (|p.1| ^ (-3 / 2 : ℝ) * |p.2| ^ (n - 2) + |p.1| ^ (2 * c ^ 2 + 1)) := by
  obtain ⟨U,hU,C,hC,H⟩ := RiiOwnerB.dV2Phi_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ S hRaw hCenter hCurve P D R F hPD hDense hD hF hR eR eF hu
  have hs := (H c hc uIn huIn Ω r φ hRaw hCenter hCurve).2.2.2.1
  have hr := scalar_second_derivatives_restrict hPD
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1 hD hF eF
  have hVV := DoubleNull.contDiffOn_partialV (n := 1)
    (DoubleNull.contDiffOn_partialV (n := 2) hF hD) hD
  have hUVV := DoubleNull.contDiffOn_partialU (n := 0) hVV hD
  have hX (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a) D :=
    continuous_fst.continuousOn.abs.rpow_const
      (fun p hp => Or.inl (abs_ne_zero.mpr (hu p hp)))
  have hY : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (n - 2)) D :=
    continuous_snd.continuousOn.abs.pow _
  have hncast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hw1 : ContinuousOn (fun p : ℝ × ℝ =>
      C * (|p.2| ^ (n - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2))) D :=
    continuousOn_const.mul (hY.add (hX _))
  have hw2 : ContinuousOn (fun p : ℝ × ℝ =>
      C * (|p.1| ^ (-3 / 2 : ℝ) * |p.2| ^ (n - 2) + |p.1| ^ (2 * c ^ 2 + 1))) D :=
    continuousOn_const.mul (((hX _).mul hY).add (hX _))
  have h1 := bound_on_closed_chart hPD hDense
    (show ContinuousOn (fun p => Real.sqrt (R p) * partialV D (partialV D F) p) D from
      hR.sqrt.mul hVV.continuousOn) hw1 (by
      intro p hp
      rw [eR hp,hr.1 hp]
      simpa only [hncast,Real.rpow_natCast] using (hs p hp).1)
  have h2 := bound_on_closed_chart hPD hDense hUVV.continuousOn hw2 (by
      intro p hp
      rw [hr.2 hp]
      simpa only [hncast,Real.rpow_natCast,neg_div] using (hs p hp).2)
  exact fun p hp => ⟨h1 p hp,h2 p hp⟩

/-- Graph nodes BD-AT0 and BD-SLOPE (arXiv v1 L.1783-1791).
The complete landed radius-second supplier gives the two bounds on a
closed source chart. The singular curve factor is continuous at zero. -/
theorem backgroundSecondRadius_closed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S Ω r φ → HasCenterData S (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      ∀ (D : Set (ℝ × ℝ)) (R : ℝ × ℝ → ℝ),
      P ⊆ D → D ⊆ closure P → UniqueDiffOn ℝ D → ContDiffOn ℝ 3 R D →
      EqOn R (fun p => r (Eiib299.chartW n p)) P →
      (∀ p ∈ D, p.1 ≠ 0) → ∀ p ∈ D,
        |partialV D (partialV D R) p| ≤ C *
          (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
            (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ)) +
            |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        |partialU D (partialU D R) p| ≤ C * |p.1| := by
  obtain ⟨U,hU,C,hC,H⟩ := RiiOwnerB.radiusSecond_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ S hRaw hCenter hCurve P D R hPD hDense hD hR eR hu
  have hs := (H c hc uIn huIn Ω r φ hRaw hCenter hCurve).1
  have hP : UniqueDiffOn ℝ P := (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hr := (scalar_second_derivatives_restrict hPD hP hD hR eR).1
  have hU : EqOn (partialU D R) (partialU P (fun p => r (Eiib299.chartW n p))) P := by
    intro p hp
    rw [← DoubleNull.partialU_congr eR hp]
    exact (Model2.partialU_subset hPD hP hp ((hR.differentiableOn (by norm_num)) p (hPD hp))).symm
  have hUU : EqOn (partialU D (partialU D R))
      (partialU P (partialU P (fun p => r (Eiib299.chartW n p)))) P := by
    intro p hp
    rw [← DoubleNull.partialU_congr hU hp]
    exact (Model2.partialU_subset hPD hP hp
      (((DoubleNull.contDiffOn_partialU (n := 2) hR hD).differentiableOn (by norm_num)) p (hPD hp))).symm
  have hX (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a) D :=
    continuous_fst.continuousOn.abs.rpow_const
      (fun p hp => Or.inl (abs_ne_zero.mpr (hu p hp)))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : ContinuousOn (fun p : ℝ × ℝ => C *
      (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
        (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ)) +
        |p.2| ^ (2 * (n : ℝ) - 2))) D :=
    continuousOn_const.mul (((hX _).add ((hX _).mul
      ((background_curve_weight_continuous hn hc hΛ).comp continuous_snd).continuousOn)).add
      (continuous_snd.continuousOn.abs.rpow_const (fun _ _ => Or.inr (by linarith))))
  have h1 := bound_on_closed_chart hPD hDense
    (DoubleNull.contDiffOn_partialV (n := 1)
      (DoubleNull.contDiffOn_partialV (n := 2) hR hD) hD).continuousOn hw (by
        intro p hp
        rw [hr hp]
        simpa only [mul_assoc,neg_div] using (hs p hp).1)
  have h2 := bound_on_closed_chart hPD hDense
    (DoubleNull.contDiffOn_partialU (n := 1)
      (DoubleNull.contDiffOn_partialU (n := 2) hR hD) hD).continuousOn
    (show ContinuousOn (fun p : ℝ × ℝ => C * |p.1|) D from
      continuousOn_const.mul continuous_fst.continuousOn.abs) (by
      intro p hp
      rw [hUU hp]
      exact (hs p hp).2)
  exact fun p hp => ⟨h1 p hp,h2 p hp⟩

end CriticalCollapse.BdFam.Landed
