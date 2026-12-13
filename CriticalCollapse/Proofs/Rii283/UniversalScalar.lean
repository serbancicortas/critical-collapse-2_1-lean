module

public import CriticalCollapse.Proofs.Rii283.ScalarComparison
public import CriticalCollapse.Proofs.Rii283.CurveInputs

@[expose] public section

namespace CriticalCollapse.Rii283.Universal

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1486–1500; exact export fix): the approximate scalar is C¹
on Region II and both derivatives have relative error O(|u|^(2-α)) on C for every
source solution. The data constant A is fixed before the cutoff and C(n,|Λ|,A),
which precede either sign of c, the initial cone, and all fields. For the fixed
Prop. 3.1 constant A(n,|Λ|), this is the node's C(n,|Λ|) scope. -/
theorem scalarApproxOnCurveC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
        ∀ p ∈ curveC c Λ uIn,
          |partialV R (CriticalCollapse.phiA c Λ θC φC) p - partialV RI φ p| ≤
            C * |partialV RI φ p| * |p.1| ^ (2 - alphaC c) ∧
          |partialU R (CriticalCollapse.phiA c Λ θC φC) p - partialU RI φ p| ≤
            C * |partialU RI φ p| * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨UC, hUC, C, hC, HC⟩ := scalarApproxOnCurveC_of_curveData n hn Λ hΛ A hA
  obtain ⟨UI, hUI, HI⟩ := scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨min UC UI, lt_min hUC hUI, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R θC φC hsol hd
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨by linarith [huIn.1, min_le_left UC UI], huIn.2⟩
  have huI : uIn ∈ Ico (-UI) 0 :=
    ⟨by linarith [huIn.1, min_le_right UC UI], huIn.2⟩
  have hcurve := HI c hc uIn huI Ω2 r φ hd
  have hcne : c ≠ 0 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 < (2 * (n : ℝ) - 1) / (2 * n) := div_pos (by linarith) (by positivity)
    intro hz
    rw [hz] at hc
    norm_num at hc
    linarith
  obtain ⟨hθ, hφC⟩ := scalarApproxOnCurveC_trace_regularity hcne hΛ huIn.2 Ω2 r φ hsol hcurve
  obtain ⟨hFa, hODE⟩ := scalarApproxOnCurveC_regularity hn hcne hc hΛ huIn.2 θC φC hθ hφC
  have hmap : MapsTo (fun u => (u, vCurve c Λ u)) (Ico uIn 0) RI := by
    intro u hu
    exact (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1
  have hr : ∀ p ∈ curveC c Λ uIn, 0 ≤ r p := fun p hp => (hcurve p hp).2.1.le
  have hinit : ∀ u ∈ Ico uIn 0,
      CriticalCollapse.phiA c Λ θC φC (u, vCurve c Λ u) = φ (u, vCurve c Λ u) := by
    intro u _
    simp only [CriticalCollapse.phiA, intervalIntegral.integral_same, add_zero, φC]
  have H := HC c hc uIn huC RI Ω2 r φ (CriticalCollapse.phiA c Λ θC φC) hd
    (hsol.2.2.2.2.1.of_le (by norm_num)) hmap hr hFa hinit hODE
  refine ⟨hFa, ?_⟩
  intro p hp
  obtain ⟨⟨eV, heV, hV⟩, ⟨eU, heU, hU⟩⟩ := H p hp
  constructor
  · calc
      |partialV R (CriticalCollapse.phiA c Λ θC φC) p - partialV RI φ p| =
          |partialV RI φ p| * |eV| := by rw [hV, show partialV RI φ p * (1 + eV) - partialV RI φ p = partialV RI φ p * eV by ring, abs_mul]
      _ ≤ |partialV RI φ p| * (C * |p.1| ^ (2 - alphaC c)) :=
        mul_le_mul_of_nonneg_left heV (abs_nonneg _)
      _ = C * |partialV RI φ p| * |p.1| ^ (2 - alphaC c) := by ring
  · calc
      |partialU R (CriticalCollapse.phiA c Λ θC φC) p - partialU RI φ p| =
          |partialU RI φ p| * |eU| := by rw [hU, show partialU RI φ p * (1 + eU) - partialU RI φ p = partialU RI φ p * eU by ring, abs_mul]
      _ ≤ |partialU RI φ p| * (C * |p.1| ^ (2 - alphaC c)) :=
        mul_le_mul_of_nonneg_left heU (abs_nonneg _)
      _ = C * |partialU RI φ p| * |p.1| ^ (2 - alphaC c) := by ring

end CriticalCollapse.Rii283.Universal
