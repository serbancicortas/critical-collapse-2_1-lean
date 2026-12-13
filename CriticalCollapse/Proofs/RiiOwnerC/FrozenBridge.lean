module

public import CriticalCollapse.Proofs.RiiOwnerC.RegularityReuse
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Region-carrier adapter for #extension-to-C0-minus (arXiv v1 L.1279–1291):
the old B0 curve is exactly the frozen curve for either sign of c. -/
theorem b0Curve_eq_vCurve {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ u : ℝ) :
    Elem.b0vC n Λ u = vCurve c Λ u := by
  have hc : c ^ 2 = Elem.b0c n ^ 2 := hcn.trans (Elem.b0c_sq_eq n hn).symm
  have hne : c ^ 2 ≠ 0 := by
    rw [hc]
    exact pow_ne_zero 2 (Elem.b0Par_c_pos n hn).ne'
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC
    rw [mul_div_cancel_left₀ _ hne]
    ring
  unfold Elem.b0vC Elem.b0K Elem.b0z vCurve zC
  rw [hexp, hc]
  ring

/-- Region-carrier adapter for #extension-to-C0-minus (arXiv v1 L.1279–1301):
identify the actual frozen chart domain with the landed REG41 domain. -/
theorem b0Region_eq_regionIIV {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ uIn : ℝ) :
    B0.toUV n '' B0.regionII n Λ uIn = regionIIV n c Λ uIn := by
  have hR : B0.regionII n Λ uIn = regionII c Λ uIn := by
    ext p
    simp only [B0.regionII, regionII, mem_ofPred_eq, b0Curve_eq_vCurve hn hcn,
      vCurve]
  change B0.toUV n '' B0.regionII n Λ uIn =
    (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' regionII c Λ uIn
  rw [hR]
  rfl

/-- Region-carrier adapter for #extension-to-C0-minus (arXiv v1 L.1289–1291):
both cone carriers include exactly the initial u edge and exclude the vertex. -/
theorem b0Cone_eq_coneC0Minus (uIn : ℝ) :
    B0.coneC0minus uIn = coneC0Minus uIn := rfl

/-- Analytic helper for #extension-to-C0-minus (BRANCH-ZERO Q0/Q1',
arXiv v1 L.1747–1878): construct the landed REG41 input from precisely its
smoothness, local radius positivity and six pure-V extension clauses,
stated on the frozen region. The bound on r is one-sided and local. -/
theorem reg41Inputs_of_frozen_clauses {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSmooth : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hRadius : ∀ u1 : ℝ, u1 < 0 →
      ∀ V1 ∈ Ioo (coordV n (vCurve c Λ u1)) 0,
      ∃ b > 0, ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, b ≤ r p)
    (hPureV : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn F (B0.reg41PureVWord (regionIIV n c Λ uIn) j φ) (regionIIV n c Λ uIn)) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn F (B0.reg41PureVWord (regionIIV n c Λ uIn) j
          (fun p => Real.log (Ω2 p))) (regionIIV n c Λ uIn))) :
    B0.Reg41Inputs n Λ uIn Ω2 r φ := by
  have hR := b0Region_eq_regionIIV hn hcn Λ uIn
  refine ⟨by simpa only [hR] using hSmooth, ?_, ?_⟩
  · simpa only [B0.b0VC, B0.b0Vchart, coordV, b0Curve_eq_vCurve hn hcn] using hRadius
  · simpa only [hR, b0Cone_eq_coneC0Minus] using hPureV

end CriticalCollapse.RiiOwnerC
