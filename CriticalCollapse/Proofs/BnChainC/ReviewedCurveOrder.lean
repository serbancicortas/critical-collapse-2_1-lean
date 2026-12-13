module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Elem NCData

/-- Graph node BNCD-THM, early-piece geometry (BNCD-CLOSE L.93–103,
RR-64-A §2.0). The reviewed cone cutoff supplies the strict order
hypothesis in the canonical piece and transport exports. Its cone
bound depends only on n and Λ and is fixed before the compact
epsilon interval. The whole negative centre segment satisfies the
same ordering, including the initial and final centre points. -/
theorem bncdThm_order_from_reviewed_curve_cutoff
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    let K₀ := curveCoeffEps (b0c n) Λ 0
    let U := ((2 : ℝ)^(33/20 : ℝ)*K₀)^(-4/7 : ℝ)
    let ε₀ := min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|)))
    0 < U ∧ 0 < ε₀ ∧
      ∀ uIn ∈ Ico (-(min 1 U)) 0,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, uIn ≤ uEps ε →
      |uIn| < (curveCoeffEps (b0c n) Λ ε)^(-(1 / ((cEps (b0c n) ε)^2+1))) ∧
      ∀ u ∈ Icc uIn (uEps ε), u < vCurveEps (b0c n) Λ ε u := by
  intro K₀ U ε₀
  have hcsq := b0c_sq_eq n hn
  obtain ⟨hU,hCurve⟩ := RrChainB.rr64A_sourceCurveCutoff hn hΛ
  refine ⟨hU,lt_min (by norm_num) (by positivity),?_⟩
  intro uIn huIn ε hε hLeft
  have hε₀ : ε ≤ (1/16 : ℝ) := hε.2.trans (min_le_left _ _)
  have hc : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hOrder (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : u < vCurveEps (b0c n) Λ ε u := by
    have huNeg := hu.2.trans_lt (uEps_neg hε.1)
    have hVNeg := vCurveEps_neg _ _ _ _ hΛ hc huNeg
    have hBound := (hCurve _ hcsq uIn huIn ε hε u hu).2
    rw [abs_of_neg hVNeg,abs_of_neg huNeg] at hBound
    linarith only [hBound,huNeg]
  exact ⟨(vCurveEps_gt_u_iff _ _ _ _ hΛ hc huIn.2).mp (hOrder uIn ⟨le_rfl,hLeft⟩),hOrder⟩

end CriticalCollapse.BnChainC
