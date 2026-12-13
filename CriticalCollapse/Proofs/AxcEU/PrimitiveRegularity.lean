module

public import CriticalCollapse.Proofs.AxcEU.IFSystem
public import CriticalCollapse.Proofs.Loc4b.AvgR

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
the horizontal primitive of a C1 source is C1 on the closed quadrant.
The proof uses the landed within-domain differentiation of radial averages. -/
theorem primitiveX_contDiffOn {η : ℝ} (hη : 0 < η) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (quadrant η)) :
    ContDiffOn ℝ 1 (primitiveX g) (quadrant η) := by
  have hstar : Loc4b.RhoStar (quadrant η) := by
    intro z hz s hs
    exact ⟨⟨mul_nonneg hs.1 hz.1.1,
      (mul_le_of_le_one_left hz.1.1 hs.2).trans hz.1.2⟩, hz.2⟩
  have havg := Loc4b.contDiffOn_avgI (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0 : ℝ) η).prod (convex_Icc (0 : ℝ) η)) hstar
    ((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)) 1 0 hg
  have heq (z : ℝ × ℝ) : primitiveX g z = z.1 * Loc4b.avgI 0 g z := by
    have hi := intervalIntegral.smul_integral_comp_mul_right
      (f := fun t : ℝ => g (t, z.2)) (a := 0) (b := 1) z.1
    simpa only [primitiveX, Loc4b.avgI, Loc4b.scaleRho, pow_zero, one_mul,
      zero_mul, smul_eq_mul] using hi.symm
  exact (contDiffOn_fst.mul havg).congr (fun z _ => heq z)

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
the vertical primitive of a C1 source is C1 up to every edge and the corner. -/
theorem primitiveY_contDiffOn {η : ℝ} (hη : 0 < η) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (quadrant η)) :
    ContDiffOn ℝ 1 (primitiveY g) (quadrant η) := by
  have hswap : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (z.2, z.1)) (quadrant η) :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hgs : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => g (z.2, z.1)) (quadrant η) :=
    hg.comp hswap (fun _ hz => ⟨hz.2, hz.1⟩)
  exact (primitiveX_contDiffOn hη hgs).comp hswap (fun _ hz => ⟨hz.2, hz.1⟩)

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
for an IF-solution the radius source has a C1 extension to the full
quadrant, and the zero integration representative already equals it at c. -/
theorem ifSystem_radiusSource_C1 {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    ContDiffOn ℝ 1 (fun z => |Λ| / 2 * Real.exp (reconstructedOmega e U z) *
      reconstructedR e U z) (quadrant η) ∧
    EqOn (representative U.gr)
      (fun z => |Λ| / 2 * Real.exp (reconstructedOmega e U z) * reconstructedR e U z)
      (quadrant η) := by
  refine ⟨(contDiffOn_const.mul (reconstructedOmega_contDiffOn he hη hηe U).exp).mul
    (reconstructedR_contDiffOn he hη hηe U), ?_⟩
  intro z hz
  classical
  by_cases hn : z = (0, 0)
  · simp [representative, hn, reconstructedR, rectangleIntegral, he.r₁_corner, he.r₂_corner]
  · unfold representative
    rw [dite_eq_left (show z ∈ quadrant η ∧ z ≠ (0, 0) from ⟨hz, hn⟩)]
    exact h.source_r ⟨z, hz, hn⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
all IF-solutions have r in C2 on the entire closed quadrant. No second
scalar derivatives or continuity of P,Q at c are required. -/
theorem gtAxcExistence_radius_C2 {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    ContDiffOn ℝ 2 (reconstructedR e U) (quadrant η) := by
  let g := fun z => |Λ| / 2 * Real.exp (reconstructedOmega e U z) * reconstructedR e U z
  have hg := ifSystem_radiusSource_C1 he hη hηe U Q h
  have hX : ContDiffOn ℝ 1 (primitiveX (representative U.gr)) (quadrant η) := by
    apply (primitiveX_contDiffOn hη hg.1).congr
    intro z hz
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1.1] at ht
    exact hg.2 (x := (t, z.2)) ⟨⟨ht.1, ht.2.trans hz.1.2⟩, hz.2⟩
  have hY : ContDiffOn ℝ 1 (primitiveY (representative U.gr)) (quadrant η) := by
    apply (primitiveY_contDiffOn hη hg.1).congr
    intro z hz
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.2.1] at ht
    exact hg.2 (x := (z.1, t)) ⟨hz.1, ⟨ht.1, ht.2.trans hz.2.2⟩⟩
  have hd₁ : ContDiffOn ℝ 1 (derivWithin e.r₁ (Icc 0 ηe)) (Icc 0 ηe) :=
    he.r₁_regular.derivWithin (uniqueDiffOn_Icc he.eta_pos) (by norm_num)
  have hd₂ : ContDiffOn ℝ 1 (derivWithin e.r₂ (Icc 0 ηe)) (Icc 0 ηe) :=
    he.r₂_regular.derivWithin (uniqueDiffOn_Icc he.eta_pos) (by norm_num)
  have hB : ContDiffOn ℝ 1 (coefficientB e ηe U) (quadrant η) :=
    ((hd₁.comp contDiffOn_fst (fun _ hz => ⟨hz.1.1, hz.1.2.trans hηe⟩)).add hY)
  have hA : ContDiffOn ℝ 1 (coefficientA e ηe U) (quadrant η) :=
    ((hd₂.comp contDiffOn_snd (fun _ hz => ⟨hz.2.1, hz.2.2.trans hηe⟩)).add hX)
  change ContDiffOn ℝ ((1 : WithTop ENat) + 1) (reconstructedR e U) (quadrant η)
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (𝕜 := ℝ) (f := reconstructedR e U) (s := quadrant η) (n := 1)
    ((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη))).mpr
  refine ⟨by simp, (fun z => coefficientB e ηe U z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    coefficientA e ηe U z • ContinuousLinearMap.snd ℝ ℝ ℝ),
    (hB.smul contDiffOn_const).add (hA.smul contDiffOn_const), ?_⟩
  exact fun _ hz => reconstructedR_hasFDerivWithinAt he hη hηe U hz

end CriticalCollapse.AxcEU
