module

public import CriticalCollapse.Proofs.Defs146.Axc2bClassicalSolve

@[expose] public section

namespace CriticalCollapse.Defs146

open Set MeasureTheory Bnc04b Bnc04c Bnc04d

/-- GT-CENTRE-THEOREM L.794–796: the literal homogeneous
characteristic integral, with q=3,lambda=1 for M and q=1,lambda=3
for Q1 and P1. The zero representative only assigns the corner endpoint. -/
noncomputable def axc2bKernelIntegral (uEdge η : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (q lambda : ℝ) (f : QuadrantFields uEdge η) (p : ℝ × ℝ) : ℝ :=
  (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
    lambda*characteristicCoefficient uEdge η vertical r p t *
      (r (characteristicPoint uEdge vertical p t))^(q/2-1) *
      axc2bRepresentative f (characteristicPoint uEdge vertical p t)/2)/(r p)^(q/2)

/-- GT-CENTRE-THEOREM L.794–796: the literal l1/l2 source integral. -/
noncomputable def axc2bSourceIntegral (uEdge : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (q : ℝ) {η : ℝ} (f : QuadrantFields uEdge η) (p : ℝ × ℝ) : ℝ :=
  (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
    (r (characteristicPoint uEdge vertical p t))^(q/2-1) *
      axc2bRepresentative f (characteristicPoint uEdge vertical p t)/2)/(r p)^(q/2)

/-- Graph node GT-CT-AXC2b (L.794–806): the bounded extended row
is exactly the source's classical integral on every bounded continuous
off-corner input, including characteristics starting at the corner. -/
theorem gtCtAxc2b_row_integral {uEdge η m M q lambda : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hq : 0 < q) (hlambda : 0 ≤ lambda) {f : QuadrantFields uEdge η}
    (hf : Continuous (fun p => f p)) (p : bncPuncturedQuadrant uEdge η) :
    geometricRow hη g vertical hq hlambda f p =
      axc2bKernelIntegral uEdge η r vertical q lambda f p := by
  have hc := bnc0904_characteristicMap_continuous_field vertical
    (gtCtAxc2b_representative_continuous hf) f
    (fun z => ((gtCtAxc2b_representative f).1 z).symm) p
  rw [bnc0904_geometricRow_integral hη g vertical hq hlambda f p
    (bnc0904_geometricRow_integrable hη g vertical hq hlambda f p hc)]
  unfold axc2bKernelIntegral
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  have hv : f (characteristicMap uEdge η vertical p t) =
      axc2bRepresentative f (characteristicPoint uEdge vertical p t) := by
    rw [← bnc0904_characteristicMap_coe vertical p ht]
    exact ((gtCtAxc2b_representative f).1 _).symm
  change characteristicKernel uEdge η r vertical p q lambda t *
    f (characteristicMap uEdge η vertical p t) = _
  rw [hv]
  unfold characteristicKernel
  ring

/-- Graph node GT-CT-AXC2b (L.794–806): division by the cross slope
cancels it inside the actual source integral. Only boundedness and C0 on
the punctured domain are needed; no closed second scalar jet is assumed. -/
theorem gtCtAxc2b_sourceRow_integral {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hq : 0 < q) {f : QuadrantFields uEdge η}
    (hf : Continuous (fun p => f p)) (p : bncPuncturedQuadrant uEdge η) :
    sourceRow hη g vertical hq f p = axc2bSourceIntegral uEdge r vertical q f p := by
  change geometricRow hη g vertical hq (show (0:ℝ)≤1 by norm_num) (divideSlope g vertical f) p = _
  rw [gtCtAxc2b_row_integral hη g vertical hq (show (0:ℝ)≤1 by norm_num)
    (gtCtAxc2b_divideSlope_continuous hη g vertical hf) p]
  unfold axc2bKernelIntegral axc2bSourceIntegral
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  have hz := bnc0904_characteristicPoint_punctured vertical p.property.1 ht
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1 (Ioo_subset_Icc_self ht)
  have hne := (bnc0904_crossSlope_pos g vertical hm).ne'
  have he : characteristicCoefficient uEdge η vertical r p t =
      crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t) := by
    cases vertical <;> rfl
  have hrep : axc2bRepresentative (divideSlope g vertical f) (characteristicPoint uEdge vertical p t) =
      (crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t))⁻¹ *
        axc2bRepresentative f (characteristicPoint uEdge vertical p t) := by
    rw [(gtCtAxc2b_representative (divideSlope g vertical f)).1 ⟨_,hz⟩,
      (gtCtAxc2b_representative f).1 ⟨_,hz⟩]
    rfl
  dsimp only
  rw [hrep,he]
  field_simp [hne]

/-- Graph node GT-CT-AXC2b (L.794–806): literal integral equations and
bounded-operator equations are equivalent on continuous bounded inputs.
The source sign sigma is +1 vertically and -1 horizontally. -/
theorem gtCtAxc2b_row_eq_iff {uEdge η m M q lambda : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hq : 0 < q) (hlambda : 0 ≤ lambda) (sigma : ℝ)
    (Y H E L : QuadrantFields uEdge η)
    (hH : Continuous (fun p => H p)) (hL : Continuous (fun p => L p)) :
    Y = geometricRow hη g vertical hq hlambda H + edgeRow hη g vertical hq E +
      sigma • sourceRow hη g vertical hq L ↔
    ∀ p : bncPuncturedQuadrant uEdge η,
      Y p = axc2bKernelIntegral uEdge η r vertical q lambda H p +
        edgeWeight uEdge r vertical q p * E p +
        sigma * axc2bSourceIntegral uEdge r vertical q L p := by
  have hp (p : bncPuncturedQuadrant uEdge η) :
      (geometricRow hη g vertical hq hlambda H + edgeRow hη g vertical hq E +
        sigma • sourceRow hη g vertical hq L) p =
      axc2bKernelIntegral uEdge η r vertical q lambda H p +
        edgeWeight uEdge r vertical q p * E p +
        sigma * axc2bSourceIntegral uEdge r vertical q L p := by
    change geometricRow hη g vertical hq hlambda H p + edgeRow hη g vertical hq E p +
      sigma * sourceRow hη g vertical hq L p = _
    rw [gtCtAxc2b_row_integral hη g vertical hq hlambda hH p,
      gtCtAxc2b_sourceRow_integral hη g vertical hq hL p]
    rfl
  constructor
  · intro h p
    rw [h]
    exact hp p
  · intro h
    apply lp.ext
    funext p
    exact (h p).trans (hp p).symm

end CriticalCollapse.Defs146
