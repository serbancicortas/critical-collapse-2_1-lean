module

public import CriticalCollapse.Proofs.Bnc04d.GeometricRows

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- Bounded pointwise multiplication on the source supremum space,
. Used for weighted edge data and divided source data. -/
noncomputable def boundedMultiplier {α : Type*} (a : α → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (ha : ∀ x, |a x| ≤ K) : BoundedFields α →L[ℝ] BoundedFields α :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => a x*f x,memℓp_infty ⟨K*‖f‖,by
        rintro _ ⟨x,rfl⟩
        change |a x*f x| ≤ K*‖f‖
        rw [abs_mul]
        exact mul_le_mul (ha x) (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
          (abs_nonneg _) hK⟩⟩
      map_add' := by intro f g; apply lp.ext; funext x; change a x*(f x+g x) = a x*f x+a x*g x; ring
      map_smul' := by intro c f; apply lp.ext; funext x; change a x*(c*f x) = c*(a x*f x); ring }
    K (by
      intro f
      apply lp.norm_le_of_forall_le (mul_nonneg hK (norm_nonneg f))
      intro x
      change |a x*f x| ≤ K*‖f‖
      rw [abs_mul]
      exact mul_le_mul (ha x) (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
        (abs_nonneg _) hK)

/-- Graph node BNC09-04: the sup norm bounds bounded
pointwise multiplication by its multiplier bound. -/
theorem bnc0904_boundedMultiplier_norm {α : Type*} (a : α → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (ha : ∀ x, |a x| ≤ K) : ‖boundedMultiplier a K hK ha‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ hK _

/-- The positive cross slope multiplying the scalar jet in a row,
: a_tilde vertically, b_tilde horizontally. -/
noncomputable def crossSlope (uEdge η : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (p : ℝ × ℝ) : ℝ :=
  if vertical then -partialU (bncQuadrant uEdge η) r p
  else partialV (bncQuadrant uEdge η) r p

/-- Graph node BNC09-04: the reciprocal cross
slope is bounded using only the source geometric lower bound. -/
theorem bnc0904_crossSlope_inv_bound {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (p : bncPuncturedQuadrant uEdge η) : |(crossSlope uEdge η r vertical p)⁻¹| ≤ 1/m := by
  have hs : m ≤ crossSlope uEdge η r vertical p := by
    cases vertical
    · exact (g.slopes p p.property.1).2.2.1
    · exact (g.slopes p p.property.1).1
  rw [abs_of_pos (inv_pos.mpr (g.lower_pos.trans_le hs)),one_div]
  exact inv_anti₀ g.lower_pos hs

/-- Division of bounded source terms by the positive cross slope,
. It converts the coefficient-weighted row into the
unweighted L_ij forcing integral without any new hypothesis on the data. -/
noncomputable def divideSlope {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) (vertical : Bool) :
    QuadrantFields uEdge η →L[ℝ] QuadrantFields uEdge η :=
  boundedMultiplier (fun p => (crossSlope uEdge η r vertical p)⁻¹)
    (1/m) (one_div_nonneg.mpr g.lower_pos.le) (bnc0904_crossSlope_inv_bound g vertical)

/-- The bounded source forcing row in, obtained by
cancelling its positive cross coefficient against the divided source. -/
noncomputable def sourceRow {uEdge η m M q : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) :
    QuadrantFields uEdge η →L[ℝ] QuadrantFields uEdge η :=
  (geometricRow hη g vertical hq (show (0:ℝ) ≤ 1 by norm_num)).comp (divideSlope g vertical)

/-- Graph node BNC09-04: radius increases from
the prescribed edge toward p, so all weighted edge factors are at most one. -/
theorem bnc0904_characteristic_radius_order {uEdge η m M : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (p : bncPuncturedQuadrant uEdge η) :
    0 ≤ r (characteristicPoint uEdge vertical p 0) ∧
    r (characteristicPoint uEdge vertical p 0) ≤ r p := by
  have hL := bnc0904_characteristicLength_nonneg vertical p.property.1
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1
    (show (0:ℝ) ∈ Icc 0 (characteristicLength uEdge vertical p) from ⟨le_rfl,hL⟩)
  have hstart : 0 ≤ r (characteristicPoint uEdge vertical p 0) := by
    have hgap : 0 ≤ (characteristicPoint uEdge vertical p 0).2-
        (characteristicPoint uEdge vertical p 0).1 := by linarith [hm.1.2,hm.2.1]
    exact (mul_nonneg g.lower_pos.le hgap).trans (bnc0904_radius_comparison g hm).1
  have hc := (bnc0904_characteristic_continuous hη g vertical p.property.1).1
  obtain ⟨hl,_⟩ := bnc0904_interval_slopes hL hc
    (fun t ht => bnc0904_characteristicRadius_derivative g vertical p.property.1 ht)
    (fun t ht => ⟨(bnc0904_characteristic_slopes g vertical p.property.1 (Ioo_subset_Icc_self ht)).1,
      (bnc0904_characteristic_slopes g vertical p.property.1 (Ioo_subset_Icc_self ht)).2.1⟩)
  have hend : characteristicPoint uEdge vertical p (characteristicLength uEdge vertical p) = p := by
    cases vertical <;> simp [characteristicPoint,characteristicLength]
  rw [hend] at hl
  exact ⟨hstart,by nlinarith [mul_nonneg g.lower_pos.le hL]⟩

/-- The source weighted edge factor r(edge)^(q/2)/r(p)^(q/2),
; its corner value is zero for every q>0. -/
noncomputable def edgeWeight (uEdge : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  (r (characteristicPoint uEdge vertical p 0))^(q/2)/(r p)^(q/2)

/-- Graph node BNC09-04: weighted edge factors
are bounded by one, including the vanishing corner endpoint. -/
theorem bnc0904_edgeWeight_bound {uEdge η m M q : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (p : bncPuncturedQuadrant uEdge η) :
    |edgeWeight uEdge r vertical q p| ≤ 1 := by
  obtain ⟨h0,hle⟩ := bnc0904_characteristic_radius_order hη g vertical p
  have hden : 0 < (r p)^(q/2) := Real.rpow_pos_of_pos (bnc0904_radius_positive g p.property) _
  rw [edgeWeight,abs_of_nonneg (div_nonneg (Real.rpow_nonneg h0 _) hden.le),div_le_one hden]
  exact Real.rpow_le_rpow h0 hle (by linarith)

/-- Weighted prescribed edge data as a bounded field,.
The edge values are supplied as bounded profiles on their characteristics. -/
noncomputable def edgeRow {uEdge η m M q : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) :
    QuadrantFields uEdge η →L[ℝ] QuadrantFields uEdge η :=
  boundedMultiplier (fun p => edgeWeight uEdge r vertical q p) 1 (by norm_num)
    (bnc0904_edgeWeight_bound hη g vertical hq)

/-- The actual affine forcing of, for independent
bounded prescribed edge jets ((e2,e3),(e1,e0)) and bounded sources L02,L11,L20.
The negative horizontal source sign is the source's x orientation. -/
noncomputable def cornerForcing {uEdge η m M : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (e : (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η))
    (L02 L11 L20 : QuadrantFields uEdge η) :
    (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η) :=
  ((edgeRow hη g true (show (0:ℝ)<5 by norm_num) e.1.1 +
      sourceRow hη g true (show (0:ℝ)<5 by norm_num) L02,
    edgeRow hη g false (show (0:ℝ)<1 by norm_num) e.1.2 -
      sourceRow hη g false (show (0:ℝ)<1 by norm_num) L02),
   (edgeRow hη g true (show (0:ℝ)<3 by norm_num) e.2.1 +
      sourceRow hη g true (show (0:ℝ)<3 by norm_num) L11,
    edgeRow hη g true (show (0:ℝ)<1 by norm_num) e.2.2 +
      sourceRow hη g true (show (0:ℝ)<1 by norm_num) L20))

/-- The source block-lower-triangular geometric operator,. Its rows are genuine geometric integral extensions. -/
noncomputable def cornerOperator {uEdge η m M : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ((QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η)) →L[ℝ]
    ((QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η)) :=
  thirdBlock
    (thirdLoop (geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)))
    (geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num))
    (geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))

end CriticalCollapse.Bnc04d
