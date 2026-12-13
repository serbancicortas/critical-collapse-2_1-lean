module

public import CriticalCollapse.Proofs.Axc2b167.Axis

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set MeasureTheory Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–796): on a
characteristic avoiding c, the actual weighted transport is precisely the
bounded affine row. Boundedness of its output is a conclusion of the row,
not a hypothesis about the actual jet. -/
theorem gtCtAxc2b_row_of_transport {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda) (sigma : ℝ)
    (H E L : QuadrantFields uEdge η)
    (hH : Continuous (fun p => H p)) (hL : Continuous (fun p => L p))
    (p : bncPuncturedQuadrant uEdge η) (Y : ℝ)
    (hm : MapsTo (characteristicPoint uEdge vertical p)
      (Icc 0 (characteristicLength uEdge vertical p)) (bncPuncturedQuadrant uEdge η))
    (ht : (r p)^(q/2)*Y =
      (r (characteristicPoint uEdge vertical p 0))^(q/2)*E p +
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          (lambda*characteristicCoefficient uEdge η vertical r p t*
            axc2bRepresentative H (characteristicPoint uEdge vertical p t) +
            sigma*axc2bRepresentative L (characteristicPoint uEdge vertical p t))/2) :
    Y = geometricRow hη g vertical hq hlambda H p + edgeRow hη g vertical hq E p +
      sigma*sourceRow hη g vertical hq L p := by
  let c := characteristicPoint uEdge vertical p
  let len := characteristicLength uEdge vertical p
  let A := fun t => lambda*characteristicCoefficient uEdge η vertical r p t*
    (r (c t))^(q/2-1)*axc2bRepresentative H (c t)/2
  let B := fun t => (r (c t))^(q/2-1)*axc2bRepresentative L (c t)/2
  have hlen : 0 ≤ len := bnc0904_characteristicLength_nonneg vertical p.property.1
  have hc : Continuous c := by
    cases vertical
    · change Continuous (fun t : ℝ => (uEdge-t,p.val.2))
      fun_prop
    · change Continuous (fun t : ℝ => (p.val.1,uEdge+t))
      fun_prop
  have hr := (g.regular.continuousOn.mono sdiff_subset).comp hc.continuousOn hm
  have hw := hr.rpow_const (p := q/2-1)
    (fun t ht => Or.inl (bnc0904_radius_positive g (hm ht)).ne')
  have hcoef : ContinuousOn (fun t => characteristicCoefficient uEdge η vertical r p t)
      (Icc 0 len) := by
    have hh := (bnc0904_crossSlope_continuous hη g vertical).comp hc.continuousOn
      (fun t ht => (hm ht).1)
    convert hh using 1
    funext t
    cases vertical <;> rfl
  have hcH := (gtCtAxc2b_representative_continuous hH).comp hc.continuousOn hm
  have hcL := (gtCtAxc2b_representative_continuous hL).comp hc.continuousOn hm
  have hiA : IntervalIntegrable A volume 0 len :=
    ((((hcoef.const_mul lambda).mul hw).mul hcH).div_const 2).intervalIntegrable_of_Icc hlen
  have hiB : IntervalIntegrable B volume 0 len :=
    ((hw.mul hcL).div_const 2).intervalIntegrable_of_Icc hlen
  have he : (∫ t in (0:ℝ)..len,
        (r (c t))^(q/2-1)*(lambda*characteristicCoefficient uEdge η vertical r p t*
          axc2bRepresentative H (c t)+sigma*axc2bRepresentative L (c t))/2) =
      (∫ t in (0:ℝ)..len, A t)+sigma*(∫ t in (0:ℝ)..len, B t) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hiA (hiB.const_mul sigma)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [A,B]
    ring
  rw [he] at ht
  rw [gtCtAxc2b_row_integral hη g vertical hq hlambda hH p,
    gtCtAxc2b_sourceRow_integral hη g vertical hq hL p]
  change Y = (∫ t in (0:ℝ)..len, A t)/(r p)^(q/2) +
    ((r (c 0))^(q/2)/(r p)^(q/2))*E p +
      sigma*((∫ t in (0:ℝ)..len, B t)/(r p)^(q/2))
  have hd : (r p)^(q/2) ≠ 0 :=
    (Real.rpow_pos_of_pos (bnc0904_radius_positive g p.property) _).ne'
  have hy : Y = ((r (c 0))^(q/2)*E p +
      (∫ t in (0:ℝ)..len, A t)+sigma*(∫ t in (0:ℝ)..len, B t))/(r p)^(q/2) :=
    (eq_div_iff hd).mpr (by linarith [ht])
  rw [hy]
  ring

end CriticalCollapse.Axc2b167
