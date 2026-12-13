module

public import CriticalCollapse.Proofs.Bnc04d.Forcing
public import CriticalCollapse.Proofs.Bnc04d.Corner

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- A closed continuous field restricted to the bounded carrier of
. Its bound is qualitative compactness, not a node premise. -/
noncomputable def closedField {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) : QuadrantFields uEdge η :=
  ⟨fun p => F p,bnc0904_closed_bounded hF⟩

/-- The prescribed edge profile of an actual closed continuous jet,
. It includes the assigned finite value at c. -/
noncomputable def closedEdgeField {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) (vertical : Bool) :
    QuadrantFields uEdge η := by
  refine ⟨fun p => F (characteristicPoint uEdge vertical p 0),?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  exact (bnc0904_boundedFields_iff _).mpr ⟨C,fun p => by
      have hm := bnc0904_characteristicPoint_mem vertical p.property.1
        (show (0:ℝ) ∈ Icc 0 (characteristicLength uEdge vertical p) from
          ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical p.property.1⟩)
      simpa only [Real.norm_eq_abs] using hC _ hm⟩

/-- Graph node BNC09-04: cross slopes are
continuous within the closed quadrant. -/
theorem bnc0904_crossSlope_continuous {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool) :
    ContinuousOn (crossSlope uEdge η r vertical) (bncQuadrant uEdge η) := by
  have hD := (bnc0904_closed_calculus uEdge hη).1
  cases vertical
  · exact (DoubleNull.contDiffOn_partialV (n := 2) g.regular hD).continuousOn
  · exact (DoubleNull.contDiffOn_partialU (n := 2) g.regular hD).continuousOn.neg

/-- Graph node BNC09-04: positive cross slopes
have no zero anywhere on the closed source quadrant. -/
theorem bnc0904_crossSlope_pos {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) (vertical : Bool) {p : ℝ × ℝ}
    (hp : p ∈ bncQuadrant uEdge η) : 0 < crossSlope uEdge η r vertical p := by
  apply g.lower_pos.trans_le
  cases vertical
  · exact (g.slopes p hp).2.2.1
  · exact (g.slopes p hp).1

/-- Graph node BNC09-04: the constructed source
forcing row equals the literal source L_ij integral on actual closed fields. -/
theorem bnc0904_sourceRow_closed_integral {uEdge η m M q : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η))
    (p : bncPuncturedQuadrant uEdge η) :
    sourceRow hη g vertical hq (closedField hF) p =
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          F (characteristicPoint uEdge vertical p t)/2)/(r p)^(q/2) := by
  have hG : ContinuousOn (fun q => F q/crossSlope uEdge η r vertical q) (bncQuadrant uEdge η) :=
    hF.div (bnc0904_crossSlope_continuous hη g vertical)
      (fun q hq => (bnc0904_crossSlope_pos g vertical hq).ne')
  have hval (q : bncPuncturedQuadrant uEdge η) :
      divideSlope g vertical (closedField hF) q = F q/crossSlope uEdge η r vertical q := by
    change (crossSlope uEdge η r vertical q)⁻¹*F q = _
    ring
  change geometricRow hη g vertical hq (show (0:ℝ)≤1 by norm_num)
    (divideSlope g vertical (closedField hF)) p = _
  rw [bnc0904_geometricRow_closed_integral hη g vertical hq (show (0:ℝ)≤1 by norm_num)
    hG _ hval p]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1 (Ioo_subset_Icc_self ht)
  have hne := (bnc0904_crossSlope_pos g vertical hm).ne'
  have he : characteristicCoefficient uEdge η vertical r p t =
      crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t) := by
    cases vertical <;> rfl
  dsimp only
  rw [he]
  field_simp [hne]

/-- Graph node BNC09-04, : every actual
continuous closed source gives an integrable characteristic RHS, including
the half-power endpoint weight. -/
theorem bnc0904_characteristic_rhs_integrable {uEdge η m M q : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η))
    (p : bncPuncturedQuadrant uEdge η) :
    IntervalIntegrable (fun t => (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
      F (characteristicPoint uEdge vertical p t)/2) volume 0 (characteristicLength uEdge vertical p) := by
  have hc : Continuous (characteristicPoint uEdge vertical p) := by
    cases vertical
    · change Continuous (fun t : ℝ => (uEdge-t,p.val.2))
      fun_prop
    · change Continuous (fun t : ℝ => (p.val.1,uEdge+t))
      fun_prop
  have hm : MapsTo (characteristicPoint uEdge vertical p)
      (Icc 0 (characteristicLength uEdge vertical p)) (bncQuadrant uEdge η) :=
    fun t ht => bnc0904_characteristicPoint_mem vertical p.property.1 ht
  exact bnc0904_endpoint_integrable (bnc0904_characteristicLength_nonneg vertical p.property.1)
    (show 0 < q/2 by linarith) g.lower_pos
    (bnc0904_characteristic_continuous hη g vertical p.property.1).1
    (hF.comp hc.continuousOn hm)
    (fun t ht => bnc0904_characteristicRadius_derivative g vertical p.property.1 ht)
    (fun t ht => bnc0904_radius_positive g (bnc0904_characteristicPoint_punctured vertical p.property.1 ht))
    (Or.inl (fun t ht => (bnc0904_characteristic_slopes g vertical p.property.1 (Ioo_subset_Icc_self ht)).1))

/-- Graph node BNC09-04: exact reparametrization
between characteristic lengths and the manuscript's u,v integration. -/
theorem bnc0904_characteristicIntegral_reparam (uEdge : ℝ) (vertical : Bool)
    (p : ℝ × ℝ) (F : ℝ × ℝ → ℝ) :
    (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      F (characteristicPoint uEdge vertical p t)) =
    if vertical then (∫ v in uEdge..p.2, F (p.1,v))
    else (∫ u in p.1..uEdge, F (u,p.2)) := by
  cases vertical
  · change (∫ t in (0:ℝ)..uEdge-p.1, F (uEdge-t,p.2)) = ∫ u in p.1..uEdge, F (u,p.2)
    simpa using intervalIntegral.integral_comp_sub_left
      (a := 0) (b := uEdge-p.1) (fun u => F (u,p.2)) uEdge
  · change (∫ t in (0:ℝ)..p.2-uEdge, F (p.1,uEdge+t)) = ∫ v in uEdge..p.2, F (p.1,v)
    simpa using intervalIntegral.integral_comp_add_left
      (a := 0) (b := p.2-uEdge) (fun v => F (p.1,v)) uEdge

/-- Graph node BNC09-04: a literal weighted
transport identity implies its row of the constructed affine system.
This is an algebraic assembly helper; the actual transports are proved in Corner. -/
theorem bnc0904_row_affine_identity {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {Y H L : ℝ × ℝ → ℝ}
    (hY : ContinuousOn Y (bncQuadrant uEdge η))
    (hH : ContinuousOn H (bncQuadrant uEdge η))
    (hL : ContinuousOn L (bncQuadrant uEdge η))
    (p : bncPuncturedQuadrant uEdge η)
    (htransport : (r p)^(q/2)*Y p =
      (r (characteristicPoint uEdge vertical p 0))^(q/2)*Y (characteristicPoint uEdge vertical p 0) +
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          (lambda*crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t)*
            H (characteristicPoint uEdge vertical p t)+L (characteristicPoint uEdge vertical p t))/2) :
    Y p = geometricRow hη g vertical hq hlambda (closedField hH) p +
      (edgeRow hη g vertical hq (closedEdgeField hY vertical) p +
        sourceRow hη g vertical hq (closedField hL) p) := by
  let G := fun z => lambda*crossSlope uEdge η r vertical z*H z
  have hG : ContinuousOn G (bncQuadrant uEdge η) :=
    ((bnc0904_crossSlope_continuous hη g vertical).const_mul lambda).mul hH
  let I := fun F : ℝ × ℝ → ℝ => ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
    (r (characteristicPoint uEdge vertical p t))^(q/2-1)*F (characteristicPoint uEdge vertical p t)/2
  have hiG := bnc0904_characteristic_rhs_integrable hη g vertical hq hG p
  have hiL := bnc0904_characteristic_rhs_integrable hη g vertical hq hL p
  have heI : (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          (G (characteristicPoint uEdge vertical p t)+L (characteristicPoint uEdge vertical p t))/2) =
      I G+I L := by
    rw [← intervalIntegral.integral_add hiG hiL]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  change (r p)^(q/2)*Y p = _ + _ at htransport
  rw [heI] at htransport
  have hrow : geometricRow hη g vertical hq hlambda (closedField hH) p = I G/(r p)^(q/2) := by
    rw [bnc0904_geometricRow_closed_integral hη g vertical hq hlambda hH _ (fun _ => rfl) p]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have he : characteristicCoefficient uEdge η vertical r p t =
        crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t) := by
      cases vertical <;> rfl
    dsimp only
    rw [he]
    dsimp [G]
    ring
  have hedge : edgeRow hη g vertical hq (closedEdgeField hY vertical) p =
      (r (characteristicPoint uEdge vertical p 0))^(q/2)/(r p)^(q/2)*
        Y (characteristicPoint uEdge vertical p 0) := rfl
  rw [hrow,hedge,bnc0904_sourceRow_closed_integral hη g vertical hq hL p]
  have hden : (r p)^(q/2) ≠ 0 := (Real.rpow_pos_of_pos (bnc0904_radius_positive g p.property) _).ne'
  change Y p = I G/(r p)^(q/2)+(_+I L/(r p)^(q/2))
  calc
    Y p = ((r (characteristicPoint uEdge vertical p 0))^(q/2)*
        Y (characteristicPoint uEdge vertical p 0)+I G+I L)/(r p)^(q/2) :=
      (eq_div_iff hden).mpr (by linarith)
    _ = _ := by ring

/-- Actual closed-domain edge jets in the block ordering of. Compactness supplies their boundedness, including the corner. -/
noncomputable def actualEdges {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η) :=
  let C := bnc0904_transportJets_continuous (bnc0904_closed_calculus uEdge hη).1 hφ
  ((closedEdgeField C.1 true,closedEdgeField C.2.1 false),
    (closedEdgeField C.2.2.1 true,closedEdgeField C.2.2.2 true))

/-- The three bounded actual lower-jet sources,,
restricted from the closed C3 fields to the punctured source carrier. -/
noncomputable def actualSources {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η :=
  let C := bnc0904_sources_continuous (bnc0904_closed_calculus uEdge hη).1 hr hφ
  (closedField C.1,closedField C.2.1,closedField C.2.2)

/-- The actual edge/source forcing b of.
Its boundedness follows from the constructed bounded row operators and
qualitative compactness of the actual jets and sources. -/
noncomputable def actualCornerForcing {uEdge η m M : ℝ}
    (hη : 0 < η) {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η) :=
  let S := actualSources hη g.regular hφ
  cornerForcing hη g (actualEdges hη hφ) S.1 S.2.1 S.2.2

end CriticalCollapse.Bnc04d
