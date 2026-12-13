module

public import CriticalCollapse.Proofs.Bnc04d.Radius
public import CriticalCollapse.Proofs.Bnc04d.Endpoint

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology Bnc04b Bnc04c Ode4

/-- Graph node BNC09-04, : generic vertical
transport on a closed characteristic, with its corner endpoint retained.
The slope and continuity assumptions here are derived for actual jets below. -/
theorem bnc0904_vertical_integral {uEdge η m M a : ℝ} {r T dT F : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) (ha : 0 < a)
    (hT : ContinuousOn T (bncQuadrant uEdge η))
    (hF : ContinuousOn F (bncQuadrant uEdge η))
    (hd : ∀ u ∈ Icc (uEdge-η) uEdge, ∀ v ∈ Ioo uEdge (uEdge+η),
      HasDerivAt (fun t => T (u,t)) (dT (u,v)) v)
    (he : ∀ u ∈ Icc (uEdge-η) uEdge, ∀ v ∈ Ioo uEdge (uEdge+η),
      2*r (u,v)*dT (u,v) = -2*a*partialV (bncQuadrant uEdge η) r (u,v)*T (u,v) + F (u,v))
    {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) :
    (r p)^a*T p = (r (p.1,uEdge))^a*T (p.1,uEdge) +
      ∫ v in uEdge..p.2, (r (p.1,v))^(a-1)*F (p.1,v)/2 := by
  have hmap : MapsTo (fun v => (p.1,v)) (Icc uEdge p.2) (bncQuadrant uEdge η) :=
    fun v hv => ⟨hp.1,⟨hv.1,hv.2.trans hp.2.2⟩⟩
  have hsub : Ioo uEdge p.2 ⊆ Ioo uEdge (uEdge+η) := fun v hv => ⟨hv.1,lt_of_lt_of_le hv.2 hp.2.2⟩
  apply bnc0904_closed_weighted_transport hp.2.1 ha g.lower_pos
    (g.regular.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
    (hT.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
    (fun v hv => (bnc0904_radius_sliceV g hp.1 (hmap (Ioo_subset_Icc_self hv)).2).hasDerivAt
      (Icc_mem_nhds (hsub hv).1 (hsub hv).2))
    (fun v hv => hd p.1 hp.1 v (hsub hv))
    (fun v hv => bnc0904_radius_positive g ⟨hmap (Ioo_subset_Icc_self hv),by
      intro heq
      have hy := congrArg Prod.snd heq
      change v = uEdge at hy
      linarith [hv.1]⟩)
    (Or.inl (fun v hv => (g.slopes (p.1,v) (hmap (Ioo_subset_Icc_self hv))).2.2.1))
    (fun v hv => he p.1 hp.1 v (hsub hv))

/-- Graph node BNC09-04, : generic horizontal
transport on a closed characteristic, with a possible zero-radius right endpoint. -/
theorem bnc0904_horizontal_integral {uEdge η m M a : ℝ} {r T dT F : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) (ha : 0 < a)
    (hT : ContinuousOn T (bncQuadrant uEdge η))
    (hF : ContinuousOn F (bncQuadrant uEdge η))
    (hd : ∀ v ∈ Icc uEdge (uEdge+η), ∀ u ∈ Ioo (uEdge-η) uEdge,
      HasDerivAt (fun t => T (t,v)) (dT (u,v)) u)
    (he : ∀ v ∈ Icc uEdge (uEdge+η), ∀ u ∈ Ioo (uEdge-η) uEdge,
      2*r (u,v)*dT (u,v) = -2*a*partialU (bncQuadrant uEdge η) r (u,v)*T (u,v) + F (u,v))
    {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) :
    (r (uEdge,p.2))^a*T (uEdge,p.2) = (r p)^a*T p +
      ∫ u in p.1..uEdge, (r (u,p.2))^(a-1)*F (u,p.2)/2 := by
  have hmap : MapsTo (fun u => (u,p.2)) (Icc p.1 uEdge) (bncQuadrant uEdge η) :=
    fun u hu => ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hp.2⟩
  have hsub : Ioo p.1 uEdge ⊆ Ioo (uEdge-η) uEdge := fun u hu => ⟨lt_of_le_of_lt hp.1.1 hu.1,hu.2⟩
  apply bnc0904_closed_weighted_transport hp.1.2 ha g.lower_pos
    (g.regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
    (hT.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
    (fun u hu => (bnc0904_radius_sliceU g (hmap (Ioo_subset_Icc_self hu)).1 hp.2).hasDerivAt
      (Icc_mem_nhds (hsub hu).1 (hsub hu).2))
    (fun u hu => hd p.2 hp.2 u (hsub hu))
    (fun u hu => bnc0904_radius_positive g ⟨hmap (Ioo_subset_Icc_self hu),by
      intro heq
      have hx := congrArg Prod.fst heq
      change u = uEdge at hx
      linarith [hu.2]⟩)
    (Or.inr (fun u hu => by
      have hs := (g.slopes (u,p.2) (hmap (Ioo_subset_Icc_self hu))).1
      linarith))
    (fun u hu => he p.2 hp.2 u (hsub hu))

/-- Graph node BNC09-04, : all four actual
corner-reaching formulas, including both punctured axes. The scalar is
only closed-domain C3; the mixed fourth derivatives are derived locally. -/
theorem bnc0904_actual_corner_integrals {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η) φ) p +
      partialU (bncQuadrant uEdge η) r p*partialV (bncQuadrant uEdge η) φ p +
      partialV (bncQuadrant uEdge η) r p*partialU (bncQuadrant uEdge η) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant uEdge η) :
    CharacteristicIdentities (bncQuadrant uEdge η) r φ uEdge p := by
  let D := bncQuadrant uEdge η
  let U := partialU D
  let V := partialV D
  let T2 := (transportJets D φ).1
  let T3 := (transportJets D φ).2.1
  let T1 := (transportJets D φ).2.2.1
  let T0 := (transportJets D φ).2.2.2
  let F2 := fun q => -U r q*T3 q + thirdSource02 D r φ q
  let F3 := fun q => -5*V r q*T2 q + thirdSource02 D r φ q
  let F1 := fun q => -3*U r q*T2 q + thirdSource11 D r φ q
  let F0 := fun q => -5*U r q*T1 q + thirdSource20 D r φ q
  obtain ⟨hleft,htop,hIn,hJn,hIc,hJc⟩ := bnc0904_punctured_patches (uEdge := uEdge) hη
  have hD := (bnc0904_closed_calculus uEdge hη).1
  obtain ⟨c2,c3,c1,c0⟩ := bnc0904_transportJets_continuous hD hφ
  obtain ⟨s02,s11,s20⟩ := bnc0904_sources_continuous hD g.regular hφ
  have cUr := (DoubleNull.contDiffOn_partialU (n := 2) g.regular hD).continuousOn
  have cVr := (DoubleNull.contDiffOn_partialV (n := 2) g.regular hD).continuousOn
  have cf2 : ContinuousOn F2 D := (cUr.neg.mul c3).add s02
  have cf3 : ContinuousOn F3 D := ((cVr.const_mul (-5)).mul c2).add s02
  have cf1 : ContinuousOn F1 D := ((cUr.const_mul (-3)).mul c2).add s11
  have cf0 : ContinuousOn F0 D := ((cUr.const_mul (-5)).mul c1).add s20
  have trV (u : ℝ) (hu : u ∈ Icc (uEdge-η) uEdge)
      (v : ℝ) (hv : v ∈ Ioo uEdge (uEdge+η)) :=
    bnc0904_closed_transport_patch hη ordConnected_Icc ordConnected_Ioc hIc hJn
      htop g.regular hφ (fun q hq => bnc0904_radius_positive g hq) hWave
      (p := (u,v)) ⟨hu,⟨hv.1,hv.2.le⟩⟩
  have trU (v : ℝ) (hv : v ∈ Icc uEdge (uEdge+η))
      (u : ℝ) (hu : u ∈ Ioo (uEdge-η) uEdge) :=
    bnc0904_closed_transport_patch hη ordConnected_Ico ordConnected_Icc hIn hJc
      hleft g.regular hφ (fun q hq => bnc0904_radius_positive g hq) hWave
      (p := (u,v)) ⟨⟨hu.1.le,hu.2⟩,hv⟩
  have d2 : ∀ u ∈ Icc (uEdge-η) uEdge, ∀ v ∈ Ioo uEdge (uEdge+η),
      HasDerivAt (fun t => T2 (u,t)) ((-U r (u,v)*T3 (u,v)-5*V r (u,v)*T2 (u,v)+thirdSource02 D r φ (u,v))/(2*r (u,v))) v := by
    intro u hu v hv
    exact (trV u hu v hv).1.hasDerivAt (Ioc_mem_nhds hv.1 hv.2)
  have d3 : ∀ v ∈ Icc uEdge (uEdge+η), ∀ u ∈ Ioo (uEdge-η) uEdge,
      HasDerivAt (fun t => T3 (t,v)) ((-U r (u,v)*T3 (u,v)-5*V r (u,v)*T2 (u,v)+thirdSource02 D r φ (u,v))/(2*r (u,v))) u := by
    intro v hv u hu
    exact (trU v hv u hu).2.1.hasDerivAt (Ico_mem_nhds hu.1 hu.2)
  have d1 : ∀ u ∈ Icc (uEdge-η) uEdge, ∀ v ∈ Ioo uEdge (uEdge+η),
      HasDerivAt (fun t => T1 (u,t)) ((-3*U r (u,v)*T2 (u,v)-3*V r (u,v)*T1 (u,v)+thirdSource11 D r φ (u,v))/(2*r (u,v))) v := by
    intro u hu v hv
    exact (trV u hu v hv).2.2.1.hasDerivAt (Ioc_mem_nhds hv.1 hv.2)
  have d0 : ∀ u ∈ Icc (uEdge-η) uEdge, ∀ v ∈ Ioo uEdge (uEdge+η),
      HasDerivAt (fun t => T0 (u,t)) ((-5*U r (u,v)*T1 (u,v)-V r (u,v)*T0 (u,v)+thirdSource20 D r φ (u,v))/(2*r (u,v))) v := by
    intro u hu v hv
    exact (trV u hu v hv).2.2.2.hasDerivAt (Ioc_mem_nhds hv.1 hv.2)
  have rV (u : ℝ) (hu : u ∈ Icc (uEdge-η) uEdge)
      (v : ℝ) (hv : v ∈ Ioo uEdge (uEdge+η)) : r (u,v) ≠ 0 :=
    (bnc0904_radius_positive g (htop ⟨hu,⟨hv.1,hv.2.le⟩⟩)).ne'
  have rU (v : ℝ) (hv : v ∈ Icc uEdge (uEdge+η))
      (u : ℝ) (hu : u ∈ Ioo (uEdge-η) uEdge) : r (u,v) ≠ 0 :=
    (bnc0904_radius_positive g (hleft ⟨⟨hu.1.le,hu.2⟩,hv⟩)).ne'
  have row2 := bnc0904_vertical_integral g (a := (5/2:ℝ)) (by norm_num) (dT := fun q => (-U r q*T3 q-5*V r q*T2 q+thirdSource02 D r φ q)/(2*r q)) c2 cf2 d2
    (by intro u hu v hv; dsimp [F2]; field_simp [rV u hu v hv]; ring) hp.1
  have row3 := bnc0904_horizontal_integral g (a := (1/2:ℝ)) (by norm_num) (dT := fun q => (-U r q*T3 q-5*V r q*T2 q+thirdSource02 D r φ q)/(2*r q)) c3 cf3 d3
    (by intro v hv u hu; dsimp [F3]; field_simp [rU v hv u hu]; ring) hp.1
  have row1 := bnc0904_vertical_integral g (a := (3/2:ℝ)) (by norm_num) (dT := fun q => (-3*U r q*T2 q-3*V r q*T1 q+thirdSource11 D r φ q)/(2*r q)) c1 cf1 d1
    (by intro u hu v hv; dsimp [F1]; field_simp [rV u hu v hv]; ring) hp.1
  have row0 := bnc0904_vertical_integral g (a := (1/2:ℝ)) (by norm_num) (dT := fun q => (-5*U r q*T1 q-V r q*T0 q+thirdSource20 D r φ q)/(2*r q)) c0 cf0 d0
    (by intro u hu v hv; dsimp [F0]; field_simp [rV u hu v hv]; ring) hp.1
  norm_num only [show (5/2:ℝ)-1=3/2 by norm_num] at row2
  norm_num only [show (3/2:ℝ)-1=1/2 by norm_num] at row1
  norm_num only [show (1/2:ℝ)-1= -(1/2) by norm_num] at row3 row0
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨row2,?_,row1,row0⟩
  have hneg : (∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*F3 (u,p.2)/2) =
      -(∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
        (5*V r (u,p.2)*T2 (u,p.2)-thirdSource02 D r φ (u,p.2))/2) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext u
    dsimp [F3]
    ring
  rw [hneg] at row3
  linarith

/-- Graph node BNC09-04, : the weighted
corner term tends to zero for every positive power and every continuous
closed-domain jet. This applies to powers 5/2,3/2,1/2 in the four rows. -/
theorem bnc0904_weighted_corner_limit {uEdge η a : ℝ} (hη : 0 < η)
    (ha : 0 < a) {r T : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (bncQuadrant uEdge η)) (hr0 : r (uEdge,uEdge)=0)
    (hT : ContinuousOn T (bncQuadrant uEdge η)) :
    Tendsto (fun p => (r p)^a*T p)
      (𝓝[bncQuadrant uEdge η] (uEdge,uEdge)) (𝓝 0) := by
  have hc : (uEdge,uEdge) ∈ bncQuadrant uEdge η :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hcont : ContinuousOn (fun p => (r p)^a*T p) (bncQuadrant uEdge η) :=
    fun p hp => ((hr.rpow_const (fun _ _ => Or.inr ha.le)) p hp).mul (hT p hp)
  have ht := (hcont (uEdge,uEdge) hc).tendsto
  simpa only [Pi.mul_apply,hr0,Real.zero_rpow ha.ne',zero_mul] using ht

end CriticalCollapse.Bnc04d
