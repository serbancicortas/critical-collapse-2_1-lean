module

public import CriticalCollapse.Proofs.RiiEps.BondiSliceIdentification
public import CriticalCollapse.Proofs.RiiEps.RadialChart
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set BdBondi BondiConv2

/-- Graph nodes RIIE1-BD and RIIE1-CIN (source L.896): regularity of
the source radial operator, with both partials on the original domain. -/
theorem radial_operator_contDiffOn {D : Set (ℝ × ℝ)}
    {r F : ℝ × ℝ → ℝ} {k : ℕ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ (k+1 : ℕ) r D)
    (hF : ContDiffOn ℝ (k+1 : ℕ) F D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    ContDiffOn ℝ k (radial D r F) D :=
  (Calc.contDiffOn_partialV hD hF).div
    (Calc.contDiffOn_partialV hD hr) hv

/-- Graph nodes RIIE1-BD and RIIE1-CIN (source L.896--898): each
iteration of the Bondi radial operator loses one derivative, without
changing the domain of any frozen partial. -/
theorem iterated_radial_operator_contDiffOn {D : Set (ℝ × ℝ)}
    {r F : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) (j k : ℕ)
    (hr : ContDiffOn ℝ (k+j+1 : ℕ) r D)
    (hF : ContDiffOn ℝ (k+j : ℕ) F D) :
    ContDiffOn ℝ k ((radial D r)^[j] F) D := by
  induction j generalizing F with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    apply ih (hr.of_le (by exact_mod_cast (by omega : k+j+1 ≤ k+(j+1)+1)))
    exact radial_operator_contDiffOn hD
      (hr.of_le (by exact_mod_cast (by omega : k+j+1 ≤ k+(j+1)+1)))
      (by simpa only [Nat.add_assoc] using hF) hv

/-- Graph node RIIE1-CIN (source L.896), endpoint typing bridge:
the derivative of the canonical inverse-radius datum equals the frozen
radial operator at each point of the closed physical cone slice. -/
theorem radialSliceData_first_radial {D : Set (ℝ × ℝ)}
    {r F : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a < b) (hslice : fixedUSlice D u = Icc a b)
    (hr : ContDiffOn ℝ 3 r D) (hF : ContDiffOn ℝ 1 F D)
    (hv : ∀ v ∈ Icc a b, 0 < partialV D r (u,v)) :
    ∀ v ∈ Icc a b,
      derivWithin (radialSliceData r F u a b)
        ((fun w => r (u,w)) '' Icc a b) (r (u,v)) = radial D r F (u,v) := by
  have hpath (k : ℕ) : ContDiff ℝ k (fun v : ℝ => (u,v)) :=
    contDiff_const.prodMk contDiff_id
  have hmap : MapsTo (fun v : ℝ => (u,v)) (Icc a b) D := by
    intro v hv
    change v ∈ fixedUSlice D u
    rwa [hslice]
  have hR : ContDiffOn ℝ 3 (fun w => r (u,w)) (Icc a b) :=
    hr.comp (hpath 3).contDiffOn hmap
  have hFs := hF.comp (hpath 1).contDiffOn hmap
  have hderR (v : ℝ) (hv' : v ∈ Icc a b) :
      derivWithin (fun w => r (u,w)) (Icc a b) v = partialV D r (u,v) := by
    simpa only [hslice] using derivWithin_fixedUSlice_eq_partialV
      (p := (u,v)) (by simpa only [hslice] using uniqueDiffOn_Icc hab v hv')
      (hr.differentiableOn (by norm_num) _ (hmap hv'))
  have hpos : ∀ v ∈ Icc a b, 0 < derivWithin (fun w => r (u,w)) (Icc a b) v := by
    intro v hv'
    rw [hderR v hv']
    exact hv v hv'
  obtain ⟨hends,hRmap,hinverse,_,_⟩ := radial_compact_chart hab hR hR hpos
  have hmono : StrictMonoOn (fun w => r (u,w)) (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hR.continuousOn
      (fun v hv' => ((hR.differentiableOn (by norm_num) v
        (interior_subset hv')).hasDerivWithinAt).mono interior_subset)
      (fun v hv' => hpos v (interior_subset hv'))
  have himage := hR.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  have hsurj := surjOn_image (fun w => r (u,w)) (Icc a b)
  have hscalar : ContDiffOn ℝ 1 (radialSliceData r F u a b)
      ((fun w => r (u,w)) '' Icc a b) := by
    change ContDiffOn ℝ 1 ((fun w => F (u,w)) ∘
      Function.invFunOn (fun w => r (u,w)) (Icc a b)) _
    exact hFs.comp (by simpa only [himage] using
      (hinverse.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)))
      hsurj.mapsTo_invFunOn
  have hpull : EqOn ((radialSliceData r F u a b) ∘ (fun w => r (u,w)))
      (fun w => F (u,w)) (Icc a b) := by
    intro v hv'
    simp only [Function.comp_apply,radialSliceData,hmono.injOn.leftInvOn_invFunOn hv']
  intro v hv'
  have hfirst := radialFirst (r := fun w => r (u,w))
    (hscalar.differentiableOn (by norm_num) _ (mem_image_of_mem _ hv'))
    (hR.differentiableOn (by norm_num) v hv') (mapsTo_image _ _)
    (hpos v hv').ne'
  rw [derivWithin_congr hpull (hpull hv'),hderR v hv'] at hfirst
  have hderF : derivWithin (fun w => F (u,w)) (Icc a b) v = partialV D F (u,v) := by
    simpa only [hslice] using derivWithin_fixedUSlice_eq_partialV
      (p := (u,v)) (by simpa only [hslice] using uniqueDiffOn_Icc hab v hv')
      (hF.differentiableOn (by norm_num) _ (hmap hv'))
  simpa only [hderF,radial] using hfirst

/-- Graph nodes RIIE1-BD and RIIE1-CIN (source L.896--898), full
closed-slice identification through order three. The source's repeated
radial operator equals the canonical inverse-radius derivative, including
both endpoints; no derivative matching estimate is assumed. -/
theorem radialSliceData_iterated_radial {D : Set (ℝ × ℝ)}
    {r F : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a < b) (hslice : fixedUSlice D u = Icc a b)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hF : ContDiffOn ℝ 3 F D) (hv : ∀ p ∈ D, 0 < partialV D r p) :
    ∀ i : ℕ, i ≤ 3 → ∀ v ∈ Icc a b,
      iteratedDerivWithin i (radialSliceData r F u a b)
        ((fun w => r (u,w)) '' Icc a b) (r (u,v)) =
          ((radial D r)^[i] F) (u,v) := by
  have hmap : ∀ v ∈ Icc a b, (u,v) ∈ D := by
    intro v hv'
    change v ∈ fixedUSlice D u
    rwa [hslice]
  have hR : ContDiffOn ℝ 4 (fun w => r (u,w)) (Icc a b) :=
    hr.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have hderR (v : ℝ) (hv' : v ∈ Icc a b) :
      derivWithin (fun w => r (u,w)) (Icc a b) v = partialV D r (u,v) := by
    simpa only [hslice] using derivWithin_fixedUSlice_eq_partialV
      (p := (u,v)) (by simpa only [hslice] using uniqueDiffOn_Icc hab v hv')
      (hr.differentiableOn (by norm_num) _ (hmap v hv'))
  have hmono : StrictMonoOn (fun w => r (u,w)) (Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hR.continuousOn
      (fun v hv' => ((hR.differentiableOn (by norm_num) v
        (interior_subset hv')).hasDerivWithinAt).mono interior_subset)
    intro v hv'
    rw [hderR v (interior_subset hv')]
    exact hv _ (hmap v (interior_subset hv'))
  intro i hi
  induction i with
  | zero =>
    intro v hv'
    simp only [iteratedDerivWithin_zero,Function.iterate_zero, id_eq,
      radialSliceData,hmono.injOn.leftInvOn_invFunOn hv']
  | succ i ih =>
    have hi' : i ≤ 3 := by omega
    have heq : EqOn
        (iteratedDerivWithin i (radialSliceData r F u a b)
          ((fun w => r (u,w)) '' Icc a b))
        (radialSliceData r ((radial D r)^[i] F) u a b)
        ((fun w => r (u,w)) '' Icc a b) := by
      rintro rho ⟨v,hv',rfl⟩
      rw [ih hi' v hv']
      simp only [radialSliceData,hmono.injOn.leftInvOn_invFunOn hv']
    have hFi : ContDiffOn ℝ 1 ((radial D r)^[i] F) D := by
      apply iterated_radial_operator_contDiffOn hD (fun p hp => (hv p hp).ne') i 1
      · exact hr.of_le (by exact_mod_cast (by omega : 1+i+1 ≤ 4))
      · exact hF.of_le (by exact_mod_cast (by omega : 1+i ≤ 3))
    intro v hv'
    rw [iteratedDerivWithin_succ,derivWithin_congr heq
      (heq (mem_image_of_mem _ hv'))]
    rw [radialSliceData_first_radial hab hslice (hr.of_le (by norm_num)) hFi
      (fun w hw => hv _ (hmap w hw)) v hv']
    rw [Function.iterate_succ_apply']

end CriticalCollapse.RiiEps
