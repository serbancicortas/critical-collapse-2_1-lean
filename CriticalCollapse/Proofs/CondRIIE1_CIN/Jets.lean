module

public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set RiiEps BdBondi BondiConv2 Gt36

set_option autoImplicit false

/-- A closed vertical segment can read the frozen outgoing derivative in
the containing domain, including at the endpoints of the segment. -/
theorem cin_slice_derivative {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {u a b v : ℝ}
    (hab : a < b) (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hv : v ∈ Icc a b) (hF : DifferentiableWithinAt ℝ F D (u, v)) :
    derivWithin (fun w => F (u, w)) (Icc a b) v = partialV D F (u, v) := by
  have hline : HasDerivWithinAt (fun w : ℝ => (u, w)) ((0 : ℝ), 1) (Icc a b) v :=
    (hasDerivWithinAt_const v (Icc a b) u).prodMk (hasDerivWithinAt_id v (Icc a b))
  exact (hF.hasFDerivWithinAt.comp_hasDerivWithinAt v hline hmap).derivWithin
    (uniqueDiffOn_Icc hab v hv)

/-- The canonical radial profile on a vertical segment reads the two
positive-order Bondi jets in the containing solution domain. Positivity is
used along the segment, where the inverse radius is taken. -/
theorem cin_slice_jets {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a < b) (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hF : ContDiffOn ℝ 2 F D)
    (hpos : ∀ v ∈ Icc a b, 0 < partialV D r (u, v)) :
    let J := (fun v => r (u, v)) '' Icc a b
    let f := radialSliceData r F u a b
    StrictMonoOn (fun v => r (u, v)) (Icc a b) ∧
    J = Icc (r (u, a)) (r (u, b)) ∧ ContDiffOn ℝ 2 f J ∧
    ∀ j : ℕ, j ≤ 2 → ∀ v ∈ Icc a b,
      iteratedDerivWithin j f J (r (u, v)) = ((radial D r)^[j] F) (u, v) := by
  intro J f
  let R := fun v : ℝ => r (u, v)
  have hR : ContDiffOn ℝ 3 R (Icc a b) :=
    hr.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have hRv (v : ℝ) (hv : v ∈ Icc a b) : derivWithin R (Icc a b) v = partialV D r (u, v) :=
    cin_slice_derivative hab hmap hv (hr.differentiableOn (by norm_num) _ (hmap hv))
  have hRpos : ∀ v ∈ Icc a b, 0 < derivWithin R (Icc a b) v := by
    intro v hv
    rw [hRv v hv]
    exact hpos v hv
  have hmono : StrictMonoOn R (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hR.continuousOn
      (fun v hv => ((hR.differentiableOn (by norm_num) v
        (interior_subset hv)).hasDerivWithinAt).mono interior_subset)
      (fun v hv => hRpos v (interior_subset hv))
  have hJ : J = Icc (R a) (R b) :=
    hR.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  obtain ⟨_, _, hInv, _, _⟩ := radial_compact_chart hab hR hR hRpos
  have hinv : ContDiffOn ℝ 3 (Function.invFunOn R (Icc a b)) J := by
    rwa [hJ]
  have hprofile {G : ℝ × ℝ → ℝ} {k : WithTop ℕ∞} (hk : k ≤ 3)
      (hG : ContDiffOn ℝ k (fun v : ℝ => G (u, v)) (Icc a b)) :
      ContDiffOn ℝ k (radialSliceData r G u a b) J :=
    hG.comp (hinv.of_le hk) (surjOn_image R _).mapsTo_invFunOn
  have hf : ContDiffOn ℝ 2 f J :=
    hprofile (by norm_num) (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap)
  have hpull (G : ℝ × ℝ → ℝ) (v : ℝ) (hv : v ∈ Icc a b) :
      radialSliceData r G u a b (R v) = G (u, v) := by
    simp only [radialSliceData, R, hmono.injOn.leftInvOn_invFunOn hv]
  have hfirst (G : ℝ × ℝ → ℝ)
      (hG : ∀ v ∈ Icc a b, DifferentiableWithinAt ℝ G D (u, v))
      (hGc : ContDiffOn ℝ 1 (fun v : ℝ => G (u, v)) (Icc a b))
      (v : ℝ) (hv : v ∈ Icc a b) :
      derivWithin (radialSliceData r G u a b) J (R v) = radial D r G (u, v) := by
    have hg := (hprofile (by norm_num) hGc).differentiableOn (by norm_num)
    have h := radialFirst (r := R) (hg (R v) (mem_image_of_mem _ hv))
      (hR.differentiableOn (by norm_num) v hv) (mapsTo_image R (Icc a b)) (hRpos v hv).ne'
    have hp : EqOn (radialSliceData r G u a b ∘ R) (fun w => G (u, w)) (Icc a b) :=
      fun w hw => hpull G w hw
    rw [derivWithin_congr hp (hp hv),
      hRv v hv, cin_slice_derivative hab hmap hv (hG v hv)] at h
    exact h
  have hF1 := hF.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hFfirst := hfirst F (fun v hv => hF1.differentiableOn (by norm_num) _ (hmap hv))
    (hF1.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap)
  have hRad (v : ℝ) (hv : v ∈ Icc a b) : ContDiffWithinAt ℝ 1 (radial D r F) D (u, v) :=
    (Calc.contDiffOn_partialV hD hF _ (hmap hv)).div
      (Calc.contDiffOn_partialV hD (hr.of_le (by norm_num) : ContDiffOn ℝ 2 r D) _ (hmap hv))
      (hpos v hv).ne'
  have hRadC : ContDiffOn ℝ 1 (fun v : ℝ => radial D r F (u, v)) (Icc a b) := by
    intro v hv
    exact (hRad v hv).comp v (contDiff_const.prodMk contDiff_id).contDiffWithinAt hmap
  have hEq : EqOn (derivWithin f J) (radialSliceData r (radial D r F) u a b) J := by
    rintro ρ ⟨v, hv, rfl⟩
    exact (hFfirst v hv).trans (hpull _ v hv).symm
  refine ⟨hmono, hJ, hf, ?_⟩
  intro j hj v hv
  interval_cases j
  · simpa only [iteratedDerivWithin_zero, Function.iterate_zero, id_eq] using hpull F v hv
  · simpa only [iteratedDerivWithin_one, Function.iterate_one] using hFfirst v hv
  · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hEq (hEq (mem_image_of_mem _ hv))]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      hfirst (radial D r F) (fun w hw => (hRad w hw).differentiableWithinAt (by norm_num)) hRadC v hv

/-- The iterated radial jets on the actual perturbed Bondi image agree
with the derivatives in the original covering solution. -/
theorem cin_perturbed_bondi_jets {S D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a < b) (hslice : fixedUSlice S u = Icc a b)
    (hord : ∀ w : ℝ, (fixedUSlice S w).OrdConnected)
    (hsub : S ⊆ D) (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ p ∈ S, 0 < partialV D r p) :
    ∀ i : ℕ, i ≤ 2 → ∀ v ∈ Icc a b,
      iteratedDerivWithin i (fun ρ => φ (Function.invFunOn (bondiMap r) S (u, ρ)))
        (fixedUSlice (bondiMap r '' S) u) (r (u, v)) = ((radial D r)^[i] φ) (u, v) := by
  have hmap : MapsTo (fun v : ℝ => (u, v)) (Icc a b) S := by
    intro v hv
    change v ∈ fixedUSlice S u
    rwa [hslice]
  have hmono : InjOn (bondiMap r) S := by
    have hlt (w x y : ℝ) (hx : (w, x) ∈ S) (hy : (w, y) ∈ S) (hxy : x < y) :
        r (w, x) < r (w, y) := by
      have hseg : MapsTo (fun v : ℝ => (w, v)) (Icc x y) S :=
        fun _ hv => (hord w).out hx hy hv
      have hreg : ContDiffOn ℝ 3 (fun v => r (w, v)) (Icc x y) :=
        hr.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hseg.mono_right hsub)
      have hs : StrictMonoOn (fun v => r (w, v)) (Icc x y) := by
        apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x y) hreg.continuousOn
          (fun v hv => ((hreg.differentiableOn (by norm_num) v
            (interior_subset hv)).hasDerivWithinAt).mono interior_subset)
        intro v hv
        have hvI : v ∈ Icc x y := interior_subset hv
        rw [cin_slice_derivative hxy (hseg.mono_right hsub) hvI
          (hr.differentiableOn (by norm_num) _ (hsub (hseg hvI)))]
        exact hpos _ (hseg hvI)
      exact hs ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
    rintro ⟨w, x⟩ hx ⟨z, y⟩ hy he
    have hw : w = z := congrArg Prod.fst he
    subst z
    have he' : r (w, x) = r (w, y) := congrArg Prod.snd he
    exact Prod.ext rfl (le_antisymm (le_of_not_gt (fun h => (hlt w y x hy hx h).ne he'.symm))
      (le_of_not_gt (fun h => (hlt w x y hx hy h).ne he')))
  have hjets := (cin_slice_jets hab (hmap.mono_right hsub) hD hr hφ
    (fun v hv => hpos _ (hmap hv))).2.2.2
  intro i hi v hv
  rw [bondi_scalar_slice_radial_jets hslice hmono i _ (mem_image_of_mem _ hv)]
  exact hjets i hi v hv

end CriticalCollapse.Cond
