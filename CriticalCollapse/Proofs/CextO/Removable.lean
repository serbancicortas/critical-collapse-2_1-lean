module

public import CriticalCollapse.Proofs.CextO.Geometry
public import CriticalCollapse.Proofs.CextO.Locality
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): a uniformly continuous
field on a punctured closed carrier has a continuous extension at its missing limit point. -/
theorem exists_continuousOn_fill_point {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T : Set (ℝ × ℝ)} {o : ℝ × ℝ}
    {f : ℝ × ℝ → F} (ho : o ∈ closure (T \ {o}))
    (hf : UniformContinuousOn f (T \ {o})) :
    ∃ g : ℝ × ℝ → F, EqOn g f (T \ {o}) ∧ ContinuousOn g T := by
  classical
  have : NeBot (𝓝[T \ {o}] o) := mem_closure_iff_nhdsWithin_neBot.mp ho
  have hc : Cauchy (𝓝[T \ {o}] o) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨L, hL⟩ := CompleteSpace.complete (hc.map_of_le hf inf_le_right)
  refine ⟨Function.update f o L, ?_, ?_⟩
  · intro p hp
    exact Function.update_of_ne hp.2 _ _
  · exact continuousOn_update_iff.mpr ⟨hf.continuousOn, fun _ => hL⟩

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): uniform continuity of
all derivative orders through n on T minus one boundary point gives a C^n extension
on the closed convex carrier. Derivatives in the hypotheses and conclusion are within
the indicated carriers; no ambient regularity is assumed. -/
theorem exists_contDiffOn_fill_point
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ}
    (hconv : Convex ℝ T) (hcl : closure (interior T) = T)
    (hoT : o ∈ T) (hoI : o ∉ interior T)
    (hUD : UniqueDiffOn ℝ (T \ {o})) (hUT : UniqueDiffOn ℝ T)
    (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℝ × ℝ → F),
      ContDiffOn ℝ n f (T \ {o}) →
      (∀ m : ℕ, m ≤ n → UniformContinuousOn (iteratedFDerivWithin ℝ m f (T \ {o}))
        (T \ {o})) →
      ∃ g : ℝ × ℝ → F, EqOn g f (T \ {o}) ∧ ContDiffOn ℝ n g T := by
  have hID : interior T ⊆ T \ {o} := fun p hp =>
    ⟨interior_subset hp, fun he => hoI (he ▸ hp)⟩
  have hoD : o ∈ closure (T \ {o}) := by
    rw [← hcl] at hoT
    exact closure_mono hID hoT
  have hDn : ∀ p ∈ T \ {o}, T \ {o} ∈ 𝓝[T] p := by
    intro p hp
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp.2))
  induction n with
  | zero =>
    intro F _ _ _ f _ hu
    have huf : UniformContinuousOn f (T \ {o}) := by
      have h := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).isometry.uniformContinuous.comp_uniformContinuousOn
        (hu 0 le_rfl)
      simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
        LinearIsometryEquiv.apply_symm_apply] using h
    obtain ⟨g, he, hc⟩ := exists_continuousOn_fill_point hoD huf
    exact ⟨g, he, contDiffOn_zero.mpr hc⟩
  | succ n ih =>
    intro F _ _ _ f hf hu
    have huf : UniformContinuousOn f (T \ {o}) := by
      have h := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).isometry.uniformContinuous.comp_uniformContinuousOn
        (hu 0 (Nat.zero_le _))
      simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
        LinearIsometryEquiv.apply_symm_apply] using h
    obtain ⟨g, he, hc⟩ := exists_continuousOn_fill_point hoD huf
    have hdf : ContDiffOn ℝ n (fderivWithin ℝ f (T \ {o})) (T \ {o}) :=
      hf.fderivWithin hUD (by norm_cast)
    have hud : ∀ m : ℕ, m ≤ n →
        UniformContinuousOn (iteratedFDerivWithin ℝ m (fderivWithin ℝ f (T \ {o}))
          (T \ {o})) (T \ {o}) := by
      intro m hm
      have h := (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × ℝ) F).isometry.uniformContinuous.comp_uniformContinuousOn
        (hu (m + 1) (by omega))
      apply h.congr
      intro p hp
      simp only [Function.comp_apply]
      rw [iteratedFDerivWithin_succ_eq_comp_right hUD hp]
      simp
    obtain ⟨G, heG, hG⟩ := ih (fderivWithin ℝ f (T \ {o})) hdf hud
    have hdD : ∀ p ∈ T \ {o}, HasFDerivWithinAt g (G p) T p := by
      intro p hp
      have h := ((hf.differentiableOn (by simp)) p hp).hasFDerivWithinAt
      rw [← heG hp] at h
      exact (h.congr he (he hp)).mono_of_mem_nhdsWithin (hDn p hp)
    have hdT : ∀ p ∈ T, HasFDerivWithinAt g (G p) T p := by
      intro p hp
      by_cases hpo : p = o
      · subst p
        have hdiff : DifferentiableOn ℝ g (interior T) := by
          intro q hq
          exact ((hdD q (hID hq)).mono interior_subset).differentiableWithinAt
        have hlim : Tendsto (fderiv ℝ g) (𝓝[interior T] o) (𝓝 (G o)) := by
          apply ((hG.continuousOn o hp).mono interior_subset).tendsto.congr'
          filter_upwards [self_mem_nhdsWithin] with q hq
          exact ((hdD q (hID hq)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hq)).fderiv.symm
        have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconv.interior isOpen_interior
          (fun q hq => (hc q (hcl ▸ hq)).mono interior_subset) hlim
        rwa [hcl] at h
      · exact hdD p ⟨hp, hpo⟩
    refine ⟨g, he, ?_⟩
    have horder : (n.succ : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
    rw [horder, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hUT]
    exact ⟨by simp, G, hG, hdT⟩

end CriticalCollapse.CextO
