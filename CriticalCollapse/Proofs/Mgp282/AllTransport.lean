module

public import CriticalCollapse.Proofs.Mgp282.ModelBoundaryTransport
public import CriticalCollapse.Proofs.Mgp282.FlowSections

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L635–641): the radial Ψ jet
is C¹ along every full source incoming generator, with derivative H/2 and
the integrated identity from the initial cone. All three source boundary
pieces are included by the past-set rectangle limit. -/
lemma mgPsiRegStepE_transport {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    ∀ v : ℝ, let χ := incomingCurve D P r v
      let I := incomingTimes D P r v
      ContDiffOn ℝ 1 (fun s => g (χ s)) I ∧
      (∀ s ∈ I, HasDerivWithinAt (fun t => g (χ t))
        (sourceH Λ U gb gam X w (χ s) / 2) I s) ∧
      (∀ s ∈ I, g (χ s) - g (χ 0) = ∫ t in (0 : ℝ)..s, sourceH Λ U gb gam X w (χ t) / 2) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let g := partialV U (psi U w)
  have hA := mgPsiRegStepA hΛ h hf hP hpast hv hSU
  obtain ⟨hb,-,-,hc,-⟩ := straightening_regular hΛ h hP hpast hv
  intro v
  let χ := incomingCurve D P r v
  let I := incomingTimes D P r v
  let F := fun s => g (χ s)
  let H := fun s => sourceH Λ U gb gam X w (χ s) / 2
  have hI := incomingTimes_downclosed hΛ h hP hpast hv hSU v
  have hχc : ContinuousOn χ I := hc.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun s hs => hs)
  have hχm : MapsTo χ I U := fun s hs => hb.mapsTo hs
  have hH : ContinuousOn H I := ((hA.2.2.1.comp hχc hχm).div_const 2)
  have hz : uB D r 0 = 0 := by simp [uB]
  have hid : ∀ s ∈ I, F s - F 0 = ∫ t in (0 : ℝ)..s, H t := by
    intro s hs
    obtain ⟨p,hp,he⟩ := hs
    have he1 : uB D r p.1 = s := congrArg Prod.fst he
    have he2 : p.2 = v := congrArg Prod.snd he
    by_cases hp0 : 0 < p.1
    · have htime : uB D r 0 ≤ uB D r p.1 := by rw [hz,he1]; exact (hI s ⟨p,hp,he⟩).1
      have hi := mgPsiRegStepE_integrated hΛ h hf hP hpast hv hSU p hp hp0
        (uB D r p.1) ⟨htime,le_rfl⟩
      rw [he1,he2,hz] at hi
      exact hi
    · have hpzero : p.1 = 0 := le_antisymm (le_of_not_gt hp0) (h.2.1 (hP hp.1)).1
      have hs0 : s = 0 := by rw [hpzero,hz] at he1; exact he1.symm
      rw [hs0]
      simp only [sub_self,intervalIntegral.integral_same]
  have hd : ∀ s ∈ I, HasDerivWithinAt F (H s) I s := by
    intro s hs
    have hi := BondiGauge160.integral_hasDerivWithinAt hI hH hs
    have heF : EqOn F (fun t => F 0 + ∫ q in (0 : ℝ)..t, H q) I := by
      intro t ht
      have he := hid t ht
      linarith only [he]
    exact (hi.const_add (F 0)).congr (fun t ht => heF ht) (heF hs)
  refine ⟨?_,hd,hid⟩
  by_cases hnd : ∃ t ∈ I, 0 < t
  · obtain ⟨t,ht,ht0⟩ := hnd
    have hu : UniqueDiffOn ℝ I := BondiGauge160.downclosed_uniqueDiffOn hI ht ht0
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun s hs => (hd s hs).differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact hH.congr (fun s hs => (hd s hs).derivWithin (hu s hs))
  · have hsub : I ⊆ {(0 : ℝ)} := by
      intro s hs
      have hnonneg := (hI s hs).1
      have hn : ¬ 0 < s := fun hp => hnd ⟨s,hs,hp⟩
      exact le_antisymm (le_of_not_gt hn) hnonneg
    exact BondiGauge160.contDiffOn_of_subset_singleton hsub

end CriticalCollapse.Mgp282
