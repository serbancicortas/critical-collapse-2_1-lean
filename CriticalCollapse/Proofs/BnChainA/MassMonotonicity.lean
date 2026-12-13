module

public import CriticalCollapse.Proofs.BnChainA.MassSign
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Ident.DvMass

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set DoubleNull

/-- Graph node BN-03, incoming derivative sign (TeX L.2347–2354): the radius wave equation and the
normalized vertex imply that the incoming derivative is negative all
along the prescribed cone. There is no additional sign hypothesis. -/
theorem bn03_incoming_negative_on_cone
    {D : Set (ℝ × ℝ)} {Λ u a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hΛ : Λ < 0)
    (hcone : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hcl : ∀ v ∈ Icc a b, (u,v) ∈ closure (interior D))
    (hr : ∀ v ∈ Icc a b, 0 ≤ r (u,v))
    (hvertex : partialU D r (u,a) = -1/2) :
    AntitoneOn (fun v => partialU D r (u,v)) (Icc a b) ∧
      ∀ v ∈ Icc a b, partialU D r (u,v) ≤ -1/2 := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hru : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU hr2 hs.2.1
  have hder (v : ℝ) (hv : v ∈ Icc a b) :=
    GammaCe.trace_hasDerivWithinAt hcone
      (hru.differentiableOn one_ne_zero (u,v) (hcone v hv))
  have hsign (v : ℝ) (hv : v ∈ Icc a b) : partialV D (partialU D r) (u,v) ≤ 0 := by
    rw [← partialU_partialV_comm hr2 hs.2.1 (hcone v hv) (hcl v hv)]
    have he := (hs.2.2.2.2.2.2 (u,v) (hcone v hv)).2.1
    have hprod : Λ*Ω (u,v)*r (u,v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hs.2.2.2.2.2.1 _ (hcone v hv)).le) (hr v hv)
    linarith
  have ha : AntitoneOn (fun v => partialU D r (u,v)) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (hru.continuousOn.comp (by fun_prop) hcone)
      (fun v hv => (hder v (interior_subset hv)).mono interior_subset)
      (fun v hv => hsign v (interior_subset hv))
  refine ⟨ha,?_⟩
  intro v hv
  have he := ha ⟨le_rfl,hv.1.trans hv.2⟩ hv hv.1
  simpa only [hvertex] using he

/-- Graph node BN-03, physical Hawking mass monotonicity
(TeX L.778): the radius wave equation
first gives the incoming sign; the landed Hawking mass identity then
gives nonnegative outgoing mass derivative and monotonicity, with
within-domain derivatives at the closed cone endpoints. -/
theorem bn03_mass_monotone_on_cone
    {D : Set (ℝ × ℝ)} {Λ u a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hΛ : Λ < 0)
    (hcone : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hcl : ∀ v ∈ Icc a b, (u,v) ∈ closure (interior D))
    (hr : ∀ v ∈ Icc a b, 0 ≤ r (u,v))
    (hvertex : partialU D r (u,a) = -1/2) :
    (∀ v ∈ Icc a b, 0 ≤ partialV D (hawkingMass Λ D Ω r) (u,v)) ∧
      MonotoneOn (fun v => hawkingMass Λ D Ω r (u,v)) (Icc a b) := by
  have hneg := (bn03_incoming_negative_on_cone hs hΛ hcone hcl hr hvertex).2
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω D := hs.2.2.1.of_le (by norm_num)
  have hΩi : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹) D :=
    hΩ1.inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hru : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU hr2 hs.2.1
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV hr2 hs.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hm : ContDiffOn ℝ 1 (hawkingMass Λ D Ω r) D := by
    unfold hawkingMass
    fun_prop
  have hsign (v : ℝ) (hv : v ∈ Icc a b) :
      0 ≤ partialV D (hawkingMass Λ D Ω r) (u,v) := by
    rw [Ident.gt01_hawkingMass_dv hs (hcone v hv) (hcl v hv)]
    have hinv : 0 ≤ (Ω (u,v))⁻¹ := inv_nonneg.mpr (hs.2.2.2.2.2.1 _ (hcone v hv)).le
    have hu : partialU D r (u,v) ≤ 0 := (hneg v hv).trans (by norm_num)
    have hfirst : 0 ≤ -4*(Ω (u,v))⁻¹*partialU D r (u,v) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hinv) hu
    exact mul_nonneg (mul_nonneg hfirst (hr v hv)) (sq_nonneg _)
  refine ⟨hsign,?_⟩
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (hm.continuousOn.comp (by fun_prop) hcone)
    (fun v hv => (GammaCe.trace_hasDerivWithinAt hcone
      (hm.differentiableOn one_ne_zero _ (hcone v (interior_subset hv)))).mono interior_subset)
    (fun v hv => hsign v (interior_subset hv))

end CriticalCollapse.BnChainA
