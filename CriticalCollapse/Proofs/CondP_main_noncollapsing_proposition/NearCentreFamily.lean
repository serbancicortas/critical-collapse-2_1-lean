module

public import CriticalCollapse.Proofs.NonColl.CommonGaugeTransport
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.LocRi191.RadiusBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set CentreExt DoubleNull Geom Gt36Q.Gluing LocRi191

set_option autoImplicit false

/-- A fixed positive radius can be chosen near the centre in the corrected
M5. Its full triangle lies within the mixed development before the terminal
time. Transporting that triangle by twice its initial radius gives a
maximal model-gauge development of the realized datum. -/
theorem mainNoncollapsing_nearCentreFamily {Λ a t X : ℝ} (hΛ : Λ ≤ 0)
    (ha : a < 0) (ht : a / 2 ≤ t) (htX : t ≤ X) {centre : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine centre Ωd rd φd)
    (hFull : d.domain = kM a t X)
    (hSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p) :
    let rIn := |a| / 16
    ∃ φdata : ℝ → ℝ, 0 < rIn ∧ ContDiffOn ℝ 3 φdata (Icc 0 rIn) ∧
      (∀ v ∈ Icc t X, rIn < d.radius (a, v)) ∧
      (∀ v ∈ Icc a X, d.radius (a, v) ≤ rIn → d.scalar (a, v) = φdata (d.radius (a, v))) ∧
      (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ), IsMaximalDevelopment 3 Λ rIn φdata D Ω r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn φdata D Ω r φ → ¬ FormsSingularity rIn D := by
  intro rIn
  let b := a / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbX : b ≤ X := ht.trans htX
  have hat : a < t := hab.trans_le ht
  have haX : a < X := hat.trans_le htX
  have hrIn : 0 < rIn := div_pos (abs_pos.mpr ha.ne) (by norm_num)
  have hDiag (u : ℝ) (hu : u ∈ Icc a t) : (u, u) ∈ d.domain :=
    hFull.symm ▸ ⟨hu.1, hu.2, le_rfl, hu.2.trans htX⟩
  have hCenter (u : ℝ) (hu : u ∈ Icc a t) :
      d.radius (u, u) = 0 ∧ partialV d.domain d.radius (u, u) = 1 / 2 ∧
      partialU d.domain d.radius (u, u) = -(1 / 2) ∧ d.lapse (u, u) = 1 := by
    have hc := d.centre (u, u) ⟨hDiag u hu, rfl⟩
    have hUnique : UniqueDiffWithinAt ℝ {v : ℝ | ((v, v) : ℝ × ℝ) ∈ d.domain} u :=
      (uniqueDiffOn_Icc hat u hu).mono hDiag
    have hIni := CentreExt.partialU_eq_neg_half_of_centre
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hDiag u hu))
      (fun v hv => (d.centre (v, v) ⟨hv, rfl⟩).1) (hDiag u hu) hUnique hc.2.1
    exact ⟨hc.1, hc.2.1, by simpa only [neg_div] using hIni, hc.2.2.1⟩
  have hNonneg (p : ℝ × ℝ) (hp : p ∈ d.domain) : 0 ≤ d.radius p := by
    by_cases hc : p ∈ centerLine
    · rw [(d.centre p ⟨hp, hc⟩).1]
    · exact (d.positive p hp hc).le
  have hTriangle : centreTriangle a b ⊆ d.domain := fun p hp =>
    hFull.symm ▸ ⟨hp.1, (hp.2.1.trans hp.2.2).trans ht, hp.2.1, hp.2.2.trans hbX⟩
  have hLower := (improveA3_radius_monotonicity (gtContU_solution_two d.solution)
    hΛ hab hTriangle (fun p hp => hNonneg p (hTriangle hp))
    (fun u hu => by
      obtain ⟨hz, hv, hu', _⟩ := hCenter u ⟨hu.1, hu.2.trans ht⟩
      exact ⟨hz, hv, hu'⟩)).2.2
  have hEnough : rIn < d.radius (a, b) := by
    have h : rIn < (b - a) / 2 := by dsimp [rIn, b]; rw [abs_of_neg ha]; linarith
    exact h.trans_le hLower
  have hRay (v : ℝ) (hv : v ∈ Icc a X) : (a, v) ∈ d.domain :=
    hFull.symm ▸ ⟨le_rfl, hat.le, hv.1, hv.2⟩
  let R := fun v => d.radius (a, v)
  have hR : ContDiffOn ℝ 4 R (Icc a X) := d.solution.2.2.2.1.comp (by fun_prop) hRay
  have hRDer (v : ℝ) (hv : v ∈ Icc a X) :
      HasDerivWithinAt R (partialV d.domain d.radius (a, v)) (Icc a X) v :=
    Bnc181.hasDerivWithinAt_slice_v (d.solution.2.2.2.1.differentiableOn
      (by norm_num) _ (hRay v hv)) hRay
  have hMono : StrictMonoOn R (Icc a X) := by
    apply Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hR.continuousOn
    intro v hv
    rw [(hRDer v hv).derivWithin (uniqueDiffOn_Icc haX _ hv)]
    exact hSlope _ (hRay v hv)
  have hStart : R a = 0 := (hCenter a ⟨le_rfl, hat.le⟩).1
  have hSub : Icc a b ⊆ Icc a X := Icc_subset_Icc le_rfl hbX
  have hImage := (hR.continuousOn.mono hSub).image_Icc_of_monotoneOn hab.le
    (hMono.monotoneOn.mono hSub)
  obtain ⟨s, hs, hRadius⟩ : rIn ∈ R '' Icc a b := by
    rw [hImage, hStart]
    exact ⟨hrIn.le, hEnough.le⟩
  have has : a < s := by
    apply lt_of_le_of_ne hs.1
    intro he
    rw [← he, hStart] at hRadius
    exact hrIn.ne' hRadius.symm
  let Q := kM a s s
  have hQTriangle : Q = centreTriangle a s := by
    ext p
    exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, hp.2.1.trans hp.2.2, hp.2⟩⟩
  have hQ : Q ⊆ d.domain := fun p hp =>
    hFull.symm ▸ ⟨hp.1, hp.2.1.trans (hs.2.trans ht), hp.2.2.1, hp.2.2.2.trans (hs.2.trans hbX)⟩
  have hUD : UniqueDiffOn ℝ Q := hQTriangle.symm ▸ uniqueDiffOn_centreTriangle has
  have hCentreQ : GluingRegularCentre Λ Q d.lapse d.radius := by
    refine ⟨fun u hu => (d.centre _ ⟨hQ hu, rfl⟩).1,
      fun p hp hp' => d.positive p (hQ hp) hp'.ne, ?_⟩
    intro u hu
    obtain ⟨hz, hV, hU, hΩ⟩ := hCenter u ⟨hu.1, hu.2.1.trans (hs.2.trans ht)⟩
    have hDifferentiable := d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hQ hu)
    rw [hawkingMass, hz, hΩ, Model2.partialV_subset hQ hUD hu hDifferentiable,
      Model2.partialU_subset hQ hUD hu hDifferentiable, hV, hU]
    norm_num
  let f := fun v => 2 * R v
  let fi := Function.invFunOn f (Icc a s)
  have hfs : f s = 2 * rIn := congrArg ((2 : ℝ) * ·) hRadius
  have hfa : f a = 0 := by dsimp [f]; rw [hStart, mul_zero]
  have hSub' : Icc a s ⊆ Icc a X := Icc_subset_Icc le_rfl (hs.2.trans hbX)
  have hfSmooth : ContDiffOn ℝ 4 f (Icc a s) := contDiffOn_const.mul (hR.mono hSub')
  have hf := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc a s).Nontrivial from ⟨a, ⟨le_rfl, has.le⟩, s, ⟨has.le, le_rfl⟩, has.ne⟩)
    hfSmooth (by norm_num) (fun v hv => by
      rw [(((hRDer v (hSub' hv)).mono hSub').const_mul 2).derivWithin (uniqueDiffOn_Icc has _ hv)]
      exact mul_pos two_pos (hSlope _ (hRay v (hSub' hv))))
  have hfMono : MonotoneOn f (Icc a s) := fun _ hx _ hy hxy =>
    mul_le_mul_of_nonneg_left (hMono.monotoneOn (hSub' hx) (hSub' hy) hxy) two_pos.le
  rw [hfSmooth.continuousOn.image_Icc_of_monotoneOn has.le hfMono, hfa, hfs] at hf
  have hS := Model2.isDoubleNullSolution_mono d.solution hQ hUD
  obtain ⟨hSol, hRC⟩ := NonColl.bn11_transportClosedPiece has.le le_rfl hf hfa hfs hfs hS hCentreQ
  have hDomain : kM 0 (2 * rIn) (2 * rIn) = domainOfDependence rIn := by
    ext p
    exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, hp.2.1.trans hp.2.2, hp.2⟩⟩
  rw [hDomain] at hSol hRC
  let φdata := fun ρ => d.scalar (a, fi (2 * ρ))
  let pull := fun p : ℝ × ℝ => (fi p.1, fi p.2)
  let Ωg := fun p : ℝ × ℝ => d.lapse (pull p) /
    (derivWithin f (Icc a s) (fi p.1) * derivWithin f (Icc a s) (fi p.2))
  have hfi0 : fi 0 = a := by rw [← hfa]; exact hf.leftInvOn ⟨le_rfl, has.le⟩
  have hDevelop : IsDevelopment 3 Λ rIn φdata (domainOfDependence rIn)
      Ωg (d.radius ∘ pull) (d.scalar ∘ pull) := by
    refine ⟨hrIn, Subset.rfl, ⟨univ, isOpen_univ, (univ_inter _).symm⟩,
      fun _ _ q hq _ _ => hq, ?_, hSol, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨hp.1.ge, hp.1.symm ▸ hp.2.1, hp.2.2⟩
    · intro p hp
      rcases hp.2.1.eq_or_lt with he | hl
      · obtain ⟨u,w⟩ := p
        change u = w at he
        subst w
        rw [hRC.radiusZero u hp]
        exact ⟨le_rfl, by simp [centerLine]⟩
      · have hPos := hRC.radiusPositive p hp hl
        exact ⟨hPos.le, iff_of_false hPos.ne' hl.ne⟩
    · intro p hp he
      obtain ⟨u,w⟩ := p
      change u = w at he
      subst w
      exact hRC.massZero u hp
    · intro p hp
      obtain ⟨u,v⟩ := p
      obtain ⟨(rfl : u = 0), hv⟩ := hp
      have hInv := hf.rightInvOn hv
      change 2 * d.radius (a, fi v) = v at hInv
      change d.radius (fi 0, fi v) = v / 2 ∧ d.scalar (fi 0, fi v) = φdata (v / 2)
      simp only [hfi0, φdata, show 2 * (v / 2) = v by ring]
      exact ⟨by linarith only [hInv], True.intro⟩
  obtain ⟨hReg, hMax, hEvery⟩ := NonColl.bn13_maximality_of_triangle hDevelop
  refine ⟨φdata, hrIn, hReg, ?_, ?_, ⟨_, _, _, _, hMax⟩, ?_⟩
  · intro v hv
    exact hEnough.trans_le (hMono.monotoneOn ⟨hab.le, hbX⟩ ⟨hat.le.trans hv.1, hv.2⟩ (ht.trans hv.1))
  · intro v hv hRle
    have hvs : v ≤ s := by
      apply (hMono.le_iff_le hv (hSub' ⟨has.le, le_rfl⟩)).mp
      exact hRle.trans_eq hRadius.symm
    exact congrArg (fun w => d.scalar (a, w)) (hf.leftInvOn ⟨hv.1, hvs⟩).symm
  · intro D Ω r φ hM hSing
    exact hSing (hEvery D Ω r φ hM)

end CriticalCollapse.Cond
