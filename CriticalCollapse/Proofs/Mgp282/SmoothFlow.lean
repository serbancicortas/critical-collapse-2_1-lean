module

public import CriticalCollapse.Proofs.Mgp282.TimeDifferential
public import CriticalCollapse.Proofs.Mgp282.FlowCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210

/-- MASS-GAP L628: radius in straightened coordinates with the original
incoming label v. Normalized time is s = u_B(u). -/
noncomputable def straighteningRadius (D P : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ := fun q => r (timeLabelInverse D P r q)

/-- MASS-GAP L628: inverse of the straightening chart, expressed by the
landed inverse Bondi chart and retaining its original incoming label. -/
noncomputable def straighteningInverse (D P : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ × ℝ := fun q =>
      timeLabelMap D r (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine) q)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): an explicit C²
straightening diffeomorphism onto the Bondi image and its C² inverse,
under only the amended source setting. The incoming label here is v;
normalization by initial radius is a separate reparameterization. -/
lemma straightening_regular {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) :
    let S := P \ centerLine
    let V := timeLabelMap D r '' S
    let U := bondiImage D r S
    let χ := flowMap (straighteningRadius D P r)
    BijOn χ V U ∧ LeftInvOn (straighteningInverse D P r) χ V ∧
      RightInvOn (straighteningInverse D P r) χ U ∧
      ContDiffOn ℝ 2 χ V ∧ ContDiffOn ℝ 2 (straighteningInverse D P r) U := by
  dsimp only
  let S := P \ centerLine
  let V := timeLabelMap D r '' S
  let U := bondiImage D r S
  let T := timeLabelMap D r
  let Ti := timeLabelInverse D P r
  let Φ := chartMap (uB D r) r
  let Φi := Function.invFunOn Φ S
  let χ := flowMap (straighteningRadius D P r)
  obtain ⟨hTb, hTl, hTr, hTm, hTc, hTic⟩ := timeLabel_regular hΛ h hP hpast hv
  change LeftInvOn Ti T S at hTl
  obtain ⟨-, hΦb, hΦc, hΦic⟩ := BondiGauge160.mgBondiGaugeOnPositivePastSet hΛ h hP hpast hv
  have hΦl : LeftInvOn Φi Φ S := hΦb.injOn.leftInvOn_invFunOn
  have hΦr : RightInvOn Φi Φ U := hΦb.surjOn.rightInvOn_invFunOn
  have hΦm : MapsTo Φi U S := hΦb.surjOn.mapsTo_invFunOn
  have hk : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by
    have := h.2.2.2.2.2.1.1
    exact_mod_cast (show 2 ≤ k + 1 by omega)
  have he : ∀ p ∈ S, χ (T p) = Φ p := by
    intro p hp
    change (uB D r p.1, r (Ti (T p))) = (uB D r p.1, r p)
    rw [hTl hp]
  have hech : EqOn χ (Φ ∘ Ti) V := by
    rintro q ⟨p,hp,rfl⟩
    change χ (T p) = Φ (Ti (T p))
    rw [he p hp, hTl hp]
  have hχb : BijOn χ V U := by
    refine ⟨?_, ?_, ?_⟩
    · rintro q ⟨p,hp,rfl⟩
      rw [he p hp]
      exact hΦb.mapsTo hp
    · rintro q ⟨p,hp,rfl⟩ z ⟨p',hp',rfl⟩ heq
      rw [he p hp, he p' hp'] at heq
      exact congrArg T (hΦb.injOn hp hp' heq)
    · rintro q ⟨p,hp,rfl⟩
      exact ⟨T p, mem_image_of_mem T hp, he p hp⟩
  have hl : LeftInvOn (straighteningInverse D P r) χ V := by
    rintro q ⟨p,hp,rfl⟩
    change T (Φi (χ (T p))) = T p
    rw [he p hp, hΦl hp]
  have hr : RightInvOn (straighteningInverse D P r) χ U := by
    rintro q ⟨p,hp,rfl⟩
    change χ (T (Φi (Φ p))) = Φ p
    rw [hΦl hp, he p hp]
  refine ⟨hχb, hl, hr, ?_, ?_⟩
  · exact (((hΦc.of_le hk).comp hTic hTm).congr fun q hq => hech hq)
  · exact hTc.comp (hΦic.of_le hk) hΦm

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): the explicit
straightening radius satisfies the incoming flow equation and has positive
label derivative, computed from the frozen double-null radial derivative. -/
lemma straightening_partials {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let V := timeLabelMap D r '' (P \ centerLine)
    let ρ := straighteningRadius D P r
    let gb := bondiGamBar D r (P \ centerLine)
    ∀ q ∈ V, partialU V ρ q = -(gb (flowMap ρ q)) / 2 ∧
      partialV V ρ q = partialV D r (timeLabelInverse D P r q) ∧
      0 < partialV V ρ q := by
  dsimp only
  let S := P \ centerLine
  let V := timeLabelMap D r '' S
  obtain ⟨hb, hl, -, hm, -, hi⟩ := timeLabel_regular hΛ h hP hpast hv
  obtain ⟨-, hs, -, -, -, -, hAS⟩ := bondi_ctx hΛ h hSU hP hpast hv
  have hVU := timeLabel_uniqueDiffOn hΛ h hP hpast hv hSU
  rintro q ⟨p,hp,rfl⟩
  have hInv := (hi.differentiableOn (by norm_num) _ (hb.mapsTo hp)).hasFDerivWithinAt
  have hdr : HasFDerivWithinAt r (fderivWithin ℝ r S p) S
      (timeLabelInverse D P r (timeLabelMap D r p)) := by
    rw [hl hp]
    exact (dn_dr hs hp).hasFDerivWithinAt
  have hc := hdr.comp (timeLabelMap D r p) hInv hm
  have heU : partialU V (straighteningRadius D P r) (timeLabelMap D r p) =
      partialU S r p / bondiC D r p := by
    change fderivWithin ℝ (r ∘ timeLabelInverse D P r)
      (timeLabelMap D r '' (P \ centerLine)) (timeLabelMap D r p) (1,0) = _
    rw [hc.fderivWithin (hVU _ (hb.mapsTo hp)),
      ContinuousLinearMap.comp_apply, timeLabel_inverse_differential hΛ h hP hpast hv hSU hp]
    rw [Calc.fderivWithin_eq_partials]
    simp [div_eq_mul_inv]
  have heV : partialV V (straighteningRadius D P r) (timeLabelMap D r p) = partialV D r p := by
    change fderivWithin ℝ (r ∘ timeLabelInverse D P r)
      (timeLabelMap D r '' (P \ centerLine)) (timeLabelMap D r p) (0,1) = _
    rw [hc.fderivWithin (hVU _ (hb.mapsTo hp)),
      ContinuousLinearMap.comp_apply, timeLabel_inverse_differential hΛ h hP hpast hv hSU hp]
    simpa [partialV] using (hAS p hp).1
  have heχ : flowMap (straighteningRadius D P r) (timeLabelMap D r p) =
      chartMap (uB D r) r p := by
    change (uB D r p.1, r (timeLabelInverse D P r (timeLabelMap D r p))) = _
    rw [hl hp]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heχ, val_gb hΛ h hSU hP hpast hv hp, heU]
    ring
  · rw [heV, hl hp]
  · rw [heV]
    exact hv p hp.1

end CriticalCollapse.Mgp282
