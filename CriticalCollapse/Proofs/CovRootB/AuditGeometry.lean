module

public import CriticalCollapse.Proofs.CovRootB.BoundaryTransfer
public import CriticalCollapse.Proofs.CovRootB.GaugeBoundary
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set B0

section Background
variable {Λ V0 : ℝ} (radius : ℝ → ℝ) (phiZero : ℝ → ℝ)
    (D : ℝ → Set (ℝ × ℝ)) (Om rm psi : ℝ → ℝ × ℝ → ℝ)
    (hB0_MAIN : ∀ W ∈ Ioc 0 V0,
      0 < radius W ∧ ContDiffOn ℝ 3 phiZero (Icc 0 (radius W)) ∧
      D W = domainOfDependence (radius W) ∩ {p | p.1 < 2 * radius 0} ∧
      IsMaximalDevelopment 3 Λ (radius W) phiZero (D W) (Om W) (rm W) (psi W) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radius W) phiZero D' O' r' psi' →
          D' = D W ∧ EqOn O' (Om W) (D W) ∧ EqOn r' (rm W) (D W) ∧
          EqOn psi' (psi W) (D W)) ∧
      D W ≠ domainOfDependence (radius W) ∧
      (∀ p ∈ D W, 0 < partialV (D W) (rm W) p) ∧
      Geom.IsFirstSingularPoint (radius W) (D W) (2 * radius 0, 2 * radius 0) ∧
      closure (D W) \ D W = {(2 * radius 0, 2 * radius 0)} ∪
        ({2 * radius 0} ×ˢ Ioc (2 * radius 0) (2 * radius W)) ∧
      singularBoundary (radius W) (D W) = ∅ ∧
      (centralSingularBoundary (D W)).Nonempty ∧
      (2 * radius 0, 2 * radius 0) ≠ (2 * radius W, 2 * radius W) ∧
      ContDiffOn ℝ 3 (Om W) (D W) ∧ ContDiffOn ℝ 4 (rm W) (D W) ∧
      ContDiffOn ℝ 3 (psi W) (D W))

include hB0_MAIN in
/-- Graph node COV-ROOT#locally-naked (COVERING L.342).
The complete six-clause B0-MAIN conclusion is retained at every admissible
cutoff of this background. Its first singular point and distinct endpoint
give the strict outer-cutoff inequality. The domain itself gives the full
outgoing boundary segment; no narrowed COV-GAUGE/COV-CUT0 premise is assumed. -/
theorem covRoot_locallyNaked_fullSource_of_inputs {W : ℝ} (hW : W ∈ Ioc 0 V0) :
    ∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ (radius W) phiZero D' O' r' psi' →
      IsLocallyNaked (radius W) D' r' := by
  obtain ⟨hr, _, hD, hm, _, _, hpos, hs, _, _, _, hne, _⟩ := hB0_MAIN W hW
  have hzero : (0, 0) ∈ D W := hm.1.2.2.2.2.1
    ⟨rfl, le_rfl, by linarith⟩
  have hv : 0 < 2 * radius 0 := by
    rw [hD] at hzero
    exact hzero.2
  have hcut : 2 * radius 0 < 2 * radius W := by
    apply lt_of_le_of_ne hs.1.1.2.2
    intro he
    exact hne (Prod.ext he he)
  exact covRoot_locallyNaked_fromGauge_of_inputs ⟨hm, hpos⟩ hv hcut hD

include hB0_MAIN in
/-- Graph node COV-ROOT#centre-profile (COVERING L.158–173, L.345).
COV-GAUGE is retained with both diffeomorphisms, every listed image, the
transported fields, their classical regularity and the proper-time identity.
The complete B0-MAIN conclusion gives maximality; landed GT-21 supplies
B0-ALLMAX and point-set geometry supplies B0-BDRY internally. -/
theorem covRoot_centreProfile_fullSource_of_inputs
    {n : ℕ} {u W : ℝ} (hW : W ∈ Ioc 0 V0)
    (inverseF inversef : ℝ → ℝ) (Oraw rraw scalarRaw : ℝ × ℝ → ℝ)
    (hCOV_GAUGE :
      let F := fun V => 2 * radius V
      let f := fun t => F (b0VGamma n t)
      let Psi := fun p : ℝ × ℝ => (f p.1, F p.2)
      let Pin := b0P n u W
      let I := Icc (b0VGamma n u) W
      DoubleNull.IsIncrDiffeoOn 4 F inverseF I (Icc 0 (2 * radius W)) ∧
      DoubleNull.IsIncrDiffeoOn 4 f inversef (Ico u 0) (Ico 0 (2 * radius 0)) ∧
      ContDiffOn ℝ ⊤ f (Ico u 0) ∧ ContDiffOn ℝ ⊤ inversef (Ico 0 (2 * radius 0)) ∧
      (∀ t ∈ Ico u 0, 1 ≤ derivWithin f (Ico u 0) t) ∧
      derivWithin f (Ico u 0) u = 1 ∧
      D W = domainOfDependence (radius W) ∩ {p | p.1 < 2 * radius 0} ∧
      Psi '' Pin = D W ∧
      Psi '' ({u} ×ˢ I) = initialCone (radius W) ∧
      (∀ v ∈ Icc 0 (2 * radius W), rm W (0, v) = v / 2) ∧
      Psi '' (Pin ∩ {p | p.2 = b0VGamma n p.1}) = D W ∩ centerLine ∧
      Psi (0, 0) = (2 * radius 0, 2 * radius 0) ∧
      Psi '' (Pin ∩ {p | p.2 = 0}) = D W ∩ {p | p.2 = 2 * radius 0} ∧
      Psi '' ({0} ×ˢ Icc 0 W) = {2 * radius 0} ×ˢ Icc (2 * radius 0) (2 * radius W) ∧
      (∀ p ∈ D W,
        Om W p = Oraw (inversef p.1, inverseF p.2) /
          (derivWithin f (Ico u 0) (inversef p.1) *
            derivWithin F I (inverseF p.2)) ∧
        rm W p = rraw (inversef p.1, inverseF p.2) ∧
        psi W p = scalarRaw (inversef p.1, inverseF p.2)) ∧
      ContDiffOn ℝ 3 (Om W) (D W) ∧ ContDiffOn ℝ 4 (rm W) (D W) ∧
      ContDiffOn ℝ 3 (psi W) (D W) ∧
      ∀ t ∈ Ico u 0,
        (∫ σ in f t..(2 * radius 0), Real.sqrt (Om W (σ, σ))) = |t| ∧
        psi W (f t, f t) = -Real.sqrt ((2 * n - 1) / (2 * n)) * Real.log (-t) ∧
        psi W (f t, f t) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in f t..(2 * radius 0), Real.sqrt (Om W (σ, σ)))) :
    ∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ (radius W) phiZero D' O' r' psi' →
      ∃ b ∈ centerEndpoint D', ∀ s : ℝ, (s, s) ∈ D' →
        psi' (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..b.1, Real.sqrt (O' (σ, σ))) := by
  dsimp only at hCOV_GAUGE
  obtain ⟨_, hf, _, _, _, _, hD, _, _, _, _, _, _, _, _, _, _, _, htime⟩ := hCOV_GAUGE
  obtain ⟨hr, _, _, hm, _, _, _, hs, _, _, _, hne, _⟩ := hB0_MAIN W hW
  have hzero : (0, 0) ∈ D W := hm.1.2.2.2.2.1 ⟨rfl, le_rfl, by linarith⟩
  have hv : 0 < 2 * radius 0 := by rw [hD] at hzero; exact hzero.2
  have hcut : 2 * radius 0 < 2 * radius W := by
    apply lt_of_le_of_ne hs.1.1.2.2
    intro he
    exact hne (Prod.ext he he)
  apply covRoot_centreProfile_fromGauge_of_inputs hm hv hcut
  refine ⟨hD, ?_⟩
  intro s hs
  have hsd := hs
  rw [hD] at hsd
  have hsi : s ∈ Ico 0 (2 * radius 0) := ⟨hsd.1.1, hsd.2⟩
  have ht := hf.mapsTo_inv hsi
  have hright := hf.rightInvOn hsi
  have hh := htime (inversef s) ht
  rw [hright] at hh
  exact hh.2.2

end Background
end CriticalCollapse.CovRootB
