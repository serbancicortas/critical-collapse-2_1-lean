module

public import CriticalCollapse.Proofs.B0ChainC.Main
public import CriticalCollapse.Proofs.CovRootA.SolRestriction

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0Univ

open Set B0 B0x287 B0ChainB Elem
open scoped ContDiff

/-- A maximal development uses the datum only on its initial radius interval. -/
private theorem maximalDevelopment_congr_datum {Λ R : ℝ} {f g : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} (heq : EqOn f g (Icc 0 R))
    (h : IsMaximalDevelopment 3 Λ R f D O r phi) :
    IsMaximalDevelopment 3 Λ R g D O r phi := by
  have devCongr {f' g' : ℝ → ℝ} {D' : Set (ℝ × ℝ)} {O' r' phi' : ℝ × ℝ → ℝ}
      (e : EqOn f' g' (Icc 0 R)) (hd : IsDevelopment 3 Λ R f' D' O' r' phi') :
      IsDevelopment 3 Λ R g' D' O' r' phi' := by
    obtain ⟨hR, hsub, hopen, hpast, hcone, hsol, hcenter, hmass, hinit⟩ := hd
    refine ⟨hR, hsub, hopen, hpast, hcone, hsol, hcenter, hmass, ?_⟩
    intro p hp
    have hp' : p.2 / 2 ∈ Icc 0 R := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    exact ⟨(hinit p hp).1, (hinit p hp).2.trans (e hp')⟩
  exact ⟨devCongr heq h.1, fun D' O' r' phi' hd hsub hO hr hphi =>
    h.2 D' O' r' phi' (devCongr heq.symm hd) hsub hO hr hphi⟩

section

variable {n : ℕ} {Λ κ uIn V0 : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hV0 : 0 < V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hV0 hB0SOL hB0EXTPOS in
/-- Graph node B0-EXTPOS (BRANCH-ZERO L.431–435, L.589):
the full expansion bound persists on later cones of the supplied solution. -/
theorem b0Extpos_restrict {u : ℝ} (hu : u ∈ Ico uIn 0) :
    ∀ p ∈ regionExt u V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt u V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
  have hsub : regionExt u V0 ⊆ regionExt uIn V0 := fun _ hp =>
    ⟨hu.1.trans hp.1, hp.2⟩
  have hP : regionExt uIn V0 ⊆ b0P n uIn V0 := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hr := (hB0SOL.1.2.2.2.1.differentiableOn (by norm_num)).mono hP
  intro p hp
  rw [Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) hp (hr p (hsub hp))]
  exact hB0EXTPOS p (hsub hp)

include hn hΛ hV0 hB0SOL hB0EXTPOS in
/-- Graph node B0-RPOS (BRANCH-ZERO L.437–440, L.589):
off-centre positivity and all exterior lower bounds on every restricted cone
of the same supplied background. -/
theorem b0Rpos_on_any_background {u : ℝ} (hu : u ∈ Ico uIn 0) :
    (∀ p ∈ b0P n u V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
    ∀ p ∈ regionExt u V0,
      r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
  have h := b0Rpos_fromSolution_of_inputs hn hΛ (hu.1.trans_lt hu.2) hB0SOL hB0EXTPOS hV0
  constructor
  · intro p hp hne
    exact h.1 p ⟨⟨hu.1.trans hp.1, hp.2⟩, fun hg => hne hg.2.2⟩
  · exact fun p hp => h.2 p ⟨hu.1.trans hp.1, hp.2⟩

include hn hΛ hV0 hB0SOL hB0EXTPOS in
/-- Graph node B0-DATA (BRANCH-ZERO L.474–480):
the full induced-data conclusion for the supplied datum and inverse on the
source gauge intervals, simultaneously for all cutoffs of the later cone. -/
theorem b0Data_on_any_background {u : ℝ} (hu : u ∈ Ico uIn 0)
    {phiZero inverseF : ℝ → ℝ}
    (hDatum : EqOn phiZero (initialScalar n u V0 r phi) (Icc 0 (r (u, V0))))
    (hInverse : EqOn inverseF (Function.invFunOn (gaugeF u r) (Icc (b0VGamma n u) V0))
      (Icc 0 (2 * r (u, V0)))) :
    (∀ W ∈ Ioc 0 V0,
      (∀ rho ∈ Icc 0 (r (u, W)), phiZero rho = phi (u, inverseF (2 * rho))) ∧
      ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, W))) ∧
      ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, V0))) ∧
      (W < V0 → r (u, W) ∈ interior (Icc 0 (r (u, V0))) ∧
        ContDiffAt ℝ 3 phiZero (r (u, W))) ∧
      derivWithin phiZero (Icc 0 (r (u, W))) 0 = b0c n / |u|) ∧
    derivWithin phiZero (Icc 0 (r (u, V0))) 0 = b0c n / |u| := by
  have hsol := CovRootA.covRestrictDerived_sol_of_inputs hn hu hV0 hB0SOL
  have hext := b0Extpos_restrict hV0 hB0SOL hB0EXTPOS hu
  have hF (W : ℝ) : gaugeF u r W / 2 = r (u, W) := by unfold gaugeF; ring
  have hdata (W : ℝ) (hW : W ∈ Ioc 0 V0) :=
    b0Data_fromSolution_of_inputs hn hΛ hu.2 hW hsol hext
  have htop : V0 ∈ Ioc 0 V0 := ⟨hV0, le_rfl⟩
  have htopData := hdata V0 htop
  simp only [hF] at htopData
  have hpos (W : ℝ) (hW : W ∈ Ioc 0 V0) : 0 < r (u, W) := by
    have h := (b0Rpos_on_any_background hn hΛ hV0 hB0SOL hB0EXTPOS hu).2 (u, W)
      ⟨le_rfl, hu.2, hW.1.le, hW.2⟩
    exact h.2.2.trans_le (h.2.1.trans h.1)
  have hreg := htopData.2.1.congr hDatum
  have horigin (W : ℝ) (hW : W ∈ Ioc 0 V0) :
      (∀ rho ∈ Icc 0 (r (u, W)), phiZero rho = phi (u, inverseF (2 * rho))) ∧
      ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, W))) ∧
      ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, V0))) ∧
      (W < V0 → r (u, W) ∈ interior (Icc 0 (r (u, V0))) ∧
        ContDiffAt ℝ 3 phiZero (r (u, W))) ∧
      derivWithin phiZero (Icc 0 (r (u, W))) 0 = b0c n / |u| := by
    have h := hdata W hW
    simp only [hF] at h
    have hle : r (u, W) ≤ r (u, V0) := by
      rcases hW.2.lt_or_eq with hlt | rfl
      · exact (h.2.2.2.1 hlt).le
      · exact le_rfl
    have hsub := Icc_subset_Icc_right (b := (0 : ℝ)) hle
    have heq := hDatum.mono hsub
    refine ⟨?_, h.2.1.congr heq, hreg, ?_, ?_⟩
    · intro rho hrho
      have hrho' := hsub hrho
      have hv : 2 * rho ∈ Icc 0 (2 * r (u, V0)) := ⟨by linarith [hrho'.1], by linarith [hrho'.2]⟩
      rw [heq hrho, h.1 rho hrho, hInverse hv]
    · intro hlt
      have hmem : r (u, W) ∈ interior (Icc 0 (r (u, V0))) := by
        rw [interior_Icc]
        exact ⟨hpos W hW, h.2.2.2.1 hlt⟩
      exact ⟨hmem, hreg.contDiffAt (mem_interior_iff_mem_nhds.mp hmem)⟩
    · rw [derivWithin_congr heq (heq ⟨le_rfl, (hpos W hW).le⟩)]
      exact h.2.2.2.2
  exact ⟨horigin, (horigin V0 htop).2.2.2.2⟩

include hn hΛ hV0 hB0SOL hB0EXTPOS in
/-- Graph node B0-MAIN (BRANCH-ZERO L.32–58, L.599–604):
all six source clauses for the supplied carriers at every admissible cutoff
of one fixed background. The initial datum and model-gauge fields may be
any representatives agreeing with their source values on the physical domains. -/
theorem b0Main_on_any_background {u : ℝ} (hu : u ∈ Ico uIn 0)
    {radius phiZero : ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Om rm psi : ℝ → ℝ × ℝ → ℝ}
    (hRadius : EqOn radius (fun W => r (u, W)) (Icc 0 V0))
    (hDatum : EqOn phiZero (initialScalar n u V0 r phi) (Icc 0 (r (u, V0))))
    (hGauge : ∀ W ∈ Ioc 0 V0,
      D W = gaugeD (r (u, W)) (2 * r (u, 0)) ∧
      EqOn (Om W) (gaugeLapse n u V0 O r) (D W) ∧
      EqOn (rm W) (gaugeRadius n u V0 r) (D W) ∧
      EqOn (psi W) (gaugeScalar n u V0 r phi) (D W)) :
    ∀ W ∈ Ioc 0 V0,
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
      ContDiffOn ℝ 3 (psi W) (D W) ∧
      centerEndpoint (D W) = {(2 * radius 0, 2 * radius 0)} ∧
      closure (D W) \ D W = {(2 * radius 0, 2 * radius 0)} ∪ centralSingularBoundary (D W) := by
  intro W hW
  rw [hRadius ⟨hW.1.le, hW.2⟩, hRadius ⟨le_rfl, hV0.le⟩]
  have hsol := CovRootA.covRestrictDerived_sol_of_inputs hn hu hV0 hB0SOL
  have hext := b0Extpos_restrict hV0 hB0SOL hB0EXTPOS hu
  have hF (x : ℝ) : gaugeF u r x / 2 = r (u, x) := by unfold gaugeF; ring
  obtain ⟨hD, hO, hr, hphi⟩ := hGauge W hW
  have hG := B0ChainB.b0Gauge_fromSolution_of_inputs hn hΛ hu.2 hW hsol hext
  have hmain := B0ChainC.b0Main_allCutoffs_of_inputs hn hΛ hu.2 hsol hext W hW
  simp only [hF] at hmain hG
  change D W = domainOfDependence (r (u, W)) ∩ {p | p.1 < 2 * r (u, 0)} at hD
  have hCanonical : D W = gaugeD (r (u, W)) (gaugeF u r 0) := hD
  rw [← hCanonical] at hmain
  obtain ⟨⟨hpos, hreg⟩, hmax, hall, ⟨hproper, hexp, hcentral⟩,
    ⟨hne, hcenter, hfirst, hsplit, hsingular⟩, hOreg, hrreg, hphireg⟩ := hmain
  have hdata := b0Data_fromSolution_of_inputs hn hΛ hu.2 hW hsol hext
  simp only [hF] at hdata
  have hle : r (u, W) ≤ r (u, V0) := by
    rcases hW.2.lt_or_eq with hlt | rfl
    · exact (hdata.2.2.2.1 hlt).le
    · exact le_rfl
  have heq := hDatum.mono (Icc_subset_Icc_right (b := (0 : ℝ)) hle)
  have hmax' := Gt21Fix188.isMaximalDevelopment_congr hO.symm hr.symm hphi.symm
    (maximalDevelopment_congr_datum heq.symm hmax)
  have hboundary := CovRootB.covCut0_boundaryOfGauge hG.2.2.1.1 hG.2.2.1.2.1 hD
  refine ⟨hpos, hreg.congr heq, hD, hmax', ?_, hproper, ?_, hfirst, hboundary.2.1,
    hsingular, hcentral, hne, hOreg.congr hO, hrreg.congr hr, hphireg.congr hphi,
    hcenter, hsplit⟩
  · intro D' O' r' psi' h
    obtain ⟨hD', hO', hr', hphi'⟩ := hall D' O' r' psi'
      (maximalDevelopment_congr_datum heq h)
    exact ⟨hD', hO'.trans hO.symm, hr'.trans hr.symm, hphi'.trans hphi.symm⟩
  · intro p hp
    rw [Calc.partialV_congr hr hp]
    exact hexp p hp

end

end CriticalCollapse.B0Univ
