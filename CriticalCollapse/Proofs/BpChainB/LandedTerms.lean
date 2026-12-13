module

public import CriticalCollapse.Proofs.BpChainB.LandedExact
public import CriticalCollapse.Proofs.BpChainB.RectangleConstruction
public import CriticalCollapse.Proofs.BpChainB.TermsSource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PERT-b#terms: the complete source
conclusion on the actual source family chart for every p>=2. The landed exact-representations
predecessor is instantiated internally. Full BP-BS/BP-BG inputs, where
needed, retain every clause; no hBPExact or BP-RED premise remains. -/
theorem bpPertB_terms_landed_of_inputs {p : ℕ} (hp : 2 ≤ p) {Λ RSource vStar lam : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase DActual : Set (ℝ × ℝ)}
    {OBase rBase phiBase OActual rActual phiActual : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hm : IsMaximalDevelopment 3 Λ RSource (BpChainC.General.phiLam p datum vStar lam) DActual OActual rActual phiActual) :
    ∀
    {uTop vTop epsPrime vp v0: ℝ}
    (huTop : uTop ∈ Ico (-vStar) 0)
    (hvTop : 0 ≤ vTop)
    (hv1 : vTop ≤ (2*RSource-vStar))
    (hvp : vp ≤ v0)
    (hv0 : v0 ≤ 1)
    (hv0U : v0 ≤ |(-vStar)|/2000)
    (heps : epsPrime ∈ Icc 0 1)
    (heps5 : epsPrime ≤ backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0)))
    (hS8 : 330000*(-Λ)*(barO rBase vStar OBase (-vStar,0))*|(-vStar)| *vp ≤ 1)
    (hRD : Icc (-vStar) uTop ×ˢ Icc 0 vTop ⊆ (barD rBase vStar (DActual ∩ {q | q.1 < vStar}))),
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let R := Icc (-vStar) uTop ×ˢ Icc 0 vTop
    let U := |(-vStar)|
    let g0 := renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let gl := renormLapse (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    let theta0 := renormDvPhi E (barPull rBase vStar rBase) (barPull rBase vStar phiBase)
    let thetal := renormDvPhi (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let bl := coneB (-Λ) (-vStar) (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    let s := coneS (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let x := coneX (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let Theta := thetaIntegralDifference E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let P := backgroundRegion (-vStar) v0 (backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0))) s
    let Pl := perturbationRegion p (-vStar) lam epsPrime vp b gamma s
    let Q := errorIntegral (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barO rBase vStar OActual) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let I := errorTermI (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let II := errorTermII (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual)
    let III := errorTermIII (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    ∀ (hRPl : R ⊆ Pl)
      (hH1 : ∀ q ∈ R, 0 < partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q)
      (hH2 : ∀ q ∈ R, (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1))
      (hH3 : ∀ q ∈ R, gl q ≤ 2*gamma q.1 ∧ |partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q| ≤ 1)
    (hBPBs : (∀ q ∈ E, 1 ≤ hawkingMass (-(-Λ)) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q ∧ hawkingMass (-(-Λ)) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q ≤ 1 + (-Λ) * (barPull rBase vStar rBase) q ^ 2) ∧
      (∀ u ∈ Ico (-vStar) 0, 8 / ((-Λ) * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E (barPull rBase vStar rBase) q = (1 / 2 : ℝ) * Real.exp (-coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q)) ∧
      AntitoneOn (fun u => (barO rBase vStar OBase) (u, 0)) (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, Real.exp (-b u) * gamma u = 2 * (barO rBase vStar OBase) (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * (barO rBase vStar OBase (-vStar,0))) ∧
      (∀ u ∈ Ico (-vStar) 0, 2 * Real.log ((-vStar) / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / (-vStar)) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)| / 4) * b u) ∧
      MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn b (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, (∫ t in (-vStar)..u, |t| * gamma t * Real.exp (b t)) =
        (4 / (-Λ)) * (Real.exp (b u) - 1)))
    (hBPBg : ∀ q ∈ P,
      ((|q.1| / 2 ≤ (barPull rBase vStar rBase) q ∧ (barPull rBase vStar rBase) q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU E (barPull rBase vStar rBase) q| ∧ |partialU E (barPull rBase vStar rBase) q| ≤ 1) ∧
        |coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q - b q.1| ≤ Real.log 2 ∧
        Real.exp (-b q.1) / 4 ≤ partialV E (barPull rBase vStar rBase) q ∧ partialV E (barPull rBase vStar rBase) q ≤ Real.exp (-b q.1)) ∧
      ((hawkingMass (-(-Λ)) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q - hawkingMass (-(-Λ)) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (q.1,0)) / ((-Λ) * (barPull rBase vStar rBase) q ^ 2) ≤
        (barPull rBase vStar rBase) q / (barPull rBase vStar rBase) (q.1,0) - 1 ∧ (barPull rBase vStar rBase) q / (barPull rBase vStar rBase) (q.1,0) - 1 ≤ 200 * q.2 * |q.1| / (-vStar) ^ 2) ∧
      (gamma q.1 ≤ renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase) q ∧ renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase) q ≤ Real.exp (1 / 2) * gamma q.1) ∧
      (((∫ t in (0 : ℝ)..q.2, renormDvPhi E (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (q.1,t) ^ 2 * partialV E (barPull rBase vStar rBase) (q.1,t)) ≤
          10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b q.1) * gamma q.1) ∧
        (∫ t in (0 : ℝ)..q.2, renormDvPhi E (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (q.1,t) ^ 2) ≤ 40000 * (-Λ) * q.2 * |q.1| * gamma q.1) ∧
      (∫ t in q.1..0, {t : ℝ | (t,q.2) ∈ P}.indicator
        (fun t => |t| * (gamma t)⁻¹ * (partialU E (barPull rBase vStar phiBase) (t,q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2)
    ,
    ∀ q ∈ R,
      Q q ≤ 3 * (I q + II q + III q) ∧
      I q ≤ K5 (-Λ) U (barO rBase vStar OBase (-vStar,0)) ^ 2 / (7 * U ^ 2) * q.2 ^ (3 / 2 : ℝ) *
        (lam ^ 2 * q.2 ^ (2 * p)) ∧
      II q ≤ (185000000000 * (-Λ) ^ 2 * (barO rBase vStar OBase (-vStar,0)) ^ 2 * U ^ (-2 : ℝ) * (max 0 (Real.log U) + p) +
        7600000 * (-Λ) * (barO rBase vStar OBase (-vStar,0)) ^ 2 * (max 1 U) ^ (1 / 10 : ℝ)) * q.2 ^ (3 : ℝ) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) ∧
      III q ≤ (21000000000000000 * (-Λ) ^ 3 * (barO rBase vStar OBase (-vStar,0)) ^ 3 * U⁻¹ * q.2 ^ (67 / 20 : ℝ) +
        820000000000 * (-Λ) ^ 2 * (barO rBase vStar OBase (-vStar,0)) ^ 3 * U * (max 1 U) ^ (1 / 10 : ℝ) * q.2 ^ (59 / 20 : ℝ) +
        730000000000000 * (-Λ) ^ 2 * (barO rBase vStar OBase (-vStar,0)) ^ 2 * q.2 ^ (7 / 5 : ℝ) +
        1640000000000 * (-Λ) * (barO rBase vStar OBase (-vStar,0)) ^ 2 * (max 1 U) ^ (1 / 10 : ℝ) * q.2 ^ (9 / 10 : ℝ)) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) := by
  dsimp only
  intro uTop vTop epsPrime vp v0 huTop hvTop hv1 hvp hv0 hv0U heps heps5 hS8 hRD hRPl hH1 hH2 hH3 hBPBs hBPBg
  let D := barD rBase vStar (DActual ∩ {q | q.1 < vStar})
  let O0 := barO rBase vStar OBase
  let r0 := barPull rBase vStar rBase
  let phi0 := barPull rBase vStar phiBase
  let Ol := barO rBase vStar OActual
  let rl := barPull rBase vStar rActual
  let phil := barPull rBase vStar phiActual
  let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
  have hE := background_bar_domain hΛ hvStar hm0.1 hD0
  have hdC := Prio17.development_before hvStar.1 hm.1
  have hDu0 : ∀ q ∈ DBase, q.1 < vStar := fun _ hq => (hD0 ▸ hq).2
  have hcov0 := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hm0.1 hDu0
  have hcov := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hdC (fun _ hq => hq.2)
  have hb : IsDoubleNullSolution 2 (-(-Λ)) E O0 r0 phi0 := by
    simpa only [hE,neg_neg] using BpChainA.solution_two_of_three hcov0.1
  have hl : IsDoubleNullSolution 2 (-(-Λ)) D Ol rl phil := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov.1
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hA : 0 < O0 (-vStar,0) := hb.2.2.2.2.2.1 _ ⟨⟨le_rfl,neg_lt_zero.mpr hvStar.1⟩,le_rfl,by linarith only [hvStar.2]⟩
  obtain ⟨_,hn⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD0
  have hnorm : ∀ u ∈ Ico (-vStar) 0, r0 (u,0) = -u/2 := by
    intro u hu
    have hh := hn u hu
    dsimp only [r0,barPull]; rw [zero_add]; linarith only [hh]
  have hrv0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 vTop,
      0 < partialV (barD rBase vStar DBase) (barPull rBase vStar rBase) q := by
    intro q hq
    have hqE : q ∈ E := ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hv1⟩
    have hdv := hBPBs.2.2.1 q hqE
    rw [hE]
    rw [hdv]
    positivity
  have hRep := bpPertLoc_exactRepresentations_landed hp hΛ hvStar hm0 hD0 hm huTop
    ⟨hvTop,hv1⟩ hRD hH1 hrv0
  have hExact := hRep
  simp only [hE] at hExact
  exact bpPertB_terms_of_inputs (p := p) hp hL hA huTop hvTop hv1 hvp hv0 hv0U heps heps5 hS8 D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hExact

end CriticalCollapse.BpChainB
