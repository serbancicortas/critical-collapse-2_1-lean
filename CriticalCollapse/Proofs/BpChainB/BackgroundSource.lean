module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.Prio17.ExactSource
public import CriticalCollapse.Proofs.BpChainB.TermsSource
public import CriticalCollapse.Proofs.BpChainB.ErrorSource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- BP-BS,: the entire source conclusion on
its explicit exterior strip. Every predecessor is instantiated from the
approved standing background, with no named predecessor hypothesis. -/
theorem bpBs_full_source {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let gamma := fun u => renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let s := coneS (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    (∀ q ∈ E, 1 ≤ hawkingMass (-(-Λ)) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q ∧ hawkingMass (-(-Λ)) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q ≤ 1 + (-Λ) * (barPull rBase vStar rBase) q ^ 2) ∧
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
        (4 / (-Λ)) * (Real.exp (b u) - 1)) := by
  have hE := BpChainC.bar_background_domain hΛ hvStar hm0 hD0
  have hS : barS Λ rBase vStar DBase OBase rBase =
      coneS (-Λ) (-vStar) (Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar))
        (barO rBase vStar OBase) (barPull rBase vStar rBase) := by
    funext u
    simp only [barS,coneS,barG,hE]
  have hbs := BpChainC.General.bpBs_background hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  dsimp only at hbs ⊢
  rw [hS] at hbs
  simp only [barG,barB,coneB,coneS,hE,neg_neg] at hbs ⊢
  exact ⟨hbs.1,hbs.2.1,hbs.2.2.1,hbs.2.2.2.1.1,hbs.2.2.2.1.2,
    fun u hu => ⟨hbs.2.2.2.2.1.1 u hu,hbs.2.2.2.2.1.2.2 u hu⟩,
    hbs.2.2.2.2.1.2.1,hbs.2.2.2.2.2⟩

/-- BP-BG,: the entire source conclusion,
with its corner width chosen from the background before lambda. -/
theorem bpBg_full_source {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let gamma := fun u => renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let s := coneS (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let P := backgroundRegion (-vStar) (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma)
      (backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0))) s
    ∀ q ∈ P,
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
        (fun t => |t| * (gamma t)⁻¹ * (partialU E (barPull rBase vStar phiBase) (t,q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2 := by
  have hE := BpChainC.bar_background_domain hΛ hvStar hm0 hD0
  have hS : barS Λ rBase vStar DBase OBase rBase =
      coneS (-Λ) (-vStar) (Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar))
        (barO rBase vStar OBase) (barPull rBase vStar rBase) := by
    funext u
    simp only [barS,coneS,barG,hE]
  obtain ⟨vGamma,hvGamma,hbg⟩ :=
    BpChainC.General.bpBg_background hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  refine ⟨vGamma,hvGamma,?_⟩
  dsimp only at hbg ⊢
  rw [hS] at hbg
  simp only [barG,barTheta,barB,coneB,BpChainC.sourceEps5,hE,neg_neg] at hbg ⊢
  intro q hq
  obtain ⟨hr,hdu,hb,hdv,hm,hg,hen,hen2,hflux⟩ := hbg q hq
  refine ⟨⟨hr,hdu,hb,hdv⟩,hm,hg,⟨hen,hen2⟩,?_⟩
  convert hflux using 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [Set.indicator,Set.mem_ofPred_eq,sq_abs]
  split_ifs <;> simp

/-- Graph node BP-PERT-b#terms,:
the complete literal source term bounds with all predecessors instantiated
internally from the standing background. The corner is fixed before p and
lambda. Positive heights use the landed complete exact representations;
zero height follows directly from the error-integral definitions. -/
theorem bpPertB_terms_background {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    ∀ {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} {DActual : Set (ℝ × ℝ)}
      {OActual rActual phiActual : ℝ × ℝ → ℝ}
      (hlam : lam ≠ 0)
      (hm : IsMaximalDevelopment 3 Λ RSource
        (BpChainC.General.phiLam p datum vStar lam) DActual OActual rActual phiActual),
    ∀
    {uTop vTop epsPrime vp: ℝ}
    (huTop : uTop ∈ Ico (-vStar) 0)
    (hvTop : 0 ≤ vTop)
    (hv1 : vTop ≤ (2*RSource-vStar))
    (hvp : vp ≤ (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma))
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
    let P := backgroundRegion (-vStar) (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma) (backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0))) s
    let Pl := perturbationRegion p (-vStar) lam epsPrime vp b gamma s
    let Q := errorIntegral (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barO rBase vStar OActual) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let I := errorTermI (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let II := errorTermII (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual)
    let III := errorTermIII (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    ∀ (hRPl : R ⊆ Pl)
      (hH1 : ∀ q ∈ R, 0 < partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q)
      (hH2 : ∀ q ∈ R, (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1))
      (hH3 : ∀ q ∈ R, gl q ≤ 2*gamma q.1 ∧ |partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q| ≤ 1),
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
  have hbs := bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  obtain ⟨vGamma,hvGamma,hbg⟩ :=
    bpBg_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  refine ⟨vGamma,hvGamma,?_⟩
  intro p hp lam DActual OActual rActual phiActual hlam hm
  dsimp only
  intro uTop vTop epsPrime vp huTop hvTop hv1 hvp heps heps5 hS8 hRD hRPl hH1 hH2 hH3
  have hv01 : BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma ≤ 1 := min_le_left _ _
  have hv0U : BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma ≤ |(-vStar)|/2000 := by
    dsimp only [BpChainC.sourceV0,backgroundV0]
    rw [abs_neg,abs_of_pos hvStar.1]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  let D := barD rBase vStar (DActual ∩ {q | q.1 < vStar})
  let O0 := barO rBase vStar OBase
  let r0 := barPull rBase vStar rBase
  let phi0 := barPull rBase vStar phiBase
  let Ol := barO rBase vStar OActual
  let rl := barPull rBase vStar rActual
  let phil := barPull rBase vStar phiActual
  let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
  have hE := BpChainC.bar_background_domain hΛ hvStar hm0 hD0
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
    have hdv := hbs.2.2.1 q hqE
    rw [hE]
    rw [hdv]
    positivity
  by_cases hzero : vTop = 0
  · subst vTop
    intro q hq
    have hq2 : q.2 = 0 := le_antisymm hq.2.2 hq.2.1
    dsimp only [errorIntegral,errorTermI,errorTermII,errorTermIII]
    rw [hq2]
    simp only [intervalIntegral.integral_same]
    refine ⟨by norm_num,?_,?_,?_⟩ <;> positivity
  have hvpos : 0 < vTop := lt_of_le_of_ne hvTop (Ne.symm hzero)
  have hRep := Prio17.bpPertLoc_exactRepresentations_chart hp hΛ hvStar hm0 hD0
    lam hlam hm uTop vTop huTop ⟨hvpos,hv1⟩ hRD hH1 hrv0
  dsimp only at hRep
  have hExact := And.intro hRep.1 hRep.2.1
  simp only [hE] at hExact
  exact bpPertB_terms_of_inputs (p := p) hp hL hA huTop hvTop hv1 hvp hv01 hv0U
    heps heps5 hS8 D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hbs hbg hExact

/-- Graph node BP-PERT-b,: the complete
source Q estimate with exact Cb and both height-power comparisons. All
predecessors are proved internally. The sharper cited Term I estimate is
derived inside the error assembly, preserving the literal graph contract. -/
theorem bpPertB_background {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    ∀ {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} {DActual : Set (ℝ × ℝ)}
      {OActual rActual phiActual : ℝ × ℝ → ℝ}
      (hlam : lam ≠ 0)
      (hm : IsMaximalDevelopment 3 Λ RSource
        (BpChainC.General.phiLam p datum vStar lam) DActual OActual rActual phiActual),
    ∀
    {uTop vTop epsPrime vp: ℝ}
    (huTop : uTop ∈ Ico (-vStar) 0)
    (hvTop : 0 ≤ vTop)
    (hv1 : vTop ≤ (2*RSource-vStar))
    (hvp : vp ≤ (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma))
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
    let P := backgroundRegion (-vStar) (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma) (backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0))) s
    let Pl := perturbationRegion p (-vStar) lam epsPrime vp b gamma s
    let Q := errorIntegral (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barO rBase vStar OActual) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let I := errorTermI (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let II := errorTermII (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual)
    let III := errorTermIII (-Λ) (-vStar) E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    ∀ (hRPl : R ⊆ Pl)
      (hH1 : ∀ q ∈ R, 0 < partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q)
      (hH2 : ∀ q ∈ R, (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1))
      (hH3 : ∀ q ∈ R, gl q ≤ 2*gamma q.1 ∧ |partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q| ≤ 1),
    ∀ q ∈ R,
      Q q ≤ Cb p (-Λ) U (barO rBase vStar OBase (-vStar,0)) * q.2 ^ (9 / 10 : ℝ) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) ∧
      Cb p (-Λ) U (barO rBase vStar OBase (-vStar,0)) * q.2 ^ (9 / 10 : ℝ) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) ≤
        Cb p (-Λ) U (barO rBase vStar OBase (-vStar,0)) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) := by
  have hbs := bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  obtain ⟨vGamma,hvGamma,hbg⟩ :=
    bpBg_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  refine ⟨vGamma,hvGamma,?_⟩
  intro p hp lam DActual OActual rActual phiActual hlam hm
  dsimp only
  intro uTop vTop epsPrime vp huTop hvTop hv1 hvp heps heps5 hS8 hRD hRPl hH1 hH2 hH3
  have hv01 : BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma ≤ 1 := min_le_left _ _
  have hv0U : BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma ≤ |(-vStar)|/2000 := by
    dsimp only [BpChainC.sourceV0,backgroundV0]
    rw [abs_neg,abs_of_pos hvStar.1]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  let D := barD rBase vStar (DActual ∩ {q | q.1 < vStar})
  let O0 := barO rBase vStar OBase
  let r0 := barPull rBase vStar rBase
  let phi0 := barPull rBase vStar phiBase
  let Ol := barO rBase vStar OActual
  let rl := barPull rBase vStar rActual
  let phil := barPull rBase vStar phiActual
  let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
  have hE := BpChainC.bar_background_domain hΛ hvStar hm0 hD0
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
    have hdv := hbs.2.2.1 q hqE
    rw [hE]
    rw [hdv]
    positivity
  by_cases hzero : vTop = 0
  · subst vTop
    intro q hq
    have hq2 : q.2 = 0 := le_antisymm hq.2.2 hq.2.1
    have hpower : (2*(p : ℝ)+3/2) ≠ 0 := by positivity
    dsimp only [errorIntegral]
    rw [hq2]
    simp only [intervalIntegral.integral_same,Real.zero_rpow hpower,mul_zero,zero_mul,
      le_refl,and_self]
  have hvpos : 0 < vTop := lt_of_le_of_ne hvTop (Ne.symm hzero)
  have hRep := Prio17.bpPertLoc_exactRepresentations_chart hp hΛ hvStar hm0 hD0
    lam hlam hm uTop vTop huTop ⟨hvpos,hv1⟩ hRD hH1 hrv0
  dsimp only at hRep
  have hExact := And.intro hRep.1 hRep.2.1
  simp only [hE] at hExact
  have hRefined := bpPertA_source_of_inputs hp hL hA huTop hvTop hv1 hvp hv01 hv0U
    heps heps5 hS8 D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hbs hbg hExact
  have hTerms := bpPertB_terms_of_inputs hp hL hA huTop hvTop hv1 hvp hv01 hv0U
    heps heps5 hS8 D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hbs hbg hExact
  have hvTop1 : vTop ≤ 1 := by
    have hq : (-vStar,vTop) ∈ Icc (-vStar) uTop ×ˢ Icc 0 vTop :=
      ⟨⟨le_rfl,huTop.1⟩,hvTop,le_rfl⟩
    exact ((hRPl hq).2.2.1.trans (min_le_left _ _)).trans (hvp.trans hv01)
  exact bpPertB_of_inputs hp hL (huTop.1.trans_lt huTop.2) hA huTop ⟨hvTop,hvTop1⟩
    hv1 D O0 r0 phi0 Ol rl phil hb hl hRD hbs hRefined hTerms

end CriticalCollapse.BpChainB
