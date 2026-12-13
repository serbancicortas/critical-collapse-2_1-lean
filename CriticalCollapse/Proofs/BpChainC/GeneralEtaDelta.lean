module

public import CriticalCollapse.Proofs.BpChainC.GeneralEtaAnalysis
public import CriticalCollapse.Proofs.BpChainC.GeneralCones
public import CriticalCollapse.Proofs.BpChainC.GeneralRegion
public import CriticalCollapse.Proofs.BpChainC.CriterionApplication
public import CriticalCollapse.Proofs.Bpx292.GaugeCones
public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292 Model2

/-- Intrinsic selected-tail helper for BP-INST#eta-delta-estimates,
actual model source interface, every p>=2. This helper takes an already selected curve and theta tail; the complete
existential source interface is below. Closed vertical integrations, the incoming derivative sign, box
closure-interior membership and both cone normalizations are proved internally. -/
theorem bpInst_eta_delta_on_tail {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)
    (epsPrime v0Prime uC : ℝ) (hepsPrime : 0 ≤ epsPrime) :
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
    let c1 := 1 / (8 * Real.exp 2 * (2*p+1 : ℝ))
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let s := barS Λ r0 vStar D₀ Ω0 r0
    let A := ΩBg (-vStar,0)
    ∀ (BP_RED :
    (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint R D (vStar, vStar) ∧ FormsSingularity R D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar))),
    ∀ (BP_PERT : P ⊆ DB ∧ ∀ q ∈ P,
      0 < partialV DB rB q ∧
      (partialV DB rB q ≤ 10 * Real.exp (-b q.1) ∧
        |bL q - b q.1| ≤ q.2 ^ (1 / 4 : ℝ) ∧
        partialV DB rB q = (1 / 2) * Real.exp (-bL q)) ∧
      |γL q - γ0 (q.1, 0)| ≤
        100 * Real.exp (-b q.1) * q.2 ^ (1 / 4 : ℝ) * |q.1| * (γ0 (q.1, 0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1, t) - θ0 (q.1, t)|^2) ≤
        100 * lam^2 * q.2^(2*p+1) * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (2*p + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
    ∀ (BP_BS :
      (∀ q ∈ E0, 1 ≤ hawkingMass Λ E0 ΩBg rBg q ∧ hawkingMass Λ E0 ΩBg rBg q ≤ 1+(-Λ)*rBg q^2) ∧
      (∀ u ∈ Ico (-vStar) 0, 8/((-Λ)*u^2) ≤ γ0 (u,0)) ∧
      (∀ q ∈ E0, partialV E0 rBg q = (1/2)*Real.exp (-bBg q)) ∧
      (AntitoneOn (fun u => ΩBg (u,0)) (Ico (-vStar) 0) ∧
        ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u)*γ0 (u,0)=2*ΩBg (u,0) ∧
          Real.exp (-b u)*γ0 (u,0) ≤ 2*A) ∧
      ((∀ u ∈ Ico (-vStar) 0, 2*Real.log ((-vStar)/u) ≤ b u) ∧
        Tendsto b (𝓝[<] 0) atTop ∧ ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u) ≤ (u/(-vStar))^2) ∧
      ((∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)|/4)*b u) ∧
        MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn b (Ico (-vStar) 0) ∧
        ∀ u ∈ Ico (-vStar) 0, (∫ t in (-vStar)..u, |t| *γ0 (t,0)*Real.exp (b t)) =
          (4/(-Λ))*(Real.exp (b u)-1))),
    ∀ (hCurveTail : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^p = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10*p) : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (hThetaTail : ∀ u ∈ Ico uC 0,
      |u| ≤ min 1 ((c1 / (40000 * (-Λ) + 1 / 2))^(5*p)) →
      lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2)),
    ∃ uPrime > 0, ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2 := by
  dsimp only
  intro BP_RED BP_PERT BP_BS hCurveTail hThetaTail
  let DB := barD r0 vStar D
  let rB := barPull r0 vStar r
  let ΩB := barO r0 vStar Ω2
  let γ0 := barG r0 vStar D₀ Ω0 r0
  let γL := barG r0 vStar D Ω2 r
  let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
  let s := barS Λ r0 vStar D₀ Ω0 r0
  let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
  let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
  let c1 := 1/(8*Real.exp 2*(2*p+1 : ℝ))
  let uPrime := min 1 ((c1/(40000*(-Λ)+1/2))^(5*p))
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have huPrime : 0 < uPrime := by dsimp only [uPrime,c1]; positivity
  refine ⟨uPrime,huPrime,?_⟩
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.1
  have hs : IsDoubleNullSolution 3 (-(-Λ)) DB ΩB rB (barPull r0 vStar φ) := by
    simpa only [neg_neg] using hcov.1
  have hnorms := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.2
  have hPeq : P = BpChainB.perturbationRegion p (-vStar) lam epsPrime v0Prime b (fun u => γ0 (u,0)) s := by
    ext q
    simp only [P,perturbedRegion,BpChainB.perturbationRegion,b,γ0,s,Nat.cast_ofNat]
  have hanti : AntitoneOn (fun u => Real.exp (-b u)*γ0 (u,0)) (Ico (-vStar) 0) := by
    intro u hu t ht hut
    change Real.exp (-b t)*γ0 (t,0) ≤ Real.exp (-b u)*γ0 (u,0)
    rw [(BP_BS.2.2.2.1.2 t ht).1,(BP_BS.2.2.2.1.2 u hu).1]
    exact mul_le_mul_of_nonneg_left (BP_BS.2.2.2.1.1 hu ht hut) (by norm_num)
  have hpast : ∀ q ∈ P, ∀ t : ℝ × ℝ, -vStar ≤ t.1 → t.1 ≤ q.1 → 0 ≤ t.2 → t.2 ≤ q.2 → t ∈ P := by
    intro q hq t htu htu' htv htv'
    rw [hPeq] at hq ⊢
    exact BpChainB.perturbationRegion_past hpExp
      BP_BS.2.2.2.2.2.2.2.1 hanti BP_BS.2.2.2.2.2.2.1 hepsPrime hq htu htu' htv htv'
  intro u hu hsmall
  have hu0 : u ∈ Ico (-vStar) 0 := ⟨hCurveTail.2.2.2.1.1.le.trans hu.1,hu.2⟩
  have hq : (u,vSharp u) ∈ P := hCurveTail.2.2.2.2 u hu
  have hv : 0 < vSharp u := (hCurveTail.2.1 u hu0).1
  have hsegP : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ P := fun t ht =>
    perturbedRegion_vertical hepsPrime hq ht
  have hsegD : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ DB := fun t ht => BP_PERT.1 (hsegP t ht)
  have hbox : Icc (-vStar) u ×ˢ Icc 0 (vSharp u) ⊆ DB := by
    intro q hq'
    exact BP_PERT.1 (hpast _ hq q hq'.1.1 hq'.1.2 hq'.2.1 hq'.2.2)
  have hpi : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ closure (interior DB) := by
    intro t ht
    exact rectangle_mem_closure_interior
      (hCurveTail.2.2.2.1.1.trans_le hu.1) hv hbox ⟨⟨hu0.1,le_rfl⟩,ht⟩
  have hrnorm : rB (u,0)=|u|/2 := by
    have hh := (hnorms.1 u hu0).2
    rw [abs_of_neg hu.2]
    linarith
  have hline : ∀ t ∈ Ico (-vStar) 0, (t,(0 : ℝ)) ∈ DB := fun t ht => (hnorms.1 t ht).1
  have hdunorm : partialU DB rB (u,0) = -1/2 := by
    have hd := BpTsc.traceU_derivative
      (hs.2.2.2.1.differentiableOn (by norm_num) (u,0) (hline u hu0)) hline
    have hn : HasDerivWithinAt (fun t => rB (t,0)) (-1/2) (Ico (-vStar) 0) u := by
      apply ((((hasDerivAt_id u).neg).div_const 2).hasDerivWithinAt.congr_of_mem ?_ hu0)
      intro t ht
      have hh := (hnorms.1 t ht).2
      change barPull r0 vStar r (t,0) = -t/2
      linarith
    exact (hd.derivWithin (uniqueDiffOn_Ico (-vStar) 0 u hu0)).symm.trans
      (hn.derivWithin (uniqueDiffOn_Ico (-vStar) 0 u hu0))
  have hg0 : 0 < γ0 (u,0) := (div_pos (by norm_num : (0 : ℝ) < 8)
    (mul_pos hL (sq_pos_of_ne_zero hu.2.ne))).trans_le (BP_BS.2.1 u hu0)
  have hgeom : ∀ t ∈ Icc 0 (vSharp u),
      (|u|/2 ≤ rB (u,t) ∧ rB (u,t) ≤ |u|) ∧
      renormLapse DB ΩB rB (u,t) ≤ 2*γ0 (u,0) ∧
      (1/2 : ℝ) ≤ |partialU DB rB (u,t)| ∧
      Real.exp (-b u)/6 ≤ partialV DB rB (u,t) ∧ partialV DB rB (u,t) ≤ 10*Real.exp (-b u) := by
    intro t ht
    have hh := BP_PERT.2 _ (hsegP t ht)
    exact ⟨hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1.2,hh.2.2.2.2.2.2.2.1.1,
      hh.2.2.2.2.2.2.2.2,hh.2.1.1⟩
  have htheta := hThetaTail u hu hsmall
  have hh := bpInst_eta_delta_on_segment hs hL hu.2 (neg_neg_iff_pos.mpr hvStar.1)
    hv hg0 (show 0 ≤ c1 by dsimp only [c1]; positivity) hsegD hpi hrnorm hdunorm hgeom
    (BP_BS.2.2.2.2.1.2.2 u hu0) (hCurveTail.2.1 u hu0).2 (htheta.2.trans htheta.1)
  simpa only [neg_neg,neg_sq,DB,rB,ΩB,b,c1,vSharp,γ0,barG,barTheta] using hh

/-- Graph node BP-INST#eta-delta-estimates,
source interface. Both predecessor tails remain existential, including all
clauses of BP-CURVE and the complete two-inequality theta predecessor.
The source witnesses are selected inside the proof, never promoted to parameters. -/
theorem bpInst_eta_delta_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)
    (epsPrime v0Prime : ℝ) (hepsPrime : 0 ≤ epsPrime) :
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
    let c1 := 1 / (8 * Real.exp 2 * (2*p+1 : ℝ))
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let s := barS Λ r0 vStar D₀ Ω0 r0
    let A := ΩBg (-vStar,0)
    ∀ (BP_RED :
    (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint R D (vStar, vStar) ∧ FormsSingularity R D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar))),
    ∀ (BP_PERT : P ⊆ DB ∧ ∀ q ∈ P,
      0 < partialV DB rB q ∧
      (partialV DB rB q ≤ 10 * Real.exp (-b q.1) ∧
        |bL q - b q.1| ≤ q.2 ^ (1 / 4 : ℝ) ∧
        partialV DB rB q = (1 / 2) * Real.exp (-bL q)) ∧
      |γL q - γ0 (q.1, 0)| ≤
        100 * Real.exp (-b q.1) * q.2 ^ (1 / 4 : ℝ) * |q.1| * (γ0 (q.1, 0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1, t) - θ0 (q.1, t)|^2) ≤
        100 * lam^2 * q.2^(2*p+1) * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (2*p + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
    ∀ (BP_BS :
      (∀ q ∈ E0, 1 ≤ hawkingMass Λ E0 ΩBg rBg q ∧ hawkingMass Λ E0 ΩBg rBg q ≤ 1+(-Λ)*rBg q^2) ∧
      (∀ u ∈ Ico (-vStar) 0, 8/((-Λ)*u^2) ≤ γ0 (u,0)) ∧
      (∀ q ∈ E0, partialV E0 rBg q = (1/2)*Real.exp (-bBg q)) ∧
      (AntitoneOn (fun u => ΩBg (u,0)) (Ico (-vStar) 0) ∧
        ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u)*γ0 (u,0)=2*ΩBg (u,0) ∧
          Real.exp (-b u)*γ0 (u,0) ≤ 2*A) ∧
      ((∀ u ∈ Ico (-vStar) 0, 2*Real.log ((-vStar)/u) ≤ b u) ∧
        Tendsto b (𝓝[<] 0) atTop ∧ ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u) ≤ (u/(-vStar))^2) ∧
      ((∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)|/4)*b u) ∧
        MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn b (Ico (-vStar) 0) ∧
        ∀ u ∈ Ico (-vStar) 0, (∫ t in (-vStar)..u, |t| *γ0 (t,0)*Real.exp (b t)) =
          (4/(-Λ))*(Real.exp (b u)-1))),
    ∀ (BP_CURVE : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^p = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10*p) : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
      ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (BP_INST_theta_integral_lower_bound : ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      |u| ≤ min 1 ((c1 / (40000 * (-Λ) + 1 / 2))^(5*p)) →
      lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2)),
    ∃ uC ∈ Ioo (-vStar) 0, ∃ uPrime > 0, ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2 := by
  dsimp only
  intro BP_RED BP_PERT BP_BS BP_CURVE BP_INST_theta_integral_lower_bound
  obtain ⟨uT,huT,htheta⟩ := BP_INST_theta_integral_lower_bound
  obtain ⟨uB,huB,hmember⟩ := BP_CURVE.2.2.2
  let uC := max uT uB
  have huC : uC ∈ Ioo (-vStar) 0 :=
    ⟨huT.1.trans_le (le_max_left _ _),max_lt huT.2 huB.2⟩
  have hmem : ∀ u ∈ Ico uC 0, (u,sourceVSharp p Λ r0 vStar D₀ Ω0 lam u) ∈
      perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime := by
    intro u hu
    exact hmember u ⟨(le_max_right uT uB).trans hu.1,hu.2⟩
  refine ⟨uC,huC,?_⟩
  exact bpInst_eta_delta_on_tail hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    epsPrime v0Prime uC hepsPrime BP_RED BP_PERT BP_BS
    ⟨BP_CURVE.1,BP_CURVE.2.1,BP_CURVE.2.2.1,huC,hmem⟩
    (fun u hu hs => htheta u ⟨(le_max_left uT uB).trans hu.1,hu.2⟩ hs)

end CriticalCollapse.BpChainC.General
