module

public import CriticalCollapse.Proofs.BpChainC.GeneralModelCurve
public import CriticalCollapse.Proofs.BpChainC.GeneralThetaLower
public import CriticalCollapse.Proofs.BpChainC.GeneralEtaDelta
public import CriticalCollapse.Proofs.BpChainC.GeneralInstability

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292 Model2

/-- Graph node BP-INST, assembled at the
source's exact lambda-free cutoffs, every p>=2. Curve construction, the two theta
integral inequalities, all eta/delta estimates, threshold selection and TSC
application are internal proofs. The only remaining inputs are the complete
BP-RED, BP-CONE, BP-PERT, BP-BS and BP-BG source conclusions. -/
theorem bpInst_energy_assembled_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)
    (vGamma : ℝ) (hvGamma : 0 < vGamma) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    let s := barS Λ r0 vStar D₀ Ω0 r0
    let A := barO r0 vStar Ω0 (-vStar,0)
    let c1 := 1 / (8 * Real.exp 2 * (2*p+1 : ℝ))
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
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
    ∀ (BP_CONE :
      ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
        Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
      (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2)),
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
    ∀ (BP_BG : ∀ q ∈ P0,
      (|q.1|/2 ≤ rBg q ∧ rBg q ≤ |q.1|) ∧
      ((1/2 : ℝ) ≤ |partialU E0 rBg q| ∧ |partialU E0 rBg q| ≤ 1) ∧
      |bBg q-b q.1| ≤ Real.log 2 ∧
      (Real.exp (-b q.1)/4 ≤ partialV E0 rBg q ∧ partialV E0 rBg q ≤ Real.exp (-b q.1)) ∧
      ((mBg q-mBg (q.1,0))/((-Λ)*rBg q^2) ≤ rBg q/rBg (q.1,0)-1 ∧
        rBg q/rBg (q.1,0)-1 ≤ 200*q.2*|q.1|/(-vStar)^2) ∧
      (γ0 (q.1,0) ≤ γ0 q ∧ γ0 q ≤ Real.exp (1/2)*γ0 (q.1,0)) ∧
      (∫ t in (0 : ℝ)..q.2, (θ0 (q.1,t))^2 * partialV E0 rBg (q.1,t)) ≤
        10000*(-Λ)*q.2*|q.1| *Real.exp (-b q.1)*γ0 (q.1,0) ∧
      (∫ t in (0 : ℝ)..q.2, (θ0 (q.1,t))^2) ≤ 40000*(-Λ)*q.2*|q.1| *γ0 (q.1,0) ∧
      (∫ t in q.1..(0 : ℝ), |t| * (γ0 (t,0))⁻¹ *
        P0.indicator (fun q => |partialU E0 (barPull r0 vStar φ0Dev) q|^2) (t,q.2)) ≤ 50*(-Λ)*q.1^2),
    (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  dsimp only
  intro BP_RED BP_CONE BP_PERT BP_BS BP_BG
  let A := barO r0 vStar Ω0 (-vStar,0)
  let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
  let v0Prime := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hA : 0 < A := (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.2).2.2
  dsimp only [A] at hA
  have heps : 0 < epsPrime := by
    dsimp only [epsPrime,sourceEps5,BpChainB.backgroundEps5]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hv0 : 0 < sourceV0 Λ R vStar r0 Ω0 vGamma := by
    dsimp only [sourceV0,BpChainB.backgroundV0]
    have hvS : 0 < vStar := hvStar.1
    have hv1 : 0 < 2*R-vStar := by linarith [hvStar.2]
    positivity
  have hvp : 0 < v0Prime := BpChainB.v0Prime_pos p hL hvStar.1 hA hv0
  obtain ⟨hcontinuous,hidentity,hlim,uC,huC,hmember⟩ :=
    bpCurve_source_of_inputs hpExp hΛ hvStar hm0 hD₀Dom heps hvp _hlam BP_BS
  have hcurve : ContinuousOn (sourceVSharp p Λ r0 vStar D₀ Ω0 lam) (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < sourceVSharp p Λ r0 vStar D₀ Ω0 lam u ∧
        |lam| * (sourceVSharp p Λ r0 vStar D₀ Ω0 lam u)^p =
          Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (u,0)) * |u|^(1/2-1/(10*p) : ℝ) *
            Real.sqrt (barG r0 vStar D₀ Ω0 r0 (u,0))) ∧
      Tendsto (sourceVSharp p Λ r0 vStar D₀ Ω0 lam) (𝓝[<] 0) (𝓝 0) ∧
      uC ∈ Ioo (-vStar) 0 ∧ ∀ u ∈ Ico uC 0,
        (u,sourceVSharp p Λ r0 vStar D₀ Ω0 lam u) ∈
          perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime :=
    ⟨hcontinuous,hidentity,hlim,huC,hmember⟩
  have htheta := bpInst_theta_lower_on_tail hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma uC BP_RED BP_PERT BP_BG hcurve
  have heta := bpInst_eta_delta_on_tail hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    epsPrime v0Prime uC heps.le BP_RED BP_PERT BP_BS hcurve htheta
  exact bpInst_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm epsPrime v0Prime uC heps.le
    BP_RED BP_CONE BP_PERT hcurve htheta heta

end CriticalCollapse.BpChainC.General
