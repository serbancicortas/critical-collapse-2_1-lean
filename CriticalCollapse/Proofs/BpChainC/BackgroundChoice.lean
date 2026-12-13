module

public import CriticalCollapse.Proofs.BpChainC.BackgroundPerturbation
public import CriticalCollapse.Proofs.BpChainC.GeneralEtaDelta
public import CriticalCollapse.Proofs.BpChainC.GeneralChoice

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- BP-INST#choice-u-dprime, every p>=2. Under the abstract background assumptions, the proof supplies the reduction, cone, blueshift and curve inputs and carries out the intervening steps. The remaining complete source inputs are BP-BG, BP-PERT-b and BP-PERT-LOC. -/
theorem bpInst_choice_background_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1))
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
    let ΩB := barO r0 vStar Ω2
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    let Cb := BpChainB.Cb p (-Λ) vStar A
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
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
    ∀ (BP_PERT_b : ∀ uTop w, uTop ∈ Ico (-vStar) 0 → 0 ≤ w →
      ∀ (hKP : K uTop w ⊆ P) (hKD : K uTop w ⊆ DB),
    ∀ (hBootstrap : ∀ q ∈ K uTop w,
      0 < partialV DB rB q ∧
      partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
      |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1)),
      ∀ (hGammaDu : ∀ q ∈ K uTop w, γL q ≤ 2*γ0 (q.1,0) ∧ |partialU DB rB q| ≤ 1),
      ∀ q ∈ K uTop w,
        BpChainB.errorIntegral (-Λ) (-vStar) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
          ΩB rB (barPull r0 vStar φ) q ≤ Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(2*p+3/2 : ℝ) ∧
        Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(2*p+3/2 : ℝ) ≤ Cb*lam^2*q.2^(2*p+3/2 : ℝ)),
    ∀ (BP_PERT_LOC : ∀ uTop ∈ Ico (-vStar) 0,
      ∃ sigma ∈ Ioc (0 : ℝ) (2*R-vStar), ∃ CK : ℝ,
        K uTop sigma ⊆ DB ∧
        (∀ q ∈ K uTop sigma, 0 < partialV DB rB q ∧ 0 < partialV E0 rBg q) ∧
        (∀ q ∈ K uTop sigma,
          |rB q-rBg q|+|γL q-γ0 q|+|partialU DB rB q-partialU E0 rBg q|+
            |Real.sqrt (rB q)*partialU DB (barPull r0 vStar φ) q-
              Real.sqrt (rBg q)*partialU E0 (barPull r0 vStar φ0Dev) q| ≤ CK*|lam| * q.2^(p+1) ∧
          |θL q-θ0 q|+|partialV DB rB q-partialV E0 rBg q| ≤ CK*|lam| * q.2^p ∧
          |θL q-θ0 q-Real.exp (bL q)*(lam*q.2^p)| ≤ CK*|lam| * q.2^(p+1) ∧
          ∃ omega : ℝ,
            (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) =
              lam^2*Real.exp (2*b q.1)*q.2^(2*p+1)*((1/(2*p+1) : ℝ)+omega) ∧ |omega| ≤ CK*q.2) ∧
        ∃ sigmaPrime ∈ Ioc (0 : ℝ) sigma,
          K uTop sigmaPrime ⊆ DB ∧ ∀ q ∈ K uTop sigmaPrime,
            0 < partialV DB rB q ∧ partialV DB rB q ≤ Real.exp (-b q.1) ∧
            |γL q-γ0 (q.1,0)| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
            (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤ 10*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1)),
    ∃ uC ∈ Ioo (-vStar) 0, ∃ uPrime > 0, ∃ uDprime ∈ Ioo (-vStar) 0,
      uC ≤ uDprime ∧ -uPrime ≤ uDprime ∧
      (∀ u ∈ Ico uDprime 0,
        (c1 / (120 * (-Λ))) * |u| ^ (-1 / (5*p) : ℝ) ≤ ηL u / δL u ∧
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / (5*p) : ℝ) ∧ δL u ≤ 1 / 10) ∧
      (∀ u ∈ Ico uC 0, |u| < (c1 / (120 * (-Λ)))^(5*p) →
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / (5*p) : ℝ)) ∧
      (∀ u ∈ Ico uC 0, |u| ≤ uPrime → vSharp u * |u| ≤ vStar^2 / 200 → δL u ≤ 1 / 10) := by
  dsimp only
  intro BP_BG BP_PERT_b BP_PERT_LOC
  have hred := bpRed_background (pExp := p) hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have hbs := bpBs_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  have hpert := bpPert_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm vGamma hvGamma BP_BG BP_PERT_b BP_PERT_LOC
  have hcurve := BpChainC.bpCurve_background hpExp hΛ hvStar hm0 hD₀Dom
    hNotrap hBlowup hMass vGamma hvGamma _hlam
  have htheta := bpInst_theta_lower_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma hred hpert BP_BG hcurve
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hA := (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm hred.2.2.2).2.2
  have heps : 0 ≤ min 1 (sourceEps5 Λ vStar r0 Ω0) := by
    dsimp only [sourceEps5,BpChainB.backgroundEps5]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have heta := bpInst_eta_delta_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    (min 1 (sourceEps5 Λ vStar r0 Ω0)) (sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma) heps
    hred hpert hbs hcurve htheta
  exact bpInst_choice_source_of_inputs hpExp hΛ hvStar lam _hlam hm
    (min 1 (sourceEps5 Λ vStar r0 Ω0)) (sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma) hcurve heta

end CriticalCollapse.BpChainC.General
