module

public import CriticalCollapse.Proofs.BpChainC.GeneralPerturbationComplete
public import CriticalCollapse.Proofs.BpChainC.GeneralInstabilityAssembly
public import CriticalCollapse.Proofs.BpChainC.ThetaLower
public import CriticalCollapse.Proofs.BpChainC.EtaDelta
public import CriticalCollapse.Proofs.BpChainC.Instability

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292 Model2

/-- Graph node BP-INST, complete every p>=2 bootstrap/energy assembly.
All owned perturbation, curve, theta/eta, threshold and TSC steps are
internal. Only complete external predecessor conclusions remain explicit. -/
theorem bpInst_bootstrap_assembled_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    let c1 := 1 / (8 * Real.exp 2 * (11 : ℝ))
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    let ΩB := barO r0 vStar Ω2
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    let Cb := BpChainB.Cb p (-Λ) vStar A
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
    (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  dsimp only
  intro BP_RED BP_CONE BP_BS BP_BG BP_PERT_b BP_PERT_LOC
  have hPert := bpPert_assembled_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm vGamma hvGamma
    BP_RED BP_BS BP_BG BP_PERT_b BP_PERT_LOC
  exact bpInst_energy_assembled_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm vGamma hvGamma
    BP_RED BP_CONE hPert BP_BS BP_BG

end CriticalCollapse.BpChainC.General
