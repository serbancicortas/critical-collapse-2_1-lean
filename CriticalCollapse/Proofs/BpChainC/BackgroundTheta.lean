module

public import CriticalCollapse.Proofs.BpChainC.BackgroundBlueshift
public import CriticalCollapse.Proofs.BpChainC.GeneralPerturbationAssembly

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-PERT#improve-A3, every p>=2 under the approved abstract background. The full reduction, cone and blueshift inputs are instantiated internally; all remaining predecessor clauses and the full source conclusion are retained. -/
theorem bpPert_improveA3_background_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1))
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (uTop w : ℝ) (huTop : uTop ∈ Ico (-vStar) 0) (hw : 0 ≤ w) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar)
      (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    let K := Icc (-vStar) uTop ×ˢ Icc 0 w
    let A := ΩBg (-vStar,0)
    let Cb := BpChainB.Cb p (-Λ) vStar A
    let C := Real.exp 2*Cb
    let s := barS Λ r0 vStar D₀ Ω0 r0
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
    ∀ (hKP : K ⊆ P) (hKD : K ⊆ DB),
    ∀ (hBootstrap : ∀ q ∈ K,
      0 < partialV DB rB q ∧
      partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
      |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1)),
    ∀ (BP_PERT_b : ∀ q ∈ K,
      BpChainB.errorIntegral (-Λ) (-vStar) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
        ΩB rB (barPull r0 vStar φ) q ≤ Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(2*p+3/2 : ℝ) ∧
      Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(2*p+3/2 : ℝ) ≤ Cb*lam^2*q.2^(2*p+3/2 : ℝ)),
    (∀ Q : Set (ℝ × ℝ), Q ⊆ E0 → Q ⊆ DB → UniqueDiffOn ℝ Q →
      ∀ q ∈ K ∩ Q, partialU Q (fun q => θL q-θ0 q) q =
        ((-Λ)/2)*rB q*γL q*(θL q-θ0 q)+
          BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
            ΩB rB (barPull r0 vStar φ) q) ∧
    ∀ q ∈ K,
      θL q-θ0 q = Real.exp (bL q)*(lam*q.2^p+
        ∫ t in (-vStar)..q.1,
          BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
            ΩB rB (barPull r0 vStar φ) (t,q.2)*Real.exp (-bL (t,q.2))) ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)-Real.exp (bL (q.1,t))*(θL (-vStar,t)-θ0 (-vStar,t))|^2) ≤
        C*lam^2*q.2^(2*p+3/2 : ℝ)*Real.exp (2*b q.1) ∧
      C*lam^2*q.2^(2*p+3/2 : ℝ)*Real.exp (2*b q.1) ≤
        lam^2*q.2^(2*p+4/3 : ℝ)*Real.exp (2*b q.1) ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤
        10*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := by
  dsimp only
  intro BP_BG hKP hKD hBootstrap BP_PERT_b
  have hred := bpRed_background (pExp := p) hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have hbs := bpBs_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  exact bpPert_improveA3_assembled_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma uTop w huTop hw hred hbs BP_BG hKP hKD hBootstrap BP_PERT_b

end CriticalCollapse.BpChainC.General
