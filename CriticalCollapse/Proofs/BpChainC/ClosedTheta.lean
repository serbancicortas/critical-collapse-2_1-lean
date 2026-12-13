module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.BpChainC.ErrorActual
public import CriticalCollapse.Proofs.BpChainC.LocalSource
public import CriticalCollapse.Proofs.BpChainC.BackgroundTheta

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-PERT#improve-A3: the complete source conclusion under the approved
abstract background. The full error estimate and local-order predecessor
are constructed internally; all source constants retain their scope. -/
theorem bpPert_improveA3_closed {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    ∀ (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)

    (uTop w : ℝ) (huTop : uTop ∈ Ico (-vStar) 0) (hw : 0 ≤ w),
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
    let K := Icc (-vStar) uTop ×ˢ Icc 0 w
    let A := ΩBg (-vStar,0)
    let Cb := BpChainB.Cb p (-Λ) vStar A
    let C := Real.exp 2*Cb
    ∀ (hKP : K ⊆ P) (hKD : K ⊆ DB),
    ∀ (hBootstrap : ∀ q ∈ K,
      0 < partialV DB rB q ∧
      partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
      |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1)),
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
  obtain ⟨vGamma,hvGamma,hbg⟩ := bpBg_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  refine ⟨vGamma,hvGamma,?_⟩
  intro lam _hlam D Ω2 r φ hm uTop w huTop hw
  dsimp only
  intro hKP hKD hBootstrap
  apply bpPert_improveA3_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm
    vGamma hvGamma uTop w huTop hw hbg hKP hKD hBootstrap
  exact bpPertB_error_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
    lam _hlam hm vGamma hvGamma uTop w huTop hw hbg hKP hKD hBootstrap

end CriticalCollapse.BpChainC.General
