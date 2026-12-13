module

public import CriticalCollapse.Proofs.BpChainB.BackgroundSource
public import CriticalCollapse.Proofs.BpChainB.LandedLocal

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PERT-LOC,: positive source
rectangle, all four local estimates and the full shorter-rectangle bootstrap
consequences. All predecessor conclusions are instantiated internally. -/
theorem bpPertLoc_source {p : ℕ} (hp : 2 ≤ p) {Λ R vStar lam : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hNotrap : ∀ q ∈ D0, 0 < partialV D0 r0 q)
    (hBlowup : Tendsto (fun t => phi0 (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ D0 O0 r0 (t,vStar))
      (𝓝[<] vStar) (𝓝 1))
    (hm : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p datum vStar lam) D O r phi)
    {uTop : ℝ} (huTop : uTop ∈ Ico (-vStar) 0) (hlam : lam ≠ 0) :
    let E := barD r0 vStar D0
    let F := barD r0 vStar (D ∩ {q | q.1 < vStar})
    let Ob := barO r0 vStar O0
    let Ol := barO r0 vStar O
    let rb := barPull r0 vStar r0
    let rl := barPull r0 vStar r
    let pb := barPull r0 vStar phi0
    let pl := barPull r0 vStar phi
    let g0 := renormLapse E Ob rb
    let gl := renormLapse F Ol rl
    let theta0 := renormDvPhi E rb pb
    let thetal := renormDvPhi F rl pl
    let bl := coneB (-Λ) (-vStar) F Ol rl
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E Ob rb (u,0)
    let s := coneS (-Λ) (-vStar) E Ob rb
    ∃ sigma ∈ Ioc 0 (2*R-vStar), ∃ C : ℝ, 0 < C ∧ ∃ omega : ℝ × ℝ → ℝ,
      Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ F ∧
      (∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma, 0 < partialV F rl q ∧ 0 < partialV E rb q) ∧
      (∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
        |rl q-rb q|+|gl q-g0 q|+|partialU F rl q-partialU E rb q|+
          |Real.sqrt (rl q)*partialU F pl q-Real.sqrt (rb q)*partialU E pb q| ≤ C*|lam| *q.2^(p+1) ∧
        |thetal q-theta0 q|+|partialV F rl q-partialV E rb q| ≤ C*|lam| *q.2^p ∧
        |thetal q-theta0 q-Real.exp (bl q)*lam*q.2^p| ≤ C*|lam| *q.2^(p+1) ∧
        (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) =
          lam^2*Real.exp (2*b q.1)*q.2^(2*p+1)*(1/((2*p+1 : ℕ) : ℝ)+omega q) ∧ |omega q| ≤ C*q.2) ∧
      ∃ delta ∈ Ioc 0 sigma, ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 delta,
        0 < partialV F rl q ∧ partialV F rl q ≤ Real.exp (-b q.1) ∧
        |gl q-gamma q.1| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| *(gamma q.1)^2 ∧
        (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
          10*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := by
  have hbs := bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  have hE := background_bar_domain hΛ hvStar hm0.1 hD0
  rw [← hE] at hbs
  exact bpPertLoc_landed_of_inputs hp hΛ hvStar hm0 hD0 hm huTop hlam hbs

end CriticalCollapse.BpChainB
