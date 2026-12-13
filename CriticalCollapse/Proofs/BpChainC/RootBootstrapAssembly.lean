module

public import CriticalCollapse.Proofs.BpChainC.PerturbationComplete
public import CriticalCollapse.Proofs.BpChainC.RootEnergyAssembly

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Geom Bpx292 Model2

/-- Graph node BP-ROOT, approved abstract-background formulation.
All owned bootstrap, curve, theta/eta, choice, criterion and boundary steps
are internal. Remaining inputs are the complete BP-BG, BP-PERT-b and
BP-PERT-LOC source conclusions, universally quantified after the fixed
background cutoffs and before the positive family member is selected. -/
theorem bpRoot_bootstrap_of_inputs (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (vGamma : ℝ) (hvGamma : 0 < vGamma) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0Prime Λ rIn vStar r0 Ω0 vGamma
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let b := fun u => bBg (u,0)
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ rIn vStar r0 Ω0 vGamma)
      (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    let P := fun lam => perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    let A := ΩBg (-vStar,0)
    let Cb := BpChainB.Cb 5 (-Λ) vStar A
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
    ∀ (BP_PERT_b : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ → ∀ uTop w, uTop ∈ Ico (-vStar) 0 → 0 ≤ w →
      ∀ (hKP : K uTop w ⊆ (P lam)) (hKD : K uTop w ⊆ (barD r0 vStar D)),
    ∀ (hBootstrap : ∀ q ∈ K uTop w,
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ 10*Real.exp (-b q.1) ∧
      |(barG r0 vStar D Ω2 r) q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^11*Real.exp (2*b q.1)),
      ∀ (hGammaDu : ∀ q ∈ K uTop w, (barG r0 vStar D Ω2 r) q ≤ 2*γ0 (q.1,0) ∧ |partialU (barD r0 vStar D) (barPull r0 vStar r) q| ≤ 1),
      ∀ q ∈ K uTop w,
        BpChainB.errorIntegral (-Λ) (-vStar) E0 (barD r0 vStar D) ΩBg rBg (barPull r0 vStar φ0Dev)
          (barO r0 vStar Ω2) (barPull r0 vStar r) (barPull r0 vStar φ) q ≤ Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ∧
        Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ≤ Cb*lam^2*q.2^(10+3/2 : ℝ)),
    ∀ (BP_PERT_LOC : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ → ∀ uTop ∈ Ico (-vStar) 0,
      ∃ sigma ∈ Ioc (0 : ℝ) (2*rIn-vStar), ∃ CK : ℝ,
        K uTop sigma ⊆ (barD r0 vStar D) ∧
        (∀ q ∈ K uTop sigma, 0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧ 0 < partialV E0 rBg q) ∧
        (∀ q ∈ K uTop sigma,
          |(barPull r0 vStar r) q-rBg q|+|(barG r0 vStar D Ω2 r) q-γ0 q|+|partialU (barD r0 vStar D) (barPull r0 vStar r) q-partialU E0 rBg q|+
            |Real.sqrt ((barPull r0 vStar r) q)*partialU (barD r0 vStar D) (barPull r0 vStar φ) q-
              Real.sqrt (rBg q)*partialU E0 (barPull r0 vStar φ0Dev) q| ≤ CK*|lam| * q.2^6 ∧
          |(barTheta r0 vStar D r φ) q-θ0 q|+|partialV (barD r0 vStar D) (barPull r0 vStar r) q-partialV E0 rBg q| ≤ CK*|lam| * q.2^5 ∧
          |(barTheta r0 vStar D r φ) q-θ0 q-Real.exp ((barB Λ r0 vStar D Ω2 r) q)*(lam*q.2^5)| ≤ CK*|lam| * q.2^6 ∧
          ∃ omega : ℝ,
            (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) =
              lam^2*Real.exp (2*b q.1)*q.2^11*((1/11 : ℝ)+omega) ∧ |omega| ≤ CK*q.2) ∧
        ∃ sigmaPrime ∈ Ioc (0 : ℝ) sigma,
          K uTop sigmaPrime ⊆ (barD r0 vStar D) ∧ ∀ q ∈ K uTop sigmaPrime,
            0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧ partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ Real.exp (-b q.1) ∧
            |(barG r0 vStar D Ω2 r) q-γ0 (q.1,0)| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
            (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) ≤ 10*lam^2*q.2^11*Real.exp (2*b q.1)),
    let T := domainOfDependence rIn
    let ρStar := vStar / 2
    let χ : ℝ → ℝ := fun r =>
      if ρStar ≤ r then
        (2 : ℝ) ^ 5 * ∫ s in ρStar..r, (s - ρStar) ^ 5 / Real.sqrt s
      else 0
    let φLam : ℝ → ℝ → ℝ := fun lam r => φ₀ r + lam * χ r
    let isFirstSingularPoint (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
      x ∈ T \ D ∧ {y ∈ T | y.1 ≤ x.1 ∧ y.2 ≤ x.2} \ {x} ⊆ D
    ∀ lam : ℝ, 0 < lam →
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φLam lam) D' Ω2' r' φ' →
          D' = D ∧ Set.EqOn Ω2' Ω2 D ∧ Set.EqOn r' r D ∧ Set.EqOn φ' φ D) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ →
          HasTrappedCircle D r ∧
          (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} ∧
          FormsSingularity rIn D ∧
          centerEndpoint D = {(vStar, vStar)} ∧
          isFirstSingularPoint D (vStar, vStar) ∧
          centralSingularBoundary D = ∅ ∧
          (singularBoundary rIn D).Nonempty := by
  dsimp only
  intro BP_BG BP_PERT_b BP_PERT_LOC
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hD₀Max
  have hcone0 := Bpx292.bpCone_reduced hΛ hvStar hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass 0 hm00
  have hbs := BpChainA.bpBs_of_inputs hΛ hvStar hD₀Max.1 hD₀Dom
    (maximal_background_unique hD₀Max) hD₀Notrap hcone0
  have hpert (lam : ℝ) (hlam : lam ≠ 0) (D : Set (ℝ × ℝ))
      (Ω2 r φ : ℝ × ℝ → ℝ) (hm : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) :=
    bpPert_assembled_of_inputs hΛ hvStar hD₀Max hD₀Dom lam hlam hm vGamma hvGamma
      (Bpx292.bpRed_background hΛ hvStar ⟨hD₀Dom,hD₀Max⟩ hD₀Blowup lam hm)
      hbs BP_BG (BP_PERT_b lam hlam D Ω2 r φ hm) (BP_PERT_LOC lam hlam D Ω2 r φ hm)
  exact bpRoot_energy_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev
    hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass vGamma hvGamma BP_BG hpert

/-- Graph node BP-ROOT#apply-B0E, approved abstract-background formulation.
All owned bootstrap, curve, theta/eta, choice, criterion and boundary steps
are internal. Remaining inputs are the complete BP-BG, BP-PERT-b and
BP-PERT-LOC source conclusions, universally quantified after the fixed
background cutoffs and before the positive family member is selected. -/
theorem bpRoot_applyB0E_bootstrap_of_inputs (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (vGamma : ℝ) (hvGamma : 0 < vGamma) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0Prime Λ rIn vStar r0 Ω0 vGamma
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let b := fun u => bBg (u,0)
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ rIn vStar r0 Ω0 vGamma)
      (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    let P := fun lam => perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    let A := ΩBg (-vStar,0)
    let Cb := BpChainB.Cb 5 (-Λ) vStar A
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
    ∀ (BP_PERT_b : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ → ∀ uTop w, uTop ∈ Ico (-vStar) 0 → 0 ≤ w →
      ∀ (hKP : K uTop w ⊆ (P lam)) (hKD : K uTop w ⊆ (barD r0 vStar D)),
    ∀ (hBootstrap : ∀ q ∈ K uTop w,
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ 10*Real.exp (-b q.1) ∧
      |(barG r0 vStar D Ω2 r) q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^11*Real.exp (2*b q.1)),
      ∀ (hGammaDu : ∀ q ∈ K uTop w, (barG r0 vStar D Ω2 r) q ≤ 2*γ0 (q.1,0) ∧ |partialU (barD r0 vStar D) (barPull r0 vStar r) q| ≤ 1),
      ∀ q ∈ K uTop w,
        BpChainB.errorIntegral (-Λ) (-vStar) E0 (barD r0 vStar D) ΩBg rBg (barPull r0 vStar φ0Dev)
          (barO r0 vStar Ω2) (barPull r0 vStar r) (barPull r0 vStar φ) q ≤ Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ∧
        Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ≤ Cb*lam^2*q.2^(10+3/2 : ℝ)),
    ∀ (BP_PERT_LOC : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ → ∀ uTop ∈ Ico (-vStar) 0,
      ∃ sigma ∈ Ioc (0 : ℝ) (2*rIn-vStar), ∃ CK : ℝ,
        K uTop sigma ⊆ (barD r0 vStar D) ∧
        (∀ q ∈ K uTop sigma, 0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧ 0 < partialV E0 rBg q) ∧
        (∀ q ∈ K uTop sigma,
          |(barPull r0 vStar r) q-rBg q|+|(barG r0 vStar D Ω2 r) q-γ0 q|+|partialU (barD r0 vStar D) (barPull r0 vStar r) q-partialU E0 rBg q|+
            |Real.sqrt ((barPull r0 vStar r) q)*partialU (barD r0 vStar D) (barPull r0 vStar φ) q-
              Real.sqrt (rBg q)*partialU E0 (barPull r0 vStar φ0Dev) q| ≤ CK*|lam| * q.2^6 ∧
          |(barTheta r0 vStar D r φ) q-θ0 q|+|partialV (barD r0 vStar D) (barPull r0 vStar r) q-partialV E0 rBg q| ≤ CK*|lam| * q.2^5 ∧
          |(barTheta r0 vStar D r φ) q-θ0 q-Real.exp ((barB Λ r0 vStar D Ω2 r) q)*(lam*q.2^5)| ≤ CK*|lam| * q.2^6 ∧
          ∃ omega : ℝ,
            (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) =
              lam^2*Real.exp (2*b q.1)*q.2^11*((1/11 : ℝ)+omega) ∧ |omega| ≤ CK*q.2) ∧
        ∃ sigmaPrime ∈ Ioc (0 : ℝ) sigma,
          K uTop sigmaPrime ⊆ (barD r0 vStar D) ∧ ∀ q ∈ K uTop sigmaPrime,
            0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧ partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ Real.exp (-b q.1) ∧
            |(barG r0 vStar D Ω2 r) q-γ0 (q.1,0)| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
            (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) ≤ 10*lam^2*q.2^11*Real.exp (2*b q.1)),
    ∀ lam : ℝ, 0 < lam → ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
      centralSingularBoundary D = ∅ ∧
      (∀ p ∈ D, p.1 < vStar) ∧
      Tendsto (fun u => r (u,vStar)) (𝓝[<] vStar) (𝓝 0) ∧
      (∀ p ∈ D, p.2 ≤ vStar → 0 < partialV D r p) ∧
      (vStar,vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  dsimp only
  intro BP_BG BP_PERT_b BP_PERT_LOC
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hD₀Max
  have hcone0 := Bpx292.bpCone_reduced hΛ hvStar hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass 0 hm00
  have hbs := BpChainA.bpBs_of_inputs hΛ hvStar hD₀Max.1 hD₀Dom
    (maximal_background_unique hD₀Max) hD₀Notrap hcone0
  have hpert (lam : ℝ) (hlam : lam ≠ 0) (D : Set (ℝ × ℝ))
      (Ω2 r φ : ℝ × ℝ → ℝ) (hm : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) :=
    bpPert_assembled_of_inputs hΛ hvStar hD₀Max hD₀Dom lam hlam hm vGamma hvGamma
      (Bpx292.bpRed_background hΛ hvStar ⟨hD₀Dom,hD₀Max⟩ hD₀Blowup lam hm)
      hbs BP_BG (BP_PERT_b lam hlam D Ω2 r φ hm) (BP_PERT_LOC lam hlam D Ω2 r φ hm)
  exact bpRoot_applyB0E_energy_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev
    hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass vGamma hvGamma BP_BG hpert

/-- Graph node SPB-PRED, approved abstract-background formulation.
All owned bootstrap, curve, theta/eta, choice, criterion and boundary steps
are internal. Remaining inputs are the complete BP-BG, BP-PERT-b and
BP-PERT-LOC source conclusions, universally quantified after the fixed
background cutoffs and before the positive family member is selected. -/
theorem spbPred_bootstrap_of_inputs (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (vGamma : ℝ) (hvGamma : 0 < vGamma) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0Prime Λ rIn vStar r0 Ω0 vGamma
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let b := fun u => bBg (u,0)
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ rIn vStar r0 Ω0 vGamma)
      (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    let P := fun lam => perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    let A := ΩBg (-vStar,0)
    let Cb := BpChainB.Cb 5 (-Λ) vStar A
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
    ∀ (BP_PERT_b : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ → ∀ uTop w, uTop ∈ Ico (-vStar) 0 → 0 ≤ w →
      ∀ (hKP : K uTop w ⊆ (P lam)) (hKD : K uTop w ⊆ (barD r0 vStar D)),
    ∀ (hBootstrap : ∀ q ∈ K uTop w,
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ 10*Real.exp (-b q.1) ∧
      |(barG r0 vStar D Ω2 r) q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^11*Real.exp (2*b q.1)),
      ∀ (hGammaDu : ∀ q ∈ K uTop w, (barG r0 vStar D Ω2 r) q ≤ 2*γ0 (q.1,0) ∧ |partialU (barD r0 vStar D) (barPull r0 vStar r) q| ≤ 1),
      ∀ q ∈ K uTop w,
        BpChainB.errorIntegral (-Λ) (-vStar) E0 (barD r0 vStar D) ΩBg rBg (barPull r0 vStar φ0Dev)
          (barO r0 vStar Ω2) (barPull r0 vStar r) (barPull r0 vStar φ) q ≤ Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ∧
        Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ≤ Cb*lam^2*q.2^(10+3/2 : ℝ)),
    ∀ (BP_PERT_LOC : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ → ∀ uTop ∈ Ico (-vStar) 0,
      ∃ sigma ∈ Ioc (0 : ℝ) (2*rIn-vStar), ∃ CK : ℝ,
        K uTop sigma ⊆ (barD r0 vStar D) ∧
        (∀ q ∈ K uTop sigma, 0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧ 0 < partialV E0 rBg q) ∧
        (∀ q ∈ K uTop sigma,
          |(barPull r0 vStar r) q-rBg q|+|(barG r0 vStar D Ω2 r) q-γ0 q|+|partialU (barD r0 vStar D) (barPull r0 vStar r) q-partialU E0 rBg q|+
            |Real.sqrt ((barPull r0 vStar r) q)*partialU (barD r0 vStar D) (barPull r0 vStar φ) q-
              Real.sqrt (rBg q)*partialU E0 (barPull r0 vStar φ0Dev) q| ≤ CK*|lam| * q.2^6 ∧
          |(barTheta r0 vStar D r φ) q-θ0 q|+|partialV (barD r0 vStar D) (barPull r0 vStar r) q-partialV E0 rBg q| ≤ CK*|lam| * q.2^5 ∧
          |(barTheta r0 vStar D r φ) q-θ0 q-Real.exp ((barB Λ r0 vStar D Ω2 r) q)*(lam*q.2^5)| ≤ CK*|lam| * q.2^6 ∧
          ∃ omega : ℝ,
            (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) =
              lam^2*Real.exp (2*b q.1)*q.2^11*((1/11 : ℝ)+omega) ∧ |omega| ≤ CK*q.2) ∧
        ∃ sigmaPrime ∈ Ioc (0 : ℝ) sigma,
          K uTop sigmaPrime ⊆ (barD r0 vStar D) ∧ ∀ q ∈ K uTop sigmaPrime,
            0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧ partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ Real.exp (-b q.1) ∧
            |(barG r0 vStar D Ω2 r) q-γ0 (q.1,0)| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
            (∫ t in (0 : ℝ)..q.2, |(barTheta r0 vStar D r φ) (q.1,t)-θ0 (q.1,t)|^2) ≤ 10*lam^2*q.2^11*Real.exp (2*b q.1)),
    ∀ lam : ℝ, 0 < lam → ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
      HasSpacelikeOnlySingularity rIn D r := by
  dsimp only
  intro BP_BG BP_PERT_b BP_PERT_LOC
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hD₀Max
  have hcone0 := Bpx292.bpCone_reduced hΛ hvStar hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass 0 hm00
  have hbs := BpChainA.bpBs_of_inputs hΛ hvStar hD₀Max.1 hD₀Dom
    (maximal_background_unique hD₀Max) hD₀Notrap hcone0
  have hpert (lam : ℝ) (hlam : lam ≠ 0) (D : Set (ℝ × ℝ))
      (Ω2 r φ : ℝ × ℝ → ℝ) (hm : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) :=
    bpPert_assembled_of_inputs hΛ hvStar hD₀Max hD₀Dom lam hlam hm vGamma hvGamma
      (Bpx292.bpRed_background hΛ hvStar ⟨hD₀Dom,hD₀Max⟩ hD₀Blowup lam hm)
      hbs BP_BG (BP_PERT_b lam hlam D Ω2 r φ hm) (BP_PERT_LOC lam hlam D Ω2 r φ hm)
  exact spbPred_energy_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev
    hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass vGamma hvGamma BP_BG hpert

end CriticalCollapse.BpChainC
