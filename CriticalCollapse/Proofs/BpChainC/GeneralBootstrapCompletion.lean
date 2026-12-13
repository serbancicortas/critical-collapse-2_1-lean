module

public import CriticalCollapse.Proofs.BpChainC.GeneralBootstrapOpenness
public import CriticalCollapse.Proofs.BpChainC.GeneralBootstrapClosedness
public import CriticalCollapse.Proofs.BpChainC.BootstrapTopology
public import CriticalCollapse.Proofs.BpChainC.GeneralThetaSource
public import CriticalCollapse.Proofs.BpChainC.BootstrapSet
public import CriticalCollapse.Proofs.BpChainC.BootstrapGeometry
public import CriticalCollapse.Proofs.BpChainC.BarDomain
public import CriticalCollapse.Proofs.BpChainB.InitialCone
public import CriticalCollapse.Proofs.BpChainC.ThetaTransport
public import CriticalCollapse.Proofs.BpChainC.GeneralThetaLower
public import CriticalCollapse.Proofs.BpChainC.GeneralTransport
public import CriticalCollapse.Proofs.BpChainC.ModelCurve

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-PERT#openness-closedness-existence (L.641-654),
actual source W, every p>=2. Openness, limiting-height PDE existence, closedness,
W equality and all target bounds are assembled. The full BP-PERT-LOC
conclusion supplies the start only at positive target heights; the zero-height
case uses the actual local cone rectangle and never asserts W nonempty. -/
theorem bpPert_bootstrap_completion_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)
    (vGamma : ℝ) (hvGamma : 0 < vGamma) :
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
    let A := ΩBg (-vStar,0)
    let s := barS Λ r0 vStar D₀ Ω0 r0
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    let Cb := BpChainB.Cb p (-Λ) vStar A
    let W := fun z : ℝ × ℝ => bootstrapHeights p (-Λ) (-vStar) z.1 z.2 lam
      E0 DB ΩBg rBg (barPull r0 vStar φ0Dev) ΩB rB (barPull r0 vStar φ)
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
    ∀ z ∈ P,
      IsOpen {h : Ioc (0 : ℝ) z.2 | h.1 ∈ W z} ∧
      IsClosed {h : Ioc (0 : ℝ) z.2 | h.1 ∈ W z} ∧
      (∀ heights : ℕ → ℝ, Monotone heights → (∀ n, heights n ∈ W z) →
        ∀ w ∈ Ioc (0 : ℝ) z.2, Tendsto heights atTop (𝓝 w) →
          Icc (-vStar) z.1 ×ˢ Icc 0 w ⊆ DB) ∧
      W z = Ioc (0 : ℝ) z.2 ∧
      z ∈ DB ∧ 0 < partialV DB rB z ∧
      partialV DB rB z ≤ 10*Real.exp (-b z.1) ∧
      |γL z-γ0 (z.1,0)| ≤ 100*Real.exp (-b z.1)*z.2^(1/4 : ℝ)*|z.1| * (γ0 (z.1,0))^2 ∧
      (∫ t in (0 : ℝ)..z.2, |θL (z.1,t)-θ0 (z.1,t)|^2) ≤
        100*lam^2*z.2^(2*p+1)*Real.exp (2*b z.1) := by
  dsimp only
  intro BP_RED BP_BS BP_BG BP_PERT_b BP_PERT_LOC
  have hOpen := bpPert_bootstrap_isOpen_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma BP_RED BP_BS BP_BG BP_PERT_b
  have hClosed := bpPert_bootstrap_isClosed_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma BP_RED BP_BS BP_BG
  intro z hz
  let Wz := bootstrapHeights p (-Λ) (-vStar) z.1 z.2 lam
    (barD r0 vStar D₀) (barD r0 vStar D)
    (barO r0 vStar Ω0) (barPull r0 vStar r0) (barPull r0 vStar φ0Dev)
    (barO r0 vStar Ω2) (barPull r0 vStar r) (barPull r0 vStar φ)
  obtain ⟨sigma,hsigma,CK,hKD,hreg,hbounds,sigmaPrime,hsigmaPrime,hKPrime,himp⟩ := BP_PERT_LOC z.1 hz.1
  have hWeak : ∀ q ∈ Icc (-vStar) z.1 ×ˢ Icc 0 sigmaPrime,
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) q ≤ 10*Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (q.1,0)) ∧
      |barG r0 vStar D Ω2 r q-barG r0 vStar D₀ Ω0 r0 (q.1,0)| ≤
        100*Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (q.1,0))*q.2^(1/4 : ℝ)*|q.1| * (barG r0 vStar D₀ Ω0 r0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |barTheta r0 vStar D r φ (q.1,t)-barTheta r0 vStar D₀ r0 φ0Dev (q.1,t)|^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*barB Λ r0 vStar D₀ Ω0 r0 (q.1,0)) := by
    intro q hq
    have hh := himp q hq
    have hposG : 0 ≤ Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (q.1,0))*q.2^(1/4 : ℝ)*|q.1| *
        (barG r0 vStar D₀ Ω0 r0 (q.1,0))^2 := by positivity [hq.2.1]
    have hposE : 0 ≤ lam^2*q.2^(2*p+1)*Real.exp (2*barB Λ r0 vStar D₀ Ω0 r0 (q.1,0)) := by positivity [hq.2.1]
    exact ⟨hh.1,by linarith [hh.2.1,Real.exp_pos (-barB Λ r0 vStar D₀ Ω0 r0 (q.1,0))],
      by nlinarith only [hh.2.2.1,hposG],by nlinarith only [hh.2.2.2,hposE]⟩
  have hsub : Wz ⊆ Ioc (0 : ℝ) z.2 := fun _ hw => hw.1
  have hEq : Wz = Ioc (0 : ℝ) z.2 := by
    by_cases hzpos : 0 < z.2
    · have hmin : min sigmaPrime z.2 ∈ Wz := by
        refine ⟨⟨lt_min hsigmaPrime.1 hzpos,min_le_right _ _⟩,?_,?_⟩
        · exact fun q hq => hKPrime ⟨hq.1,hq.2.1,hq.2.2.trans (min_le_left _ _)⟩
        · exact fun q hq => hWeak q ⟨hq.1,hq.2.1,hq.2.2.trans (min_le_left _ _)⟩
      exact bpPert_height_eq hsub ⟨_,hmin⟩ (hOpen z hz) (hClosed z hz).2
    · apply subset_antisymm hsub
      intro v hv
      exfalso
      linarith [hv.1,hv.2]
  have hPoint : z ∈ barD r0 vStar D ∧
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) z ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) z ≤ 10*Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (z.1,0)) ∧
      |barG r0 vStar D Ω2 r z-barG r0 vStar D₀ Ω0 r0 (z.1,0)| ≤
        100*Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (z.1,0))*z.2^(1/4 : ℝ)*|z.1| * (barG r0 vStar D₀ Ω0 r0 (z.1,0))^2 ∧
      (∫ t in (0 : ℝ)..z.2, |barTheta r0 vStar D r φ (z.1,t)-barTheta r0 vStar D₀ r0 φ0Dev (z.1,t)|^2) ≤
        100*lam^2*z.2^(2*p+1)*Real.exp (2*barB Λ r0 vStar D₀ Ω0 r0 (z.1,0)) := by
    by_cases hzpos : 0 < z.2
    · have hm : z.2 ∈ Wz := by rw [hEq]; exact ⟨hzpos,le_rfl⟩
      have hself : z ∈ Icc (-vStar) z.1 ×ˢ Icc 0 z.2 := ⟨⟨hz.1.1,le_rfl⟩,hz.2.1,le_rfl⟩
      exact ⟨hm.2.1 hself,hm.2.2 z hself⟩
    · have hz0 : z.2=0 := le_antisymm (not_lt.mp hzpos) hz.2.1
      have hself : z ∈ Icc (-vStar) z.1 ×ˢ Icc 0 sigmaPrime :=
        ⟨⟨hz.1.1,le_rfl⟩,hz.2.1,by rw [hz0]; exact hsigmaPrime.1.le⟩
      exact ⟨hKPrime hself,hWeak z hself⟩
  refine ⟨hOpen z hz,(hClosed z hz).2,?_,hEq,hPoint⟩
  intro heights _hMono hHeights w hw hTendsto
  apply ((hClosed z hz).1 w hw ?_).1
  intro t ht
  obtain ⟨n,hn⟩ := (hTendsto.eventually (Ioi_mem_nhds ht.2)).exists
  exact ⟨heights n,hHeights n,hn⟩

end CriticalCollapse.BpChainC.General
