module

public import CriticalCollapse.Proofs.BpChainC.GeneralGeometrySource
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

/-- Graph node BP-PERT, every p>=2.
The full open/closed/existence predecessor and full BP-PERT-b error
conclusion are explicit inputs. All geometry and A3 improvements are proved
internally, with the source cutoffs and with zero-height points included. -/
theorem bpPert_source_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    ∀ (BP_PERT_openness_closedness_existence : ∀ z ∈ P,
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
        100*lam^2*z.2^(2*p+1)*Real.exp (2*b z.1)),
    P ⊆ DB ∧ ∀ q ∈ P,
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
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q := by
  dsimp only
  intro BP_RED BP_BS BP_BG BP_PERT_b BP_PERT_openness_closedness_existence
  let E0 := barD r0 vStar D₀
  let DB := barD r0 vStar D
  let rBg := barPull r0 vStar r0
  let rB := barPull r0 vStar r
  let ΩBg := barO r0 vStar Ω0
  let ΩB := barO r0 vStar Ω2
  let γ0 := barG r0 vStar D₀ Ω0 r0
  let γL := barG r0 vStar D Ω2 r
  let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
  let θL := barTheta r0 vStar D r φ
  let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
  let bL := barB Λ r0 vStar D Ω2 r
  let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
  let vp := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
  let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime vp
  let s := barS Λ r0 vStar D₀ Ω0 r0
  have hA : 0 < ΩBg (-vStar,0) :=
    (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.2).2.2
  have heps : 0 < epsPrime := by
    have hh : 0 < sourceEps5 Λ vStar r0 Ω0 := by
      dsimp only [sourceEps5,BpChainB.backgroundEps5]
      exact lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by positivity [neg_pos.mpr hΛ]))
    exact lt_min zero_lt_one hh
  have hPeq : P = BpChainB.perturbationRegion p (-vStar) lam epsPrime vp b (fun u => γ0 (u,0)) s := by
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
      BP_BS.2.2.2.2.2.2.2.1 hanti BP_BS.2.2.2.2.2.2.1 heps.le hq htu htu' htv htv'
  have hpoint := fun z hz => (BP_PERT_openness_closedness_existence z hz).2.2.2.2
  refine ⟨fun z hz => (hpoint z hz).1,?_⟩
  intro q hq
  let K := Icc (-vStar) q.1 ×ˢ Icc 0 q.2
  have hself : q ∈ K := ⟨⟨hq.1.1,le_rfl⟩,hq.2.1,le_rfl⟩
  have hKP : K ⊆ P := fun z hz => hpast q hq z hz.1.1 hz.1.2 hz.2.1 hz.2.2
  have hKD : K ⊆ DB := fun z hz => (hpoint z (hKP hz)).1
  have hBoot := fun z hz => (hpoint z (hKP hz)).2
  have hGeo := bpPert_improveA0A2A1_source_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma q.1 q.2 hq.1 hq.2.1 BP_RED BP_BS BP_BG hKP hKD hBoot
  have hErr := BP_PERT_b q.1 q.2 hq.1 hq.2.1 hKP hKD hBoot
    (fun z hz => ⟨(hGeo z hz).2.1.2,(hGeo z hz).2.2.1.2⟩)
  have hTheta := bpPert_improveA3_source_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    vGamma hvGamma q.1 q.2 hq.1 hq.2.1 BP_RED BP_BG hKP hKD hGeo hErr
  have hG := hGeo q hself
  have hT := hTheta.2 q hself
  have hB := hBoot q hself
  exact ⟨hB.1,⟨hB.2.1,hG.2.2.2.2.2.1.trans hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1⟩,
    hB.2.2.1,hB.2.2.2,hT.2.1.trans hT.2.2.1,hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.2.2.2.2.2.2.1⟩

end CriticalCollapse.BpChainC.General
