module

public import CriticalCollapse.Proofs.BpChainC.GeneralGeometrySource
public import CriticalCollapse.Proofs.BpChainC.BootstrapContinuity
public import CriticalCollapse.Proofs.BpChainC.BarCollar
public import CriticalCollapse.Proofs.BpChainC.BootstrapExistence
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

/-- BP-PERT#openness-closedness-existence,
actual source W, every p>=2. The limiting rectangle exists by BP-FSP/GT-24 and
the uniform positive radius; all actual bootstrap bounds pass by continuity. -/
theorem bpPert_bootstrap_isClosed_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    ∀ z ∈ P,
      (∀ w ∈ Ioc (0 : ℝ) z.2, (∀ t ∈ Ico (0 : ℝ) w, ∃ v ∈ W z, t < v) →
        Icc (-vStar) z.1 ×ˢ Icc 0 w ⊆ DB ∧ w ∈ W z) ∧
      IsClosed {h : Ioc (0 : ℝ) z.2 | h.1 ∈ W z} := by
  dsimp only
  intro BP_RED BP_BS BP_BG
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
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have hd0 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hd0.symm ▸ hm0
  have hcov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.1
  have hs0 : IsDoubleNullSolution 2 (-(-Λ)) E0 ΩBg rBg (barPull r0 vStar φ0Dev) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov0.1
  have hsL : IsDoubleNullSolution 2 (-(-Λ)) DB ΩB rB (barPull r0 vStar φ) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov.1
  have hEeq := bar_background_domain hΛ hvStar hm0 hD₀Dom
  have hvp : vp ≤ sourceV0 Λ R vStar r0 Ω0 vGamma := min_le_left _ _
  have hv0v1 : sourceV0 Λ R vStar r0 Ω0 vGamma ≤ 2*R-vStar :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hreg0 : ∀ q ∈ E0, 0 < partialV E0 rBg q := by
    intro q hq
    rw [BP_BS.2.2.1 q hq]
    positivity
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  intro z hz
  have hlimit : ∀ w ∈ Ioc (0 : ℝ) z.2,
      (∀ t ∈ Ico (0 : ℝ) w, ∃ v ∈ bootstrapHeights p (-Λ) (-vStar) z.1 z.2 lam
        E0 DB ΩBg rBg (barPull r0 vStar φ0Dev) ΩB rB (barPull r0 vStar φ), t < v) →
      Icc (-vStar) z.1 ×ˢ Icc 0 w ⊆ DB ∧
        w ∈ bootstrapHeights p (-Λ) (-vStar) z.1 z.2 lam
          E0 DB ΩBg rBg (barPull r0 vStar φ0Dev) ΩB rB (barPull r0 vStar φ) := by
    intro w hw happrox
    have hOld : ∀ q ∈ Icc (-vStar) z.1 ×ˢ Ico (0 : ℝ) w,
        q ∈ DB ∧ |z.1|/2 ≤ rB q ∧ Real.exp (-b q.1)/6 ≤ partialV DB rB q ∧
        0 < partialV DB rB q ∧ partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
        |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
        (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤ 100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := by
      intro q hq
      obtain ⟨v,hv,hqv⟩ := happrox q.2 hq.2
      have hW : v ∈ Ioc (0 : ℝ) z.2 ∧ Icc (-vStar) z.1 ×ˢ Icc 0 v ⊆ DB ∧
          ∀ q ∈ Icc (-vStar) z.1 ×ˢ Icc 0 v,
            0 < partialV DB rB q ∧ partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
            |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
            (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤ 100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := hv
      have hKP : Icc (-vStar) z.1 ×ˢ Icc 0 v ⊆ P := fun q hq =>
        hpast z hz q hq.1.1 hq.1.2 hq.2.1 (hq.2.2.trans hW.1.2)
      have hGeo := bpPert_improveA0A2A1_source_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
        vGamma hvGamma z.1 v hz.1 hW.1.1.le BP_RED BP_BS BP_BG hKP hW.2.1 hW.2.2
      have hqK : q ∈ Icc (-vStar) z.1 ×ˢ Icc 0 v := ⟨hq.1,hq.2.1,hqv.le⟩
      have hqAbs : |z.1| ≤ |q.1| := by
        rw [abs_of_neg hz.1.2,abs_of_neg (hq.1.2.trans_lt hz.1.2)]
        linarith [hq.1.2]
      have hh := hGeo q hqK
      exact ⟨hW.2.1 hqK,(by linarith [hh.1.1]),hh.2.2.2.2.2.2.2.2.2.1,hW.2.2 q hqK⟩
    let uCap := incomingInverse r0 vStar z.1
    have huCap : uCap ∈ Ico 0 vStar := hf.mapsTo_inv hz.1
    have hwv1 : w ≤ 2*R-vStar := hw.2.trans
      (((hz.2.2.1.trans (min_le_left _ _)).trans hvp).trans hv0v1)
    have hRT : Icc (0 : ℝ) uCap ×ˢ Icc vStar (w+vStar) ⊆ domainOfDependence R := by
      intro q hq
      exact ⟨hq.1.1,by linarith [hq.1.2,huCap.2,hq.2.1],by linarith [hq.2.2]⟩
    have hmapHalf : ∀ q ∈ Icc (0 : ℝ) uCap ×ˢ Ico vStar (w+vStar),
        barMap r0 vStar q ∈ Icc (-vStar) z.1 ×ˢ Ico (0 : ℝ) w := by
      intro q hq
      have hqu : q.1 ∈ Ico 0 vStar := ⟨hq.1.1,hq.1.2.trans_lt huCap.2⟩
      have hfu := hf.mapsTo hqu
      have hfuLe : incomingGauge r0 vStar q.1 ≤ z.1 := by
        rw [← hf.rightInvOn hz.1]
        exact hf.strictMonoOn.monotoneOn hqu huCap hq.1.2
      exact ⟨⟨hfu.1,hfuLe⟩,by change 0 ≤ q.2-vStar; linarith [hq.2.1],
        by change q.2-vStar < w; linarith [hq.2.2]⟩
    have hhalfD : Icc (0 : ℝ) uCap ×ˢ Ico vStar (w+vStar) ⊆ D := by
      intro q hq
      have hDq := (barPoint_mem hΛ hvStar hm0 hD₀Dom BP_RED.2.2.1 hm.1.2.1
        (hOld _ (hmapHalf q hq)).1).1
      have hqu : q.1 ∈ Ico 0 vStar := ⟨hq.1.1,hq.1.2.trans_lt huCap.2⟩
      simpa only [barMap,hf.leftInvOn hqu,sub_add_cancel] using hDq
    have hhalfLower : ∀ q ∈ Icc (0 : ℝ) uCap ×ˢ Ico vStar (w+vStar), |z.1|/2 ≤ r q := by
      intro q hq
      have hh := (hOld _ (hmapHalf q hq)).2.1
      have hqu : q.1 ∈ Ico 0 vStar := ⟨hq.1.1,hq.1.2.trans_lt huCap.2⟩
      simpa only [rB,barPull,barMap,hf.leftInvOn hqu,sub_add_cancel] using hh
    have hleft : ((0 : ℝ),w+vStar) ∈ D := hm.1.2.2.2.2.1
      ⟨rfl,by linarith [hw.1,hvStar.1],by linarith⟩
    have hFullOrig := bpPert_limiting_rectangle_of_half_open hm hΛ huCap.1 huCap.2
      (show vStar < w+vStar by linarith [hw.1]) (half_pos (abs_pos.mpr hz.1.2.ne))
      hRT hleft hhalfD hhalfLower
    let S := Icc (-vStar) z.1 ×ˢ Icc 0 w
    have hFull : S ⊆ DB := by
      intro q hq
      have hqu : q.1 ∈ Ico (-vStar) 0 := ⟨hq.1.1,hq.1.2.trans_lt hz.1.2⟩
      have hi := hf.mapsTo_inv hqu
      have hiLe : incomingInverse r0 vStar q.1 ≤ uCap := by
        by_contra hn
        have hh := hf.strictMonoOn huCap hi (lt_of_not_ge hn)
        rw [hf.rightInvOn hz.1,hf.rightInvOn hqu] at hh
        exact (not_lt_of_ge hq.1.2) hh
      refine ⟨(incomingInverse r0 vStar q.1,q.2+vStar),⟨?_,by dsimp; linarith [hq.2.1]⟩,?_⟩
      · exact hFullOrig ⟨⟨hi.1,hiLe⟩,by linarith [hq.2.1],by linarith [hq.2.2]⟩
      · simp only [barMap,hf.rightInvOn hqu,add_sub_cancel_right,Prod.mk.eta]
    have hdvc : ContinuousOn (partialV DB rB) S :=
      (DoubleNull.contDiffOn_partialV (n := 0) (hsL.2.2.2.1.of_le (by norm_num)) hsL.2.1).continuousOn.mono hFull
    have hreg : ∀ q ∈ S, 0 < partialV DB rB q := by
      intro q hq
      have hline := fun t ht => show (q.1,t) ∈ S from ⟨hq.1,ht⟩
      have hc := hdvc.comp (continuous_const.prodMk continuous_id).continuousOn hline
      have hlo : Real.exp (-b q.1)/6 ≤ partialV DB rB (q.1,w) :=
        bpPert_closed_height_lower hw.1 hc (fun t ht => (hOld (q.1,t) ⟨hq.1,ht⟩).2.2.1)
      by_cases hqw : q.2 < w
      · exact (hOld q ⟨hq.1,hq.2.1,hqw⟩).2.2.2.1
      · have heq : q.2=w := le_antisymm hq.2.2 (not_lt.mp hqw)
        have hh := (div_pos (Real.exp_pos (-b q.1)) (by norm_num : (0 : ℝ) < 6)).trans_le hlo
        change 0 < partialV DB rB (q.1,q.2)
        rwa [heq]
    have hSE : S ⊆ E0 := by
      intro q hq
      change q ∈ barD r0 vStar D₀
      rw [hEeq]
      exact ⟨⟨hq.1.1,hq.1.2.trans_lt hz.1.2⟩,hq.2.1,hq.2.2.trans hwv1⟩
    have hgLc : ContinuousOn γL S := BpChainB.gamma_continuousOn hsL hFull (fun q hq => (hreg q hq).ne')
    have htLc : ContinuousOn θL S := BpChainB.theta_continuousOn hsL hFull (fun q hq => (hreg q hq).ne')
    have ht0c : ContinuousOn θ0 S := BpChainB.theta_continuousOn hs0 hSE (fun q hq => (hreg0 q (hSE hq)).ne')
    have hEc := bpPert_energy_continuousOn (htLc.sub ht0c)
    refine ⟨hFull,⟨hw,hFull,?_⟩⟩
    intro q hq
    by_cases hqw : q.2 < w
    · exact (hOld q ⟨hq.1,hq.2.1,hqw⟩).2.2.2
    · have heq : q.2=w := le_antisymm hq.2.2 (not_lt.mp hqw)
      have hline := fun t ht => show (q.1,t) ∈ S from ⟨hq.1,ht⟩
      have hdvU := hdvc.comp (continuous_const.prodMk continuous_id).continuousOn hline
      have hgU := hgLc.comp (continuous_const.prodMk continuous_id).continuousOn hline
      have hEU := hEc.comp (continuous_const.prodMk continuous_id).continuousOn hline
      have hPow : ContinuousOn (fun t : ℝ => t^(1/4 : ℝ)) (Icc 0 w) :=
        continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))
      have hUpper := bpPert_closed_height_lower (rho := 0)
        (f := fun t => 10*Real.exp (-b q.1)-partialV DB rB (q.1,t)) hw.1
        (continuousOn_const.sub hdvU)
        (fun t ht => sub_nonneg.mpr (hOld (q.1,t) ⟨hq.1,ht⟩).2.2.2.2.1)
      have hGamma := bpPert_closed_height_lower (rho := 0)
        (f := fun t => 100*Real.exp (-b q.1)*t^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2-
          |γL (q.1,t)-γ0 (q.1,0)|) hw.1
        ((((continuousOn_const.mul hPow).mul continuousOn_const).mul continuousOn_const).sub
          (hgU.sub continuousOn_const).abs)
        (fun t ht => sub_nonneg.mpr (hOld (q.1,t) ⟨hq.1,ht⟩).2.2.2.2.2.1)
      have hEnergy := bpPert_closed_height_lower (rho := 0)
        (f := fun t => 100*lam^2*t^(2*p+1)*Real.exp (2*b q.1)-
          ∫ s in (0 : ℝ)..t, |θL (q.1,s)-θ0 (q.1,s)|^2) hw.1
        (((continuousOn_const.mul (continuousOn_id.pow (2*p+1))).mul continuousOn_const).sub hEU)
        (fun t ht => sub_nonneg.mpr (hOld (q.1,t) ⟨hq.1,ht⟩).2.2.2.2.2.2)
      refine ⟨hreg q hq,?_,?_,?_⟩
      · change partialV DB rB (q.1,q.2) ≤ _
        rw [heq]
        exact sub_nonneg.mp hUpper
      · change |γL (q.1,q.2)-γ0 (q.1,0)| ≤ _
        rw [heq]
        exact sub_nonneg.mp hGamma
      · change (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤ _
        rw [heq]
        exact sub_nonneg.mp hEnergy
  exact ⟨hlimit,bpPert_heights_isClosed (fun w hw hap => (hlimit w hw hap).2)⟩

end CriticalCollapse.BpChainC.General
