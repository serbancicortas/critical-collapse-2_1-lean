module

public import CriticalCollapse.Proofs.BpChainC.GeneralGeometrySource
public import CriticalCollapse.Proofs.BpChainC.BootstrapContinuity
public import CriticalCollapse.Proofs.BpChainC.BarCollar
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
actual source bootstrap set, every p>=2. Relative openness follows from the actual
regular collar, continuous scalar energy, all strict improvements and one
common extended height. Every named predecessor retains all its clauses. -/
theorem bpPert_bootstrap_isOpen_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    ∀ z ∈ P, IsOpen {h : Ioc (0 : ℝ) z.2 | h.1 ∈ W z} := by
  dsimp only
  intro BP_RED BP_BS BP_BG BP_PERT_b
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
  intro z hz
  apply bpPert_heights_isOpen
  · intro w hw v hv hvw
    exact bootstrapHeights_downward hw hv hvw
  · intro w hw hwz
    have hW : w ∈ Ioc (0 : ℝ) z.2 ∧ Icc (-vStar) z.1 ×ˢ Icc 0 w ⊆ DB ∧
        ∀ q ∈ Icc (-vStar) z.1 ×ˢ Icc 0 w,
          0 < partialV DB rB q ∧ partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
          |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
          (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤ 100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := hw
    have hwv1 : w < 2*R-vStar := hwz.trans_le
      (((hz.2.2.1.trans (min_le_left _ _)).trans hvp).trans hv0v1)
    have hKP : Icc (-vStar) z.1 ×ˢ Icc 0 w ⊆ P := fun q hq =>
      hpast z hz q hq.1.1 hq.1.2 hq.2.1 (hq.2.2.trans hW.1.2)
    have hGeo := bpPert_improveA0A2A1_source_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
      vGamma hvGamma z.1 w hz.1 hW.1.1.le BP_RED BP_BS BP_BG hKP hW.2.1 hW.2.2
    have hErr := BP_PERT_b z.1 w hz.1 hW.1.1.le hKP hW.2.1 hW.2.2
      (fun q hq => ⟨(hGeo q hq).2.1.2,(hGeo q hq).2.2.1.2⟩)
    have hTheta := bpPert_improveA3_source_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
      vGamma hvGamma z.1 w hz.1 hW.1.1.le BP_RED BP_BG hKP hW.2.1 hGeo hErr
    obtain ⟨wBig,hwBig,hbig,hbigReg⟩ := bar_regular_box_height_extension hΛ hvStar hm0 hD₀Dom hm.1
      BP_RED.2.2.1 hz.1 hW.1.1.le hwv1 hcov.1 hW.2.1 (fun q hq => (hW.2.2 q hq).1)
    let S := Icc (-vStar) z.1 ×ˢ Icc 0 wBig
    let T := Icc (-vStar) z.1 ×ˢ Icc w wBig
    have hTS : T ⊆ S := fun q hq => ⟨hq.1,hW.1.1.le.trans hq.2.1,hq.2.2⟩
    have hSE : S ⊆ E0 := by
      intro q hq
      change q ∈ barD r0 vStar D₀
      rw [hEeq]
      exact ⟨⟨hq.1.1,hq.1.2.trans_lt hz.1.2⟩,hq.2.1,hq.2.2.trans hwBig.2⟩
    have hdvc : ContinuousOn (partialV DB rB) S :=
      (DoubleNull.contDiffOn_partialV (n := 0) (hsL.2.2.2.1.of_le (by norm_num)) hsL.2.1).continuousOn.mono hbig
    have hgLc : ContinuousOn γL S := BpChainB.gamma_continuousOn hsL hbig (fun q hq => (hbigReg q hq).ne')
    have htLc : ContinuousOn θL S := BpChainB.theta_continuousOn hsL hbig (fun q hq => (hbigReg q hq).ne')
    have ht0c : ContinuousOn θ0 S := BpChainB.theta_continuousOn hs0 hSE (fun q hq => (hreg0 q (hSE hq)).ne')
    have hEc := bpPert_energy_continuousOn (htLc.sub ht0c)
    have hline : ∀ t ∈ Icc (-vStar) z.1, (t,(0 : ℝ)) ∈ E0 :=
      fun t ht => hSE ⟨ht,le_rfl,hW.1.1.le.trans hwBig.1.le⟩
    have hgc : ContinuousOn (fun u => γ0 (u,0)) (Icc (-vStar) z.1) :=
      (BpChainB.gamma_continuousOn hs0 (S := E0) Subset.rfl (fun q hq => (hreg0 q hq).ne')).comp
        (continuous_id.prodMk continuous_const).continuousOn hline
    have hbc : ContinuousOn b (Icc (-vStar) z.1) := by
      change ContinuousOn (fun u => ∫ t in (-vStar)..u,
        ((-Λ)/2)*rBg (t,0)*Model2.renormLapse E0 ΩBg rBg (t,0)) (Icc (-vStar) z.1)
      exact Ext.continuousOn_primitive_Icc hz.1.1 ((continuousOn_const.mul
        (hs0.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hline)).mul hgc)
    have hgPos : ∀ u ∈ Icc (-vStar) z.1, 0 < γ0 (u,0) := by
      intro u hu
      exact div_pos (hs0.2.2.2.2.2.1 _ (hline u hu)) (hreg0 _ (hline u hu))
    have htop : ∀ u ∈ Icc (-vStar) z.1,
        0 < partialV DB rB (u,w) ∧ partialV DB rB (u,w) ≤ Real.exp (-b u) ∧
        |γL (u,w)-γ0 (u,0)| ≤ 2*Real.exp (-b u)*w^(1/4 : ℝ)*|u| * (γ0 (u,0))^2 ∧
        (∫ t in (0 : ℝ)..w, |θL (u,t)-θ0 (u,t)|^2) ≤ 10*lam^2*w^(2*p+1)*Real.exp (2*b u) := by
      intro u hu
      have hq : (u,w) ∈ Icc (-vStar) z.1 ×ˢ Icc 0 w := ⟨hu,hW.1.1.le,le_rfl⟩
      have hg := hGeo (u,w) hq
      exact ⟨(hW.2.2 (u,w) hq).1,hg.2.2.2.2.2.2.2.2.2.2,hg.2.2.2.2.1,(hTheta.2 (u,w) hq).2.2.2⟩
    obtain ⟨v,hv,hgap⟩ := bpPert_strict_gaps_extend (p := p) hz.1.2 hW.1.1 hwBig.1 _hlam
      (hdvc.mono hTS) (hgLc.mono hTS) (hEc.mono hTS) hbc hgc hgPos htop
    let w' := min v z.2
    have hw' : w < w' := lt_min hv.1 hwz
    have hw'z : w' ≤ z.2 := min_le_right _ _
    have hw'Big : w' ≤ wBig := (min_le_left _ _).trans hv.2
    refine ⟨w',?_,hw'⟩
    change w' ∈ Ioc (0 : ℝ) z.2 ∧ _
    refine ⟨⟨hW.1.1.trans hw',hw'z⟩,?_,?_⟩
    · exact fun q hq => hbig ⟨hq.1,hq.2.1,hq.2.2.trans hw'Big⟩
    · intro q hq
      by_cases hqw : q.2 ≤ w
      · exact hW.2.2 q ⟨hq.1,hq.2.1,hqw⟩
      · exact hgap q ⟨hq.1,(not_le.mp hqw).le,hq.2.2.trans (min_le_left _ _)⟩

end CriticalCollapse.BpChainC.General
