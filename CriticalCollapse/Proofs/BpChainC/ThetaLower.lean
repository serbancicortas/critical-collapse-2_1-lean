module

public import CriticalCollapse.Proofs.Bpx292.GaugeCones
public import CriticalCollapse.Proofs.BpChainA.Transport
public import CriticalCollapse.Proofs.BpChainC.SourceConstants
public import CriticalCollapse.Proofs.BpChainC.GeneralEnergy
public import CriticalCollapse.Proofs.BpChainC.ConeTheta
public import CriticalCollapse.Proofs.BpChainC.CriterionApplication
public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import CriticalCollapse.Proofs.BpChainB.Smallness

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Geom Bpx292 Model2

/-- Intrinsic tail helper for BP-INST#theta-integral-lower-bound, p=5. This helper takes an already selected curve tail; the
source interface below retains the full existential curve predecessor. Every source clause
of BP-RED, BP-PERT, BP-BG and BP-CURVE is retained. The cone theta trace,
continuity of the integrands and the lambda-free numerical threshold are proved
internally; no integrated estimate is added as an independent hypothesis. -/
theorem bpInst_theta_lower_on_tail {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (vGamma : ℝ) (hvGamma : 0 < vGamma) (uC : ℝ) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0Prime Λ R vStar r0 Ω0 vGamma
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp Λ r0 vStar D₀ Ω0 lam
    let c1 := 1 / (8 * Real.exp 2 * (11 : ℝ))
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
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
    ∀ (BP_PERT : P ⊆ DB ∧ ∀ q ∈ P,
      0 < partialV DB rB q ∧
      (partialV DB rB q ≤ 10 * Real.exp (-b q.1) ∧
        |bL q - b q.1| ≤ q.2 ^ (1 / 4 : ℝ) ∧
        partialV DB rB q = (1 / 2) * Real.exp (-bL q)) ∧
      |γL q - γ0 (q.1, 0)| ≤
        100 * Real.exp (-b q.1) * q.2 ^ (1 / 4 : ℝ) * |q.1| * (γ0 (q.1, 0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1, t) - θ0 (q.1, t)|^2) ≤
        100 * lam^2 * q.2^11 * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (10 + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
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
    ∀ (hCurveTail : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^5 = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ u ∈ Ico uC 0,
      |u| ≤ min 1 ((c1 / (40000 * (-Λ) + 1 / 2))^25) →
      lam^2 * (vSharp u)^11 * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (11 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / 25 : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^11 * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^11 * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (11 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / 25 : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2) := by
  classical
  dsimp only
  intro BP_RED BP_PERT BP_BG hCurveTail
  let E0 := barD r0 vStar D₀
  let DB := barD r0 vStar D
  let rBg := barPull r0 vStar r0
  let rB := barPull r0 vStar r
  let ΩBg := barO r0 vStar Ω0
  let ΩB := barO r0 vStar Ω2
  let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
  let θL := barTheta r0 vStar D r φ
  let γ0 := barG r0 vStar D₀ Ω0 r0
  let γL := barG r0 vStar D Ω2 r
  let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
  let bL := barB Λ r0 vStar D Ω2 r
  let A := barO r0 vStar Ω0 (-vStar,0)
  let v1 := 2*R-vStar
  let eps5 := BpChainB.backgroundEps5 (-Λ) A
  let v0 := BpChainB.backgroundV0 (-Λ) vStar A v1 vGamma
  let epsPrime := min 1 eps5
  let v0Prime := BpChainB.v0Prime 5 (-Λ) vStar A v0
  let P := perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
  let P0 := BpChainB.backgroundRegion (-vStar) v0 eps5 (barS Λ r0 vStar D₀ Ω0 r0)
  let vSharp := sourceVSharp Λ r0 vStar D₀ Ω0 lam
  have hA : 0 < A := (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 lam hm BP_RED.2.2.2).2.2
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have heps5 : 0 < eps5 := by
    dsimp only [eps5,BpChainB.backgroundEps5]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have heps : 0 < epsPrime := lt_min zero_lt_one heps5
  have hv01 : v0 ≤ 1 := min_le_left _ _
  have hv0v1 : v0 ≤ v1 := (min_le_right _ _).trans (min_le_left _ _)
  have hvp0 : v0Prime ≤ v0 := min_le_left _ _
  have hP0 : P ⊆ P0 := by
    have hi := BpChainB.perturbationRegion_subset (p := 5) (lam := lam)
      (b := b) (gamma := fun u => γ0 (u,0)) (s := barS Λ r0 vStar D₀ Ω0 r0)
      (u0 := -vStar) (by norm_num) hvp0 hv01 (min_le_right 1 eps5) heps5.le
    intro q hq
    apply hi
    simpa only [P,BpChainB.perturbationRegion,perturbedRegion,b,γ0,Nat.cast_ofNat,
      show (10 : ℝ)*5=50 by norm_num] using hq
  have hDu0 : ∀ p ∈ D₀, p.1 < vStar := by intro p hp; rw [hD₀Dom] at hp; exact hp.2
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hm0
  have hcov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 0 hm00 hDu0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 lam hm BP_RED.2.2.1
  have hs0 : IsDoubleNullSolution 2 (-(-Λ)) E0 ΩBg rBg (barPull r0 vStar φ0Dev) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov0.1
  have hsL : IsDoubleNullSolution 2 (-(-Λ)) DB ΩB rB (barPull r0 vStar φ) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov.1
  intro u hu hsmall
  have hq : (u,vSharp u) ∈ P := hCurveTail.2.2.2.2 u hu
  have hv : 0 < vSharp u := (hCurveTail.2.1 u ⟨hCurveTail.2.2.2.1.1.le.trans hu.1,hu.2⟩).1
  have hsegP : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ P := fun t ht => perturbedRegion_vertical heps.le hq ht
  have hsegD : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ DB := fun t ht => BP_PERT.1 (hsegP t ht)
  have hreg : ∀ t ∈ Icc 0 (vSharp u), 0 < partialV DB rB (u,t) := fun t ht => (BP_PERT.2 _ (hsegP t ht)).1
  have hsegP0 : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ P0 := fun t ht => hP0 (hsegP t ht)
  have hsegE : ∀ t ∈ Icc 0 (vSharp u), (u,t) ∈ E0 := by
    intro t ht
    obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
    have hu0 := hf.mapsTo_inv (hsegP t ht).1
    refine ⟨(incomingInverse r0 vStar u,t+vStar),⟨?_,?_⟩,?_⟩
    · rw [hD₀Dom]
      exact ⟨⟨hu0.1,by linarith [hu0.2,ht.1],by
        have htv := (hsegP t ht).2.2.1.trans (min_le_left _ _)
        linarith [htv.trans (hvp0.trans hv0v1)]⟩,hu0.2⟩
    · change vStar ≤ t+vStar; linarith [ht.1]
    · simp [barMap,hf.rightInvOn (hsegP t ht).1]
  have hreg0 : ∀ t ∈ Icc 0 (vSharp u), 0 < partialV E0 rBg (u,t) := by
    intro t ht
    exact (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)).trans_le
      (BP_BG _ (hsegP0 t ht)).2.2.2.1.1
  have hcL : ContinuousOn (fun t => θL (u,t)) (Icc 0 (vSharp u)) := by
    let S := (fun t : ℝ => (u,t)) '' Icc 0 (vSharp u)
    have hSD : S ⊆ DB := by rintro _ ⟨t,ht,rfl⟩; exact hsegD t ht
    exact (BpChainB.theta_continuousOn hsL hSD (by rintro _ ⟨t,ht,rfl⟩; exact (hreg t ht).ne')).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => mem_image_of_mem _ ht)
  have hc0 : ContinuousOn (fun t => θ0 (u,t)) (Icc 0 (vSharp u)) := by
    let S := (fun t : ℝ => (u,t)) '' Icc 0 (vSharp u)
    have hSD : S ⊆ E0 := by rintro _ ⟨t,ht,rfl⟩; exact hsegE t ht
    exact (BpChainB.theta_continuousOn hs0 hSD (by rintro _ ⟨t,ht,rfl⟩; exact (hreg0 t ht).ne')).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => mem_image_of_mem _ ht)
  have hdvc : ContinuousOn (fun t => partialV DB rB (u,t)) (Icc 0 (vSharp u)) :=
    (DoubleNull.contDiffOn_partialV (n := 0) (hsL.2.2.2.1.of_le (by norm_num)) hsL.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsegD
  have hbEq : EqOn (fun t => bL (u,t)) (fun t => -Real.log (2*partialV DB rB (u,t))) (Icc 0 (vSharp u)) := by
    intro t ht
    change bL (u,t) = -Real.log (2*partialV DB rB (u,t))
    have hdval : partialV DB rB (u,t) = (1/2)*Real.exp (-bL (u,t)) :=
      (BP_PERT.2 _ (hsegP t ht)).2.1.2.2
    rw [hdval]
    simp only [show 2*((1/2 : ℝ)*Real.exp (-bL (u,t))) = Real.exp (-bL (u,t)) by ring,
      Real.log_exp,neg_neg]
  have hcB : ContinuousOn (fun t => bL (u,t)) (Icc 0 (vSharp u)) :=
    (((continuousOn_const.mul hdvc).log (fun t ht => (mul_pos (by norm_num) (hreg t ht)).ne')).neg).congr hbEq
  have hblower : ∀ t ∈ Icc 0 (vSharp u), b u-1 ≤ bL (u,t) := by
    intro t ht
    have hdiff := (BP_PERT.2 _ (hsegP t ht)).2.1.2.1
    have ht1 : t ≤ 1 := ((hsegP t ht).2.2.1.trans (min_le_left _ _)).trans (hvp0.trans hv01)
    have hpow := Real.rpow_le_one ht.1 ht1 (by norm_num : (0 : ℝ) ≤ 1/4)
    have := (abs_le.mp (hdiff.trans hpow)).1
    linarith
  have hrem := (BP_PERT.2 _ hq).2.2.2.2.1
  have htrace : ∀ t ∈ Icc 0 (vSharp u), θL (-vStar,t)-θ0 (-vStar,t)=lam*t^5 := by
    intro t ht
    exact theta_bar_cone_shift hΛ hvStar hm0 hD₀Dom lam hm BP_RED.2.2.1
      ⟨ht.1,((hsegP t ht).2.2.1.trans (min_le_left _ _)).trans (hvp0.trans hv0v1)⟩
  have hrem' : (∫ t in (0 : ℝ)..vSharp u,
      |θL (u,t)-θ0 (u,t)-Real.exp (bL (u,t))*(lam*t^5)|^2) ≤
      lam^2 * (vSharp u)^(2*(5 : ℝ)+4/3) * Real.exp (2*b u) := by
    change (∫ t in (0 : ℝ)..vSharp u,
      |θL (u,t)-θ0 (u,t)-Real.exp (bL (u,t))*(θL (-vStar,t)-θ0 (-vStar,t))|^2) ≤
      lam^2 * (vSharp u)^(10+4/3 : ℝ) * Real.exp (2*b u) at hrem
    have heq : (∫ t in (0 : ℝ)..vSharp u,
      |θL (u,t)-θ0 (u,t)-Real.exp (bL (u,t))*(θL (-vStar,t)-θ0 (-vStar,t))|^2) =
      (∫ t in (0 : ℝ)..vSharp u, |θL (u,t)-θ0 (u,t)-Real.exp (bL (u,t))*(lam*t^5)|^2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hv.le] at ht
      dsimp only
      rw [htrace t ht]
    rw [heq] at hrem
    simpa only [show (2 : ℝ)*5=10 by norm_num] using hrem
  have hgL : 0 < γL (u,vSharp u) := div_pos
    (hsL.2.2.2.2.2.1 _ (hsegD _ ⟨hv.le,le_rfl⟩)) (hreg _ ⟨hv.le,le_rfl⟩)
  have hg0 : 0 < γ0 (u,0) := by
    have hh := (BP_PERT.2 _ hq).2.2.2.2.2.2.1.2
    linarith
  have hlow := General.theta_lower_on_segment (p := 5) hu.2 hv.le hg0.le hcL hc0 hcB hblower hrem'
    (BP_BG _ (hP0 hq)).2.2.2.2.2.2.2.1
    (by simpa only [Nat.cast_ofNat,show (10 : ℝ)*5=50 by norm_num] using
      (hCurveTail.2.1 u ⟨hCurveTail.2.2.2.1.1.le.trans hu.1,hu.2⟩).2)
  have hcoeff := General.bpInst_theta_coefficient (p := 5) (by norm_num) (neg_pos.mpr hΛ) hu.2 hv.le
    ((hq.2.2.1.trans (min_le_right _ _)).trans (min_le_right _ _)) (by simpa only [Nat.cast_ofNat,(show (2 : ℝ)*5+1=11 by norm_num),
      (show (5 : ℕ)*5=25 by norm_num)] using hsmall)
  constructor
  · norm_num only [Nat.cast_ofNat] at hlow ⊢
    exact hlow
  · have hh := mul_le_mul_of_nonneg_left hcoeff
      (show 0 ≤ lam^2 * (vSharp u)^11 * Real.exp (2*b u) by positivity)
    convert hh using 1 <;> norm_num <;> ring

/-- Graph node BP-INST#theta-integral-lower-bound, source interface. The full existential BP-CURVE conclusion is
retained and its witness is eliminated inside the proof. Both energy
inequalities and the selected source curve tail are returned directly. -/
theorem bpInst_theta_lower_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (vGamma : ℝ) (hvGamma : 0 < vGamma) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0Prime Λ R vStar r0 Ω0 vGamma
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp Λ r0 vStar D₀ Ω0 lam
    let c1 := 1 / (8 * Real.exp 2 * (11 : ℝ))
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar) (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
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
    ∀ (BP_PERT : P ⊆ DB ∧ ∀ q ∈ P,
      0 < partialV DB rB q ∧
      (partialV DB rB q ≤ 10 * Real.exp (-b q.1) ∧
        |bL q - b q.1| ≤ q.2 ^ (1 / 4 : ℝ) ∧
        partialV DB rB q = (1 / 2) * Real.exp (-bL q)) ∧
      |γL q - γ0 (q.1, 0)| ≤
        100 * Real.exp (-b q.1) * q.2 ^ (1 / 4 : ℝ) * |q.1| * (γ0 (q.1, 0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1, t) - θ0 (q.1, t)|^2) ≤
        100 * lam^2 * q.2^11 * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (10 + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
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
    ∀ (BP_CURVE : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^5 = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
      ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      |u| ≤ min 1 ((c1 / (40000 * (-Λ) + 1 / 2))^25) →
      lam^2 * (vSharp u)^11 * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (11 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / 25 : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^11 * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^11 * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (11 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / 25 : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2) := by
  dsimp only
  intro BP_RED BP_PERT BP_BG BP_CURVE
  obtain ⟨uC,huC,hmember⟩ := BP_CURVE.2.2.2
  refine ⟨uC,huC,?_⟩
  exact bpInst_theta_lower_on_tail hΛ hvStar hm0 hD₀Dom lam _hlam hm vGamma hvGamma uC
    BP_RED BP_PERT BP_BG ⟨BP_CURVE.1,BP_CURVE.2.1,BP_CURVE.2.2.1,huC,hmember⟩

end CriticalCollapse.BpChainC
