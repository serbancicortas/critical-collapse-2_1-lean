module

public import CriticalCollapse.Proofs.BpChainC.PerturbationAlgebra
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

/-- Graph node BP-PERT#improve-A0-A2-A1,
actual model fields, every p>=2. A1 is only the source outgoing-derivative bound;
no blueshift improvement or exponential identity is assumed in the bootstrap. The entire BP-BG and BP-BS conclusions are retained;
the source gauge, matching data, smallness, intermediate energy, incoming
range and blueshift improvement are proved internally on every closed box. -/
theorem bpPert_improveA0A2A1_source_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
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
    let s := barS Λ r0 vStar D₀ Ω0 r0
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
    ∀ (hKP : K ⊆ P) (hKD : K ⊆ DB),
    ∀ (hBootstrap : ∀ q ∈ K,
      0 < partialV DB rB q ∧
      partialV DB rB q ≤ 10*Real.exp (-b q.1) ∧
      |γL q-γ0 (q.1,0)| ≤ 100*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1)),
    ∀ q ∈ K,
      (|q.1|/2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1,0) ≤ γL q ∧ γL q ≤ 2*γ0 (q.1,0)) ∧
      ((1/2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      (∫ t in (0 : ℝ)..q.2, (θL (q.1,t))^2*partialV DB rB (q.1,t)) ≤
        Real.exp (-b q.1)*q.2^(1/3 : ℝ)*|q.1| * γ0 (q.1,0) ∧
      |γL q-γ0 (q.1,0)| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      |bL q-b q.1| ≤ 20*(-Λ)*A*vStar*q.2+32*A*epsPrime*q.2^(1/3-1/(10*p) : ℝ) ∧
      20*(-Λ)*A*vStar*q.2+32*A*epsPrime*q.2^(1/3-1/(10*p) : ℝ) ≤ q.2^(1/4 : ℝ) ∧
      b q.1 ≤ bL q ∧
      partialV DB rB q = (1/2)*Real.exp (-bL q) ∧
      Real.exp (-b q.1)/6 ≤ partialV DB rB q ∧ partialV DB rB q ≤ Real.exp (-b q.1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpExp
  have hp0 : (0 : ℝ) < p := by linarith
  have hrec : 1/(10*(p : ℝ)) ≤ 1/20 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hpowpos : (0 : ℝ) < 1/3-1/(10*p) := by linarith
  have he6 : (5*(p : ℝ)-6)/(60*p) = 1/12-1/(10*p) := by
    field_simp
    ring
  dsimp only
  intro BP_RED BP_BS BP_BG hKP hKD hBootstrap
  let E0 := barD r0 vStar D₀
  let DB := barD r0 vStar D
  let rBg := barPull r0 vStar r0
  let rB := barPull r0 vStar r
  let ΩBg := barO r0 vStar Ω0
  let ΩB := barO r0 vStar Ω2
  let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
  let θL := barTheta r0 vStar D r φ
  let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
  let bL := barB Λ r0 vStar D Ω2 r
  let K := Icc (-vStar) uTop ×ˢ Icc 0 w
  let A := ΩBg (-vStar,0)
  let vp := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
  have hA : 0 < A := (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.2).2.2
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hv1 : 0 < 2*R-vStar := by linarith [hvStar.2]
  have hsmall := BpChainB.bpPert_smallness_source (p := p) hpExp hL hvStar.1 hA hv1 hvGamma
  have hwp : w ≤ vp := (hKP (show (-vStar,w) ∈ K from ⟨⟨le_rfl,huTop.1⟩,hw,le_rfl⟩)).2.2.1.trans (min_le_left _ _)
  have hvp : vp ≤ sourceV0 Λ R vStar r0 Ω0 vGamma := min_le_left _ _
  have hv01 : sourceV0 Λ R vStar r0 Ω0 vGamma ≤ 1 := min_le_left _ _
  have hv0v1 : sourceV0 Λ R vStar r0 Ω0 vGamma ≤ 2*R-vStar :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hE := bar_background_domain hΛ hvStar hm0 hD₀Dom
  have hKE : K ⊆ E0 := by
    intro q hq
    change q ∈ barD r0 vStar D₀
    rw [hE]
    exact ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans (hwp.trans (hvp.trans hv0v1))⟩
  have hKP0 : ∀ q ∈ K, q ∈ BpChainB.backgroundRegion (-vStar)
      (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0) := by
    have hi := BpChainB.perturbationRegion_subset (p := p) (lam := lam) (u0 := -vStar)
      (b := b) (gamma := fun u => barG r0 vStar D₀ Ω0 r0 (u,0))
      (s := barS Λ r0 vStar D₀ Ω0 r0) hpExp hvp hv01
      (min_le_right 1 _) (hsmall.1.le.trans hsmall.2.1)
    intro q hq
    apply hi
    simpa only [BpChainB.perturbationRegion,perturbedRegion,b,vp,sourceEps5,A,ΩBg,Nat.cast_ofNat] using hKP hq
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have hd0 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hd0.symm ▸ hm0
  have hs0 : IsDoubleNullSolution 2 (-(-Λ)) E0 ΩBg rBg (barPull r0 vStar φ0Dev) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three
      (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0).1
  have hsL : IsDoubleNullSolution 2 (-(-Λ)) DB ΩB rB (barPull r0 vStar φ) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three
      (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.1).1
  let γ0 := barG r0 vStar D₀ Ω0 r0
  let γL := barG r0 vStar D Ω2 r
  let s := barS Λ r0 vStar D₀ Ω0 r0
  have hcov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.1
  have hnL := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm BP_RED.2.2.2
  have hline0 : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ D₀ ∧ Ω0 (u,vStar)=Ω0 (u,vStar) ∧
      r0 (u,vStar)=r0 (u,vStar) ∧ φ0Dev (u,vStar)=φ0Dev (u,vStar) := by
    intro u hu
    exact ⟨by rw [hD₀Dom]; exact ⟨⟨hu.1,hu.2.le,hvStar.2.le⟩,hu.2⟩,rfl,rfl,rfl⟩
  have hn0 := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm00 hline0
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hnorm : ∀ u ∈ Ico (-vStar) 0, rB (u,0)=|u|/2 := by
    intro u hu
    rw [abs_of_neg hu.2]
    have hh := (hnL.1 u hu).2
    linarith
  have hnorm0 : ∀ u ∈ Ico (-vStar) 0, rBg (u,0)=|u|/2 := by
    intro u hu
    rw [abs_of_neg hu.2]
    have hh := (hn0.1 u hu).2
    linarith
  have hmatch : ∀ u ∈ Ico (-vStar) 0, γL (u,0)=γ0 (u,0) := by
    intro u hu
    let z := incomingInverse r0 vStar u
    have hz : z ∈ Ico 0 vStar := hf.mapsTo_inv hu
    have hp := (BP_RED.2.2.2 z hz).1
    have hp0 := (hline0 z hz).1
    have hmap : barMap r0 vStar (z,vStar) = (u,0) := by
      simp only [barMap,hf.rightInvOn hu,sub_self,z]
    have hpQ : (z,vStar) ∈ domainOfDependence (vStar/2) \ {(vStar,vStar)} := by
      refine ⟨⟨hz.1,hz.2.le,by linarith⟩,?_⟩
      intro he
      have hh : z=vStar := congrArg Prod.fst he
      exact hz.2.ne hh
    have hdv := bpRed_partialV hvStar.1 hvStar.2 hD₀Dom hm0 lam hm BP_RED.1.1 BP_RED.1.2.2.1 hpQ
    have hcL := (hcov.2 (z,vStar) hp le_rfl).2.2.1
    have hc0 := (hcov0.2 (z,vStar) hp0 le_rfl).2.2.1
    rw [hmap] at hcL hc0
    have hO : ΩB (u,0)=ΩBg (u,0) := by
      dsimp only [ΩB,ΩBg,barO,barPull]
      rw [zero_add,(BP_RED.2.2.2 z hz).2.1]
    change ΩB (u,0)/partialV DB rB (u,0)=ΩBg (u,0)/partialV E0 rBg (u,0)
    rw [hO,hcL,hc0,hdv]
  have hduNorm : ∀ u ∈ Ico (-vStar) 0, partialU DB rB (u,0)= -1/2 := by
    intro u hu
    have hline := fun t ht => (hnL.1 t ht).1
    have hd := BpTsc.traceU_derivative
      (hsL.2.2.2.1.differentiableOn (by norm_num) (u,0) (hline u hu)) hline
    have heq : ∀ t ∈ Ico (-vStar) 0, rB (t,0) = -t/2 := by
      intro t ht
      rw [hnorm t ht,abs_of_neg ht.2]
    have hn := ((((hasDerivAt_id u).neg).div_const 2).hasDerivWithinAt.congr_of_mem heq hu)
    exact (hd.derivWithin (uniqueDiffOn_Ico (-vStar) 0 u hu)).symm.trans
      (hn.derivWithin (uniqueDiffOn_Ico (-vStar) 0 u hu))
  have huI : ∀ q ∈ K, q.1 ∈ Ico (-vStar) 0 := fun q hq => ⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩
  have hU : ∀ q ∈ K, |q.1| ≤ vStar := by
    intro q hq
    rw [abs_of_neg (huI q hq).2]
    linarith [(huI q hq).1]
  have hheight : ∀ q ∈ K, q.2 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨hq.2.1,hq.2.2.trans (hwp.trans (hvp.trans hv01))⟩
  have hg0 : ∀ u ∈ Ico (-vStar) 0, 0 < γ0 (u,0) := by
    intro u hu
    exact (div_pos (by norm_num : (0 : ℝ) < 8)
      (mul_pos hL (sq_pos_of_ne_zero hu.2.ne))).trans_le (BP_BS.2.1 u hu)
  have hbg : ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u)*γ0 (u,0) ≤ 2*A :=
    fun u hu => (BP_BS.2.2.2.1.2 u hu).2
  have hOut : ∀ q ∈ K, ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ K :=
    fun q hq t ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
  have hrange : ∀ q ∈ K, |q.1|/2 ≤ rB q ∧ rB q ≤ |q.1| := by
    intro q hq
    have hv := hheight q hq
    have hs2 := (hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.1
    have hnum := bpPert_radius_S2 (by linarith [hvStar.1] : -vStar < 0) (huI q hq) hv.1
      (BP_BS.2.2.2.2.1.2.2 q.1 (huI q hq)) (by simpa only [abs_neg,abs_of_pos hvStar.1,neg_sq] using hs2)
    exact bpPert_radius_bounds hsL hv.1 (fun t ht => hKD (hOut q hq t ht)) (hnorm q.1 (huI q hq))
      (fun t ht => ⟨(hBootstrap _ (hOut q hq t ht)).1.le,(hBootstrap _ (hOut q hq t ht)).2.1⟩) hnum
  have hrl : ∀ q ∈ K, 0 < rB q := fun q hq =>
    (half_pos (abs_pos.mpr (huI q hq).2.ne)).trans_le (hrange q hq).1
  have hGamma : ∀ q ∈ K, γ0 (q.1,0) ≤ γL q ∧ γL q ≤ 2*γ0 (q.1,0) := by
    intro q hq
    have hlo := bpPert_gamma_lower hsL hq.2.1 (fun t ht => hKD (hOut q hq t ht))
      (fun t ht => hrl _ (hOut q hq t ht)) (fun t ht => (hBootstrap _ (hOut q hq t ht)).1)
    change γL (q.1,0) ≤ γL q at hlo
    rw [hmatch q.1 (huI q hq)] at hlo
    have hs3 := (hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.2.1
    have hmult := mul_le_mul_of_nonneg_left (hU q hq)
      (show 0 ≤ 200*q.2^(1/4 : ℝ)*A by positivity [hheight q hq |>.1,hA.le])
    refine ⟨hlo,bpPert_gamma_upper (hg0 _ (huI q hq)) (Real.exp_pos _).le
      hq.2.1 (abs_nonneg _) (hbg _ (huI q hq)) (hBootstrap q hq).2.2.1 ?_⟩
    nlinarith only [hmult,hs3]
  have hrv0 : ∀ q ∈ K, 0 < partialV E0 rBg q := fun q hq =>
    (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)).trans_le (BP_BG q (hKP0 q hq)).2.2.2.1.1
  have htLc : ContinuousOn θL K := BpChainB.theta_continuousOn hsL hKD (fun q hq => (hBootstrap q hq).1.ne')
  have ht0c : ContinuousOn θ0 K := BpChainB.theta_continuousOn hs0 hKE (fun q hq => (hrv0 q hq).ne')
  have hgLc := BpChainB.gamma_continuousOn hsL hKD (fun q hq => (hBootstrap q hq).1.ne')
  have hg0c := BpChainB.gamma_continuousOn hs0 hKE (fun q hq => (hrv0 q hq).ne')
  have hdvc := (DoubleNull.contDiffOn_partialV (n := 0)
    (hsL.2.2.2.1.of_le (by norm_num)) hsL.2.1).continuousOn.mono hKD
  have hEnergy : ∀ q ∈ K,
      (∫ t in (0 : ℝ)..q.2, (θL (q.1,t))^2*partialV DB rB (q.1,t)) ≤
        Real.exp (-b q.1)*q.2^(1/3 : ℝ)*|q.1| * γ0 (q.1,0) := by
    intro q hq
    have htrace := fun t ht => hOut q hq t ht
    have htL := htLc.comp (continuous_const.prodMk continuous_id).continuousOn htrace
    have ht0 := ht0c.comp (continuous_const.prodMk continuous_id).continuousOn htrace
    have hdv := hdvc.comp (continuous_const.prodMk continuous_id).continuousOn htrace
    have hA3 := (hBootstrap q hq).2.2.2
    simp only [sq_abs] at hA3
    have hpre := bpPert_theta_energy_bootstrap (p := p) (b := b q.1) (lam := lam) (L := -Λ)
      (U := |q.1|) (g := γ0 (q.1,0)) hq.2.1 hL.le (abs_nonneg _) (hg0 _ (huI q hq)).le
      htL ht0 hdv (fun t ht => ⟨(hBootstrap _ (htrace t ht)).1.le,(hBootstrap _ (htrace t ht)).2.1⟩)
      hA3 (BP_BG q (hKP0 q hq)).2.2.2.2.2.2.2.1
    have hPl : q ∈ BpChainB.perturbationRegion p (-vStar) lam
        (min 1 (sourceEps5 Λ vStar r0 Ω0)) vp b (fun u => γ0 (u,0)) s := by
      simpa only [BpChainB.perturbationRegion,perturbedRegion,b,γ0,s,vp,Nat.cast_ofNat] using hKP hq
    have hP2 := BpChainB.perturbationRegion_P2_energy (p := p) hpExp hPl (hg0 _ (huI q hq)).le
    have hS5 := (hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.2.2.2.1
    exact bpPert_theta_energy_absorb (p := p) hpExp hq.2.1 (abs_nonneg _) (hU q hq)
      (hg0 _ (huI q hq)).le hP2 hpre hS5
  have hESmall : ∀ q ∈ K, Real.exp (-b q.1)*q.2^(1/3 : ℝ)*|q.1| * γ0 (q.1,0) ≤ 1 := by
    intro q hq
    have hpow := Real.rpow_le_rpow_of_exponent_ge' (hheight q hq).1 (hheight q hq).2
      (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1/3)
    have hbgU := mul_le_mul_of_nonneg_right (hbg _ (huI q hq))
      (show 0 ≤ q.2^(1/3 : ℝ)*|q.1| by positivity [hq.2.1])
    have hqU := mul_le_mul hpow (hU q hq) (abs_nonneg _) (by positivity [hq.2.1] : 0 ≤ q.2^(1/4 : ℝ))
    have hqUA := mul_le_mul_of_nonneg_left hqU (show 0 ≤ 2*A by positivity)
    have hS3 := (hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.2.1
    have hnonneg : 0 ≤ q.2^(1/4 : ℝ)*vStar*A := by positivity [hq.2.1,hvStar.1]
    nlinarith only [hbgU,hqUA,hS3,hnonneg]
  have hGammaThird : ∀ q ∈ K, 0 ≤ γL q-γ0 (q.1,0) ∧ γL q-γ0 (q.1,0) ≤
      2*Real.exp (-b q.1)*q.2^(1/3 : ℝ)*|q.1| * (γ0 (q.1,0))^2 := by
    intro q hq
    exact bpPert_gamma_oneThird hsL hq.2.1 (hg0 _ (huI q hq))
      (fun t ht => hKD (hOut q hq t ht)) (fun t ht => hrl _ (hOut q hq t ht))
      (fun t ht => (hBootstrap _ (hOut q hq t ht)).1) (hmatch q.1 (huI q hq))
      (hEnergy q hq) (hESmall q hq)
  intro q hq
  have hdu := bpPert_du_bounds hsL hL.le hq.2.1 (hg0 _ (huI q hq)).le hA.le (hU q hq)
    (fun t ht => hKD (hOut q hq t ht))
    (fun t ht => bar_mem_closure_interior hΛ hvStar hm0 hD₀Dom hm.1 BP_RED.2.2.1 (hKD (hOut q hq t ht)))
    (fun t ht => ⟨(hrl _ (hOut q hq t ht)).le,(hrange _ (hOut q hq t ht)).2⟩)
    (fun t ht => ⟨(hg0 _ (huI q hq)).le.trans (hGamma _ (hOut q hq t ht)).1,(hGamma _ (hOut q hq t ht)).2⟩)
    (fun t ht => ⟨(hBootstrap _ (hOut q hq t ht)).1,(hBootstrap _ (hOut q hq t ht)).2.1⟩)
    (hbg _ (huI q hq)) (hduNorm _ (huI q hq))
    ((hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.2.2.1)
  have hA2 := bpPert_gamma_improved hsL (hheight q hq) (hg0 _ (huI q hq))
    (fun t ht => hKD (hOut q hq t ht)) (fun t ht => hrl _ (hOut q hq t ht))
    (fun t ht => (hBootstrap _ (hOut q hq t ht)).1) (hmatch q.1 (huI q hq))
    (hEnergy q hq) (hESmall q hq)
  have hIn : ∀ t ∈ Icc (-vStar) q.1, (t,q.2) ∈ K := fun t ht => ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
  have hIn0 : ∀ t ∈ Icc (-vStar) q.1, (t,(0 : ℝ)) ∈ K := fun t ht =>
    ⟨⟨ht.1,ht.2.trans hq.1.2⟩,le_rfl,hw⟩
  have hGammaC := hg0c.comp (continuous_id.prodMk continuous_const).continuousOn hIn0
  have hbC : ContinuousOn b (Icc (-vStar) q.1) := by
    change ContinuousOn (fun u => ∫ t in (-vStar)..u,
      ((-Λ)/2)*rBg (t,0)*renormLapse E0 ΩBg rBg (t,0)) (Icc (-vStar) q.1)
    exact Ext.continuousOn_primitive_Icc hq.1.1
      ((continuousOn_const.mul (hs0.2.2.2.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hKE (hIn0 t ht)))).mul hGammaC)
  have hrdiff : ∀ t ∈ Icc (-vStar) q.1, 0 ≤ rB (t,q.2)-|t|/2 ∧
      rB (t,q.2)-|t|/2 ≤ 10*q.2*Real.exp (-b t) := by
    intro t ht
    have hh := bpPert_radius_difference (b := b t) hsL hq.2.1
      (fun z hz => hKD (hOut (t,q.2) (hIn t ht) z hz))
      (fun z hz => ⟨(hBootstrap _ (hOut (t,q.2) (hIn t ht) z hz)).1.le,
        (hBootstrap _ (hOut (t,q.2) (hIn t ht) z hz)).2.1⟩)
    rwa [hnorm t (huI _ (hIn t ht))] at hh
  have hInc := bpPert_blueshift_increment (r := rB) (g := γL) (gamma := fun t => γ0 (t,0)) (b := b) hL (huI q hq) hq.2.1 hA.le hGammaC
    (hsL.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hKD (hIn t ht)))
    (hgLc.comp (continuous_id.prodMk continuous_const).continuousOn hIn) hbC
    (fun t ht => (hg0 t (huI _ (hIn t ht))).le) (fun t ht => hbg t (huI _ (hIn t ht)))
    (fun t ht => ⟨(hrl _ (hIn t ht)).le,(hrange _ (hIn t ht)).2⟩) hrdiff
    (fun t ht => hGammaThird _ (hIn t ht))
  have hsEq : (∫ t in (-vStar)..q.1, ((-Λ)/16)*t^2*γ0 (t,0)) = s q.1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1.1] at ht
    change ((-Λ)/16)*t^2*γ0 (t,0) = ((-Λ)/4)*(rBg (t,0))^2*γ0 (t,0)
    rw [hnorm0 t (huI _ (hIn0 t ht)),← sq_abs t]
    ring
  rw [hsEq] at hInc
  have hbEq : bL q-b q.1 =
      ∫ t in (-vStar)..q.1, ((-Λ)/2)*(rB (t,q.2)*γL (t,q.2)-(|t|/2)*γ0 (t,0)) := by
    have hcL : ContinuousOn (fun t => ((-Λ)/2)*rB (t,q.2)*γL (t,q.2)) (Icc (-vStar) q.1) :=
      (continuousOn_const.mul (hsL.2.2.2.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hKD (hIn t ht)))).mul
          (hgLc.comp (continuous_id.prodMk continuous_const).continuousOn hIn)
    have hc0 : ContinuousOn (fun t => ((-Λ)/2)*(|t|/2)*γ0 (t,0)) (Icc (-vStar) q.1) :=
      (continuousOn_const.mul (continuousOn_id.abs.div_const 2)).mul hGammaC
    have hb0eq : b q.1 = ∫ t in (-vStar)..q.1, ((-Λ)/2)*(|t|/2)*γ0 (t,0) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq.1.1] at ht
      change ((-Λ)/2)*rBg (t,0)*γ0 (t,0) = ((-Λ)/2)*(|t|/2)*γ0 (t,0)
      rw [hnorm0 t (huI _ (hIn0 t ht))]
    rw [hb0eq]
    change (∫ t in (-vStar)..q.1, ((-Λ)/2)*rB (t,q.2)*γL (t,q.2)) - _ = _
    rw [← intervalIntegral.integral_sub (hcL.intervalIntegrable_of_Icc hq.1.1) (hc0.intervalIntegrable_of_Icc hq.1.1)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  rw [← hbEq] at hInc
  have hP3 := (hKP hq).2.2.2.2
  have hpow : q.2^(1/3-1/(10*p) : ℝ)*q.2^(1/(10*p) : ℝ)=q.2^(1/3 : ℝ) := by
    rw [← Real.rpow_add' hq.2.1 (by norm_num : (1/3-1/(10*p) : ℝ)+1/(10*p) ≠ 0)]
    norm_num
  have hp3 := mul_le_mul_of_nonneg_left hP3 (Real.rpow_nonneg hq.2.1 (1/3-1/(10*p)))
  have hps : q.2^(1/3 : ℝ)*s q.1 ≤ min 1 (sourceEps5 Λ vStar r0 Ω0)*q.2^(1/3-1/(10*p) : ℝ) := by
    dsimp only [s]
    rw [← mul_assoc,hpow] at hp3
    simpa only [mul_comm] using hp3
  have hmul := mul_le_mul_of_nonneg_left hps (show 0 ≤ 32*A by positivity)
  have hIncUpper : |bL q-b q.1| ≤ 20*(-Λ)*A*vStar*q.2+
      32*A*min 1 (sourceEps5 Λ vStar r0 Ω0)*q.2^(1/3-1/(10*p) : ℝ) := by
    rw [abs_of_nonneg hInc.1]
    rw [abs_neg,abs_of_pos hvStar.1] at hInc
    nlinarith only [hInc.2,hmul]
  have hIncSmall : 20*(-Λ)*A*vStar*q.2+32*A*min 1 (sourceEps5 Λ vStar r0 Ω0)*q.2^(1/3-1/(10*p) : ℝ) ≤ q.2^(1/4 : ℝ) := by
    by_cases hz : q.2=0
    · rw [hz,Real.zero_rpow hpowpos.ne']; norm_num
    · have hvpos : 0 < q.2 := lt_of_le_of_ne hq.2.1 (Ne.symm hz)
      have hh := bpPert_improveA1_absorb (p := p) (L := -Λ) (U := vStar)
        (epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)) hvpos hA.le (min_le_left 1 _)
        (by simpa only [he6] using (hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.2.2.2.2.1)
      exact hh
  have hblLow : b q.1 ≤ bL q := by linarith [hInc.1]
  have hblUp : bL q ≤ b q.1+1 := by
    have hh := (abs_le.mp (hIncUpper.trans hIncSmall)).2
    have hp := Real.rpow_le_one hq.2.1 (hheight q hq).2 (by norm_num : (0 : ℝ) ≤ 1/4)
    linarith
  have hExpOne : Real.exp 1 ≤ 3 := by
    have hh := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    norm_num only [abs_one] at hh
    linarith [le_abs_self (Real.exp 1-1)]
  have hExpCompare : Real.exp (-b q.1) ≤ 3*Real.exp (-bL q) := by
    have hh := Real.exp_le_exp.mpr (show -b q.1 ≤ 1+(-bL q) by linarith)
    rw [Real.exp_add] at hh
    have hm := mul_le_mul_of_nonneg_right hExpOne (Real.exp_pos (-bL q)).le
    exact hh.trans hm
  have hdvOut := BpChainB.normalized_cone_dv hsL hv1
    (fun t ht => (hnL.2.1 t ht).1)
    (by intro t ht; have hh := (hnL.2.1 t ht).2; change rB (-vStar,t)=(t-(-vStar))/2; linarith)
  have hdvIdentity : partialV DB rB q = (1/2)*Real.exp (-bL q) :=
    BpChainB.incoming_radius_transport hsL hq.1.1
      (fun t ht => hKD (hIn t ht)) (fun t ht => (hBootstrap _ (hIn t ht)).1.ne')
      (hdvOut q.2 ⟨hq.2.1,hq.2.2.trans (hwp.trans (hvp.trans hv0v1))⟩)
  have hdvLow : Real.exp (-b q.1)/6 ≤ partialV DB rB q := by
    rw [hdvIdentity]
    nlinarith only [hExpCompare]
  have hdvUp : partialV DB rB q ≤ Real.exp (-b q.1) := by
    rw [hdvIdentity]
    have hh := Real.exp_le_exp.mpr (neg_le_neg hblLow)
    nlinarith only [hh,(Real.exp_pos (-bL q)).le]
  exact ⟨hrange q hq,hGamma q hq,hdu.2.2,hEnergy q hq,hA2,hIncUpper,hIncSmall,
    hblLow,hdvIdentity,hdvLow,hdvUp⟩

end CriticalCollapse.BpChainC.General
