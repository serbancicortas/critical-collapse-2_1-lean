module

public import CriticalCollapse.Proofs.BpChainC.BootstrapTheta
public import CriticalCollapse.Proofs.BpChainC.ThetaTransport
public import CriticalCollapse.Proofs.BpChainC.ThetaLower
public import CriticalCollapse.Proofs.BpChainC.ModelCurve

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-PERT#improve-A3,
actual model bar fields, p=5. All clauses of the geometry improvement,
BP-PERT-b, BP-BG and BP-RED are retained. The exact cone trace and every
integrability/representation fact are proved internally. The transport
identity is stated on every common within-derivative domain. -/
theorem bpPert_improveA3_source_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (uTop w : ℝ) (huTop : uTop ∈ Ico (-vStar) 0) (hw : 0 ≤ w) :
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0Prime Λ R vStar r0 Ω0 vGamma
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar)
      (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    let K := Icc (-vStar) uTop ×ˢ Icc 0 w
    let A := ΩBg (-vStar,0)
    let Cb := BpChainB.Cb 5 (-Λ) vStar A
    let C := Real.exp 2*Cb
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
    ∀ (BP_PERT_improve_A0_A2_A1 : ∀ q ∈ K,
      (|q.1|/2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1,0) ≤ γL q ∧ γL q ≤ 2*γ0 (q.1,0)) ∧
      ((1/2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      (∫ t in (0 : ℝ)..q.2, (θL (q.1,t))^2*partialV DB rB (q.1,t)) ≤
        Real.exp (-b q.1)*q.2^(1/3 : ℝ)*|q.1| * γ0 (q.1,0) ∧
      |γL q-γ0 (q.1,0)| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| * (γ0 (q.1,0))^2 ∧
      |bL q-b q.1| ≤ 20*(-Λ)*A*vStar*q.2+32*A*epsPrime*q.2^(1/3-1/50 : ℝ) ∧
      20*(-Λ)*A*vStar*q.2+32*A*epsPrime*q.2^(1/3-1/50 : ℝ) ≤ q.2^(1/4 : ℝ) ∧
      b q.1 ≤ bL q ∧
      partialV DB rB q = (1/2)*Real.exp (-bL q) ∧
      Real.exp (-b q.1)/6 ≤ partialV DB rB q ∧ partialV DB rB q ≤ Real.exp (-b q.1)),
    ∀ (BP_PERT_b : ∀ q ∈ K,
      BpChainB.errorIntegral (-Λ) (-vStar) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
        ΩB rB (barPull r0 vStar φ) q ≤ Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ∧
      Cb*q.2^(9/10 : ℝ)*lam^2*q.2^(10+3/2 : ℝ) ≤ Cb*lam^2*q.2^(10+3/2 : ℝ)),
    (∀ Q : Set (ℝ × ℝ), Q ⊆ E0 → Q ⊆ DB → UniqueDiffOn ℝ Q →
      ∀ q ∈ K ∩ Q, partialU Q (fun q => θL q-θ0 q) q =
        ((-Λ)/2)*rB q*γL q*(θL q-θ0 q)+
          BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
            ΩB rB (barPull r0 vStar φ) q) ∧
    ∀ q ∈ K,
      θL q-θ0 q = Real.exp (bL q)*(lam*q.2^5+
        ∫ t in (-vStar)..q.1,
          BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
            ΩB rB (barPull r0 vStar φ) (t,q.2)*Real.exp (-bL (t,q.2))) ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)-Real.exp (bL (q.1,t))*(θL (-vStar,t)-θ0 (-vStar,t))|^2) ≤
        C*lam^2*q.2^(10+3/2 : ℝ)*Real.exp (2*b q.1) ∧
      C*lam^2*q.2^(10+3/2 : ℝ)*Real.exp (2*b q.1) ≤
        lam^2*q.2^(10+4/3 : ℝ)*Real.exp (2*b q.1) ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤
        10*lam^2*q.2^11*Real.exp (2*b q.1) := by
  dsimp only
  intro BP_RED BP_BG hKP hKD hGeo hErr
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
  let vp := sourceV0Prime Λ R vStar r0 Ω0 vGamma
  let err := BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev) ΩB rB (barPull r0 vStar φ)
  have hA : 0 < A := (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 lam hm BP_RED.2.2.2).2.2
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hv1 : 0 < 2*R-vStar := by linarith [hvStar.2]
  have hsmall := BpChainB.bpPert_smallness_source (p := 5) (by norm_num) hL hvStar.1 hA hv1 hvGamma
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
    have hi := BpChainB.perturbationRegion_subset (p := 5) (lam := lam) (u0 := -vStar)
      (b := b) (gamma := fun u => barG r0 vStar D₀ Ω0 r0 (u,0))
      (s := barS Λ r0 vStar D₀ Ω0 r0) (by norm_num) hvp hv01
      (min_le_right 1 _) (hsmall.1.le.trans hsmall.2.1)
    intro q hq
    apply hi
    simpa only [BpChainB.perturbationRegion,perturbedRegion,b,vp,sourceEps5,A,ΩBg,Nat.cast_ofNat,
      show (10 : ℝ)*5=50 by norm_num] using hKP hq
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have hd0 : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hd0.symm ▸ hm0
  have hs0 : IsDoubleNullSolution 2 (-(-Λ)) E0 ΩBg rBg (barPull r0 vStar φ0Dev) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three
      (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 0 hm00 hDu0).1
  have hsL : IsDoubleNullSolution 2 (-(-Λ)) DB ΩB rB (barPull r0 vStar φ) := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three
      (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 lam hm BP_RED.2.2.1).1
  have hrl : ∀ q ∈ K, 0 < rB q := fun q hq =>
    (half_pos (abs_pos.mpr (hq.1.2.trans_lt huTop.2).ne)).trans_le (hGeo q hq).1.1
  have hr0 : ∀ q ∈ K, 0 < rBg q := fun q hq =>
    (half_pos (abs_pos.mpr (hq.1.2.trans_lt huTop.2).ne)).trans_le (BP_BG q (hKP0 q hq)).1.1
  have hrvL : ∀ q ∈ K, 0 < partialV DB rB q := fun q hq =>
    (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6)).trans_le (hGeo q hq).2.2.2.2.2.2.2.2.2.1
  have hrv0 : ∀ q ∈ K, 0 < partialV E0 rBg q := fun q hq =>
    (div_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)).trans_le (BP_BG q (hKP0 q hq)).2.2.2.1.1
  have htLc : ContinuousOn θL K := BpChainB.theta_continuousOn hsL hKD (fun q hq => (hrvL q hq).ne')
  have ht0c : ContinuousOn θ0 K := BpChainB.theta_continuousOn hs0 hKE (fun q hq => (hrv0 q hq).ne')
  have hgLc := BpChainB.gamma_continuousOn hsL hKD (fun q hq => (hrvL q hq).ne')
  have hg0c := BpChainB.gamma_continuousOn hs0 hKE (fun q hq => (hrv0 q hq).ne')
  have hrLc := hsL.2.2.2.1.continuousOn.mono hKD
  have hr0c := hs0.2.2.2.1.continuousOn.mono hKE
  have hdvLc := (DoubleNull.contDiffOn_partialV (n := 0)
    (hsL.2.2.2.1.of_le (by norm_num)) hsL.2.1).continuousOn.mono hKD
  have hbLc : ContinuousOn bL K := by
    have hid : EqOn bL (fun q => -Real.log (2*partialV DB rB q)) K := by
      intro q hq
      have hh := (hGeo q hq).2.2.2.2.2.2.2.2.1
      change partialV DB rB q = (1/2)*Real.exp (-bL q) at hh
      change bL q = -Real.log (2*partialV DB rB q)
      rw [hh]
      simp only [show (2 : ℝ)*(1/2)=1 by norm_num,← mul_assoc,one_mul,Real.log_exp,neg_neg]
    exact (((continuousOn_const.mul hdvLc).log
      (fun q hq => (mul_pos (by norm_num : (0 : ℝ) < 2) (hrvL q hq)).ne')).neg).congr hid
  have herrc : ContinuousOn err K := by
    have hpuL := (DoubleNull.contDiffOn_partialU (n := 1) hsL.2.2.2.2.1 hsL.2.1).continuousOn.mono hKD
    have hpu0 := (DoubleNull.contDiffOn_partialU (n := 1) hs0.2.2.2.2.1 hs0.2.1).continuousOn.mono hKE
    exact ((continuousOn_const.mul ((hrLc.mul hgLc).sub (hr0c.mul hg0c))).mul ht0c).sub
      (continuousOn_const.mul (((hrLc.sqrt.inv₀ (fun q hq => (Real.sqrt_pos.mpr (hrl q hq)).ne')).mul hpuL).sub
        ((hr0c.sqrt.inv₀ (fun q hq => (Real.sqrt_pos.mpr (hr0 q hq)).ne')).mul hpu0)))
  have hbc : ContinuousOn b (Icc (-vStar) uTop) := by
    change ContinuousOn (fun u => ∫ t in (-vStar)..u,
      ((-Λ)/2)*rBg (t,0)*renormLapse E0 ΩBg rBg (t,0)) (Icc (-vStar) uTop)
    apply Ext.continuousOn_primitive_Icc huTop.1
    have hline := fun t ht => show (t,(0 : ℝ)) ∈ K from ⟨ht,le_rfl,hw⟩
    exact (continuousOn_const.mul (hr0c.comp (continuous_id.prodMk continuous_const).continuousOn hline)).mul
      (hg0c.comp (continuous_id.prodMk continuous_const).continuousOn hline)
  have hshift : ∀ t ∈ Icc 0 w, θL (-vStar,t)-θ0 (-vStar,t)=lam*t^5 := by
    intro t ht
    exact theta_bar_cone_shift hΛ hvStar hm0 hD₀Dom lam hm BP_RED.2.2.1
      ⟨ht.1,ht.2.trans (hwp.trans (hvp.trans hv0v1))⟩
  constructor
  · intro Q hQE hQD hQ q hq
    exact bpPert_theta_difference_transport hs0 hsL hQE hQD hQ hq.2
      (hr0 q hq.1) (hrl q hq.1) (hrv0 q hq.1).ne' (hrvL q hq.1).ne'
  · intro q hq
    let S := Icc (-vStar) q.1 ×ˢ Icc 0 q.2
    have hSK : S ⊆ K := fun z hz => ⟨⟨hz.1.1,hz.1.2.trans hq.1.2⟩,hz.2.1,hz.2.2.trans hq.2.2⟩
    have htrace : ∀ t ∈ Icc 0 q.2,
        θL (q.1,t)-θ0 (q.1,t)=Real.exp (bL (q.1,t))*(lam*t^5+
          ∫ s in (-vStar)..q.1, err (s,t)*Real.exp (-bL (s,t))) := by
      intro t ht
      have hline := fun s hs => hSK (show (s,t) ∈ S from ⟨hs,ht⟩)
      exact BpChainB.bpPertLoc_theta_representation 5 hsL hs0 hq.1.1
        (fun s hs => hKD (hline s hs)) (fun s hs => hKE (hline s hs))
        (fun s hs => hrl _ (hline s hs)) (fun s hs => hr0 _ (hline s hs))
        (fun s hs => (hrvL _ (hline s hs)).ne') (fun s hs => (hrv0 _ (hline s hs)).ne')
        (hshift t ⟨ht.1,ht.2.trans hq.2.2⟩)
    have hgeom := hGeo q hq
    have hB : ∀ z ∈ K, b z.1 ≤ bL z := fun z hz => (hGeo z hz).2.2.2.2.2.2.2.1
    have hsmallB : ∀ z ∈ K, bL z ≤ b z.1+z.2^(1/4 : ℝ) := by
      intro z hz
      have hh := (hGeo z hz).2.2.2.2.2.1.trans (hGeo z hz).2.2.2.2.2.2.1
      linarith [(abs_le.mp hh).2]
    have hheight : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1,hq.2.2.trans (hwp.trans (hvp.trans hv01))⟩
    have hrem := bpPert_theta_remainder (p := 5) (lam := lam) (a := -vStar) (u := q.1)
      (v := q.2) (b := b q.1) (f := fun z => θL z-θ0 z) (bl := bL) (err := err) (b0 := b)
      (Cb := BpChainB.Cb 5 (-Λ) vStar A) hq.1.1 hheight
      ((htLc.sub ht0c).mono hSK) (hbLc.mono hSK) (herrc.mono hSK)
      (hbc.mono (Icc_subset_Icc_right hq.1.2)) (fun z hz => hB z (hSK hz))
      (fun t ht => (hsmallB (q.1,t) (hSK ⟨⟨hq.1.1,le_rfl⟩,ht⟩)).trans
        (by linarith [Real.rpow_le_one ht.1 (ht.2.trans hheight.2) (by norm_num : (0 : ℝ) ≤ 1/4)]))
      htrace (by simpa only [BpChainB.errorIntegral,BpChainB.coneB,err,b,A,ΩBg,rBg,E0,ΩB,rB,DB,
        Bpx292.barB,Bpx292.barG,Nat.cast_ofNat,show (2 : ℝ)*5=10 by norm_num] using
        (hErr q hq).1.trans (hErr q hq).2)
    have hS7 := (hsmall.2.2.2.2.2 q.2 ⟨hq.2.1,hq.2.2.trans hwp⟩).2.2.2.2.2.2.1
    have hB4 := bpPert_improveA3_B4_absorb (p := 5) (lam := lam) (b := b q.1) (by norm_num) hq.2.1 hS7
    have hfU := (htLc.sub ht0c).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hSK ⟨⟨hq.1.1,le_rfl⟩,ht⟩)
    have hbU := hbLc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hSK ⟨⟨hq.1.1,le_rfl⟩,ht⟩)
    have henergy := bpPert_theta_energy_improved (p := 5) (by norm_num) hheight
      (show 0 ≤ Real.exp 2*BpChainB.Cb 5 (-Λ) vStar A by positivity [BpChainB.cb_pos 5 hL hvStar.1 hA])
      hfU hbU (fun t ht => hsmallB (q.1,t) (hSK ⟨⟨hq.1.1,le_rfl⟩,ht⟩)) hrem hS7
    refine ⟨htrace q.2 ⟨hq.2.1,le_rfl⟩,?_,?_,?_⟩
    · have heq : (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)-Real.exp (bL (q.1,t))*(θL (-vStar,t)-θ0 (-vStar,t))|^2) =
          ∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)-Real.exp (bL (q.1,t))*(lam*t^5)|^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hq.2.1] at ht
        dsimp only
        rw [hshift t ⟨ht.1,ht.2.trans hq.2.2⟩]
      rw [heq]
      simpa only [Nat.cast_ofNat,show (2 : ℝ)*5=10 by norm_num] using hrem
    · simpa only [Nat.cast_ofNat,show (2 : ℝ)*5=10 by norm_num] using hB4
    · exact henergy

end CriticalCollapse.BpChainC
