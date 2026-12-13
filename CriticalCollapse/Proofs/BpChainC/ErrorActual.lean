module

public import CriticalCollapse.Proofs.BpChainC.BackgroundBlueshift
public import CriticalCollapse.Proofs.BpChainC.BackgroundGeometry
public import CriticalCollapse.Proofs.BpChainC.LocalActualExact
public import CriticalCollapse.Proofs.BpChainB.RefinedSource
public import CriticalCollapse.Proofs.BpChainC.ErrorSourceAssembly

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-PERT-b,: the full
error estimate on the actual barred bootstrap rectangle. Refined estimates,
all three integrated error terms, and matching data are proved internally.
The complete BP-BG input is retained with its source cutoff and clauses. -/
theorem bpPertB_error_background_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1))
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
      BpChainB.errorIntegral (-Λ) (-vStar) E0 DB ΩBg rBg (barPull r0 vStar φ0Dev)
        ΩB rB (barPull r0 vStar φ) q ≤
        BpChainB.Cb p (-Λ) vStar A*q.2^(9/10 : ℝ)*lam^2*q.2^(2*p+3/2 : ℝ) ∧
      BpChainB.Cb p (-Λ) vStar A*q.2^(9/10 : ℝ)*lam^2*q.2^(2*p+3/2 : ℝ) ≤
        BpChainB.Cb p (-Λ) vStar A*lam^2*q.2^(2*p+3/2 : ℝ) := by
  classical
  dsimp only
  intro BP_BG hKP hKD hBootstrap
  let E0 := barD r0 vStar D₀
  let DB := barD r0 vStar D
  let rBg := barPull r0 vStar r0
  let rB := barPull r0 vStar r
  let ΩBg := barO r0 vStar Ω0
  let ΩB := barO r0 vStar Ω2
  let K := Icc (-vStar) uTop ×ˢ Icc 0 w
  let A := ΩBg (-vStar,0)
  let vp := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
  let v0 := sourceV0 Λ R vStar r0 Ω0 vGamma
  let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
  have red := bpRed_background hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have bs := bpBs_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  have geo := bpPert_improveA0A2A1_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom
    hNotrap hBlowup hMass lam _hlam hm vGamma hvGamma uTop w huTop hw BP_BG hKP hKD hBootstrap
  have hA : 0 < A := (bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm red.2.2.2).2.2
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hv1 : 0 < 2*R-vStar := by linarith [hvStar.2]
  have hsmall := BpChainB.bpPert_smallness_source (p := p) hpExp hL hvStar.1 hA hv1 hvGamma
  have hwp : w ≤ vp := (hKP (show (-vStar,w) ∈ K from ⟨⟨le_rfl,huTop.1⟩,hw,le_rfl⟩)).2.2.1.trans (min_le_left _ _)
  have hvp : vp ≤ v0 := min_le_left _ _
  have hv01 : v0 ≤ 1 := min_le_left _ _
  have hv0v1 : v0 ≤ 2*R-vStar := (min_le_right _ _).trans (min_le_left _ _)
  have hv0U : v0 ≤ vStar/2000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE := bar_background_domain hΛ hvStar hm0 hD₀Dom
  have hKE : K ⊆ E0 := by
    intro q hq
    change q ∈ barD r0 vStar D₀
    rw [hE]
    exact ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans (hwp.trans (hvp.trans hv0v1))⟩
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have h00 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := h00.symm ▸ hm0
  have hs0 := BpChainA.solution_two_of_three
    (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0).1
  have hs := BpChainA.solution_two_of_three
    (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm red.2.2.1).1
  have hKP0 : ∀ q ∈ K, q ∈ BpChainB.backgroundRegion (-vStar) v0
      (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0) := by
    have hi := BpChainB.perturbationRegion_subset (p := p) (lam := lam) (u0 := -vStar)
      (b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0))
      (gamma := fun u => barG r0 vStar D₀ Ω0 r0 (u,0))
      (s := barS Λ r0 vStar D₀ Ω0 r0) hpExp hvp hv01
      (min_le_right 1 _) (hsmall.1.le.trans hsmall.2.1)
    intro q hq
    apply hi
    exact hKP hq
  have hrl : ∀ q ∈ K, 0 < rB q := fun q hq =>
    (half_pos (abs_pos.mpr (hq.1.2.trans_lt huTop.2).ne)).trans_le (geo q hq).1.1
  have hr0 : ∀ q ∈ K, 0 < rBg q := fun q hq =>
    (half_pos (abs_pos.mpr (hq.1.2.trans_lt huTop.2).ne)).trans_le (BP_BG q (hKP0 q hq)).1.1
  have exacts := bpPertLoc_actual_exact hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup
    lam hm huTop ⟨hw,hwp.trans (hvp.trans hv0v1)⟩ hKD hrl hr0
    (fun q hq => (hBootstrap q hq).1)
  have norm0 : ∀ u ∈ Ico (-vStar) 0, rBg (u,0) = -u/2 := by
    intro u hu
    have line0 : ∀ t ∈ Ico 0 vStar, (t,vStar) ∈ D₀ ∧ Ω0 (t,vStar)=Ω0 (t,vStar) ∧
        r0 (t,vStar)=r0 (t,vStar) ∧ φ0Dev (t,vStar)=φ0Dev (t,vStar) := by
      intro t ht
      exact ⟨by rw [hD₀Dom]; exact ⟨⟨ht.1,ht.2.le,hvStar.2.le⟩,ht.2⟩,rfl,rfl,rfl⟩
    have hh := ((bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm00 line0).1 u hu).2
    change barPull r0 vStar r0 (u,0) = -u/2
    linarith only [hh]
  have hs0' : IsDoubleNullSolution 2 (-(-Λ)) (Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar)) ΩBg rBg (barPull r0 vStar φ0Dev) := by
    simpa only [neg_neg,← hE] using hs0
  have hs' : IsDoubleNullSolution 2 (-(-Λ)) DB ΩB rB (barPull r0 vStar φ) := by
    simpa only [neg_neg] using hs
  have hS8 : 330000*(-Λ)*A*vStar*vp ≤ 1 := by
    exact (hsmall.2.2.2.2.2 vp ⟨hsmall.2.2.2.1.le,le_rfl⟩).2.2.2.2.2.2.2.2.1
  have result := BpChainC.bpPertB_source_assembled_of_inputs (lam := lam) (epsPrime := epsPrime) hpExp hL hA huTop hw
    (hwp.trans (hvp.trans hv0v1)) hvp hv01
    (by simpa only [abs_neg,abs_of_pos hvStar.1] using hv0U)
    ⟨hsmall.1.le,hsmall.2.2.1⟩ hsmall.2.1
    (by simpa only [abs_neg,abs_of_pos hvStar.1] using hS8)
    DB ΩBg rBg (barPull r0 vStar φ0Dev) ΩB rB (barPull r0 vStar φ) hs0' hs' hKD norm0
  simp only [abs_neg,abs_of_pos hvStar.1] at result
  rw [← hE] at result
  apply result hKP (fun q hq => (hBootstrap q hq).1)
    (fun q hq => by simpa only [sq_abs,barTheta,barB,BpChainB.coneB,barG,DB,rB,E0,ΩBg,rBg] using (hBootstrap q hq).2.2.2)
    (fun q hq => ⟨(geo q hq).2.1.2,(geo q hq).2.2.1.2⟩)
  · simp only [BpChainB.coneB,barB,BpChainB.coneS,barS,barG,neg_neg,abs_neg,abs_of_pos hvStar.1] at bs ⊢
    exact ⟨bs.1,bs.2.1,bs.2.2.1,bs.2.2.2.1.1,bs.2.2.2.1.2,
      fun u hu => ⟨bs.2.2.2.2.1.1 u hu,bs.2.2.2.2.1.2.2 u hu⟩,
      bs.2.2.2.2.1.2.1,bs.2.2.2.2.2.1,bs.2.2.2.2.2.2.1,bs.2.2.2.2.2.2.2.1,bs.2.2.2.2.2.2.2.2⟩
  · intro q hq
    have hq' : q ∈ BpChainB.backgroundRegion (-vStar) v0
      (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0) := hq
    simp only [neg_neg] at *
    obtain ⟨hr,hd,hb,hdv,hmass,hg,hen,hen2,hflux⟩ := BP_BG q hq'
    refine ⟨⟨hr,hd,hb,hdv⟩,hmass,hg,⟨hen,hen2⟩,?_⟩
    let P0 := BpChainB.backgroundRegion (-vStar) v0 (sourceEps5 Λ vStar r0 Ω0)
      (barS Λ r0 vStar D₀ Ω0 r0)
    change (∫ t in q.1..0, {t : ℝ | (t,q.2) ∈ P0}.indicator
      (fun t => |t| *(barG r0 vStar D₀ Ω0 r0 (t,0))⁻¹ *
        (partialU E0 (barPull r0 vStar φ0Dev) (t,q.2))^2) t) ≤ 50*(-Λ)*q.1^2
    convert hflux using 1
    apply intervalIntegral.integral_congr
    intro t ht
    change (if (t,q.2) ∈ P0 then |t| *(barG r0 vStar D₀ Ω0 r0 (t,0))⁻¹ *
        (partialU E0 (barPull r0 vStar φ0Dev) (t,q.2))^2 else 0) =
      |t| *(barG r0 vStar D₀ Ω0 r0 (t,0))⁻¹ *
        (if (t,q.2) ∈ P0 then |partialU E0 (barPull r0 vStar φ0Dev) (t,q.2)|^2 else 0)
    split_ifs <;> simp only [sq_abs,mul_zero]

  · exact exacts

end CriticalCollapse.BpChainC.General
