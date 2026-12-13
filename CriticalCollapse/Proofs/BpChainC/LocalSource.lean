module

public import CriticalCollapse.Proofs.BpChainC.LocalActualEstimates
public import CriticalCollapse.Proofs.BpChainC.LocalGammaHeight
public import CriticalCollapse.Proofs.BpChainC.LocalBootstrapStart
public import CriticalCollapse.Proofs.BpChainC.BackgroundBlueshift

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- Graph node BP-PERT-LOC,: the complete
local order and bootstrap-start conclusion in the actual barred maximal
development. The regular rectangle, all six representations and the four
local estimates are proved internally, with no predecessor hypothesis. -/
theorem bpPertLoc_background {p : ℕ} (hp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1))
    (lam : ℝ) (hlam : lam ≠ 0)
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r phi) :
    let DB := barD r0 vStar D
    let E0 := barD r0 vStar D₀
    let rB := barPull r0 vStar r
    let rBg := barPull r0 vStar r0
    let γL := barG r0 vStar D O r
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let θL := barTheta r0 vStar D r phi
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
    let bL := barB Λ r0 vStar D O r
    let K := fun uTop w : ℝ => Icc (-vStar) uTop ×ˢ Icc 0 w
    ∀ uTop ∈ Ico (-vStar) 0,
      ∃ sigma ∈ Ioc (0 : ℝ) (2*R-vStar), ∃ CK : ℝ,
        K uTop sigma ⊆ DB ∧
        (∀ q ∈ K uTop sigma, 0 < partialV DB rB q ∧ 0 < partialV E0 rBg q) ∧
        (∀ q ∈ K uTop sigma,
          |rB q-rBg q|+|γL q-γ0 q|+|partialU DB rB q-partialU E0 rBg q|+
            |Real.sqrt (rB q)*partialU DB (barPull r0 vStar phi) q-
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
            (∫ t in (0 : ℝ)..q.2, |θL (q.1,t)-θ0 (q.1,t)|^2) ≤ 10*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := by
  dsimp only
  intro uTop huTop
  obtain ⟨sigma,hsigma,hKD,hKE,hreg,CK,hCK,omega,hest⟩ :=
    bpPertLoc_actual_estimates hp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup lam hm hlam huTop
  have red := bpRed_background hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have hs := BpChainA.solution_two_of_three (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm red.2.2.1).1
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have h00 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := h00.symm ▸ hm0
  have hs0 := BpChainA.solution_two_of_three (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0).1
  have matching := bpPertLoc_incoming_matching hΛ hvStar hm0 hD₀Dom hNotrap hBlowup lam hm
  let K := Icc (-vStar) uTop ×ˢ Icc 0 sigma
  let gamma := barG r0 vStar D O r
  let gamma0 := fun u => barG r0 vStar D₀ Ω0 r0 (u,0)
  let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
  have hrl : ∀ q ∈ K, 0 < barPull r0 vStar r q := by
    intro q hq
    have hh := matching q.1 ⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩
    have hprim := Energy2.integral_partialV_segment hs.2.1
      (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 (barPull r0 vStar r) (barD r0 vStar D))
      (a := 0) (b := q.2) (u := q.1)
      (by simpa only [uIcc_of_le hq.2.1] using (show ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ barD r0 vStar D from
        fun t ht => hKD ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩))
    have hi := intervalIntegral.integral_nonneg (μ := volume) hq.2.1
      (fun t ht => (hreg (q.1,t) ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩).1.le)
    rw [hprim,hh.2.1] at hi
    linarith [huTop.2,hq.1.2]
  obtain ⟨G,hG,hheight⟩ := bpPertLoc_gamma_height (L := -Λ)
    (by simpa only [neg_neg] using hs) hsigma.1.le hKD hrl (fun q hq => (hreg q hq).1)
  have hgrowth : ∀ q ∈ K, |gamma q-gamma0 q.1| ≤ G*q.2 := by
    intro q hq
    have hh := hheight q hq
    change |gamma q-barG r0 vStar D O r (q.1,0)| ≤ G*q.2 at hh
    rwa [(matching q.1 ⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩).2.2.2.1] at hh
  have hgammaC := BpChainB.gamma_continuousOn (L := -Λ)
    (by simpa only [neg_neg] using hs0) hKE (fun q hq => (hreg q hq).2.ne')
  have htrace : ∀ u ∈ Icc (-vStar) uTop, (u,(0 : ℝ)) ∈ K := fun u hu => ⟨hu,le_rfl,hsigma.1.le⟩
  have hgc : ContinuousOn gamma0 (Icc (-vStar) uTop) :=
    hgammaC.comp (continuous_id.prodMk continuous_const).continuousOn htrace
  have hbc : ContinuousOn b (Icc (-vStar) uTop) := by
    change ContinuousOn (fun u => ∫ t in (-vStar)..u,
      ((-Λ)/2)*barPull r0 vStar r0 (t,0)*barG r0 vStar D₀ Ω0 r0 (t,0)) (Icc (-vStar) uTop)
    exact Ext.continuousOn_primitive_Icc huTop.1
      ((continuousOn_const.mul (hs0.2.2.2.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hKE (htrace t ht)))).mul hgc)
  have hgp : ∀ u ∈ Icc (-vStar) uTop, 0 < gamma0 u := by
    intro u hu
    exact div_pos (hs0.2.2.2.2.2.1 _ (hKE (htrace u hu))) (hreg _ (htrace u hu)).2
  have bs := bpBs_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  have hdv0 : ∀ u ∈ Icc (-vStar) uTop,
      partialV (barD r0 vStar D) (barPull r0 vStar r) (u,0) = (1/2)*Real.exp (-b u) := by
    intro u hu
    rw [(matching u ⟨hu.1,hu.2.trans_lt huTop.2⟩).2.2.2.2.2.2.1]
    exact bs.2.2.1 _ (hKE (htrace u hu))
  have hdvc := (DoubleNull.contDiffOn_partialV (n := 0)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.mono hKD
  have henergy : ∀ q ∈ K, ∃ w : ℝ,
      (∫ t in (0 : ℝ)..q.2, |barTheta r0 vStar D r phi (q.1,t)-barTheta r0 vStar D₀ r0 φ0Dev (q.1,t)|^2) =
        lam^2*Real.exp (2*b q.1)*q.2^(2*p+1)*((1/((2*p+1 : ℕ) : ℝ))+w) ∧ |w| ≤ CK*q.2 := by
    intro q hq
    refine ⟨omega q,?_,(hest q hq).2.2.2.2⟩
    simpa only [sq_abs,b,barB,BpChainB.coneB,barG] using (hest q hq).2.2.2.1
  obtain ⟨sigmaPrime,hsP,hboot⟩ := bpPertLoc_bootstrap_start huTop.1 huTop.2 hsigma.1 hCK.le
    hdvc hbc hgc hgp hdv0 (fun q hq => (hreg q hq).1) hgrowth henergy
  refine ⟨sigma,⟨hsigma.1,hsigma.2.trans (min_le_right _ _)⟩,CK,hKD,hreg,?_,sigmaPrime,hsP,?_,hboot⟩
  · intro q hq
    obtain ⟨h1,h2,h3,h4,h5⟩ := hest q hq
    refine ⟨h1,h2,?_,omega q,?_,h5⟩
    · simpa only [mul_assoc,barB,BpChainB.coneB,barG] using h3
    · simpa only [sq_abs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,barB,BpChainB.coneB,barG] using h4
  · exact fun q hq => hKD ⟨hq.1,hq.2.1,hq.2.2.trans hsP.2⟩

end CriticalCollapse.BpChainC.General
