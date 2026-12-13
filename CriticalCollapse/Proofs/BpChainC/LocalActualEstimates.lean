module

public import CriticalCollapse.Proofs.BpChainC.LocalRegularBox
public import CriticalCollapse.Proofs.BpChainC.LocalActualExact

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- BP-PERT-LOC(a-d),: all four local
estimates on a regular rectangle constructed inside the actual barred
maximal development, including the exact normalized energy expansion.
The full representation input is proved internally. -/
theorem bpPertLoc_actual_estimates {p : ℕ} (hp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r phi)
    (hlam : lam ≠ 0) {uTop : ℝ} (huTop : uTop ∈ Ico (-vStar) 0) :
    let DB := barD r0 vStar D
    let EB := barD r0 vStar D₀
    let OB := barO r0 vStar O
    let rB := barPull r0 vStar r
    let phiB := barPull r0 vStar phi
    let O0B := barO r0 vStar Ω0
    let r0B := barPull r0 vStar r0
    let phi0B := barPull r0 vStar φ0Dev
    let g0 := barG r0 vStar D₀ Ω0 r0
    let gl := barG r0 vStar D O r
    let theta0 := barTheta r0 vStar D₀ r0 φ0Dev
    let thetal := barTheta r0 vStar D r phi
    let bl := BpChainB.coneB (-Λ) (-vStar) DB OB rB
    ∃ sigma ∈ Ioc (0 : ℝ) (min 1 (2*R-vStar)),
      let K := Icc (-vStar) uTop ×ˢ Icc 0 sigma
      K ⊆ DB ∧ K ⊆ EB ∧
      (∀ q ∈ K, 0 < partialV DB rB q ∧ 0 < partialV EB r0B q) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ omega : ℝ × ℝ → ℝ, ∀ q ∈ K,
      |rB q-r0B q|+|gl q-g0 q|+|partialU DB rB q-partialU EB r0B q|+
        |Real.sqrt (rB q)*partialU DB phiB q-Real.sqrt (r0B q)*partialU EB phi0B q| ≤
          C*|lam| *q.2^(p+1) ∧
      |thetal q-theta0 q|+|partialV DB rB q-partialV EB r0B q| ≤ C*|lam| *q.2^p ∧
      |thetal q-theta0 q-Real.exp (bl q)*lam*q.2^p| ≤ C*|lam| *q.2^(p+1) ∧
      (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) =
        lam^2*Real.exp (2*BpChainB.coneB (-Λ) (-vStar) EB O0B r0B (q.1,0))*q.2^(2*p+1)*
          (1/((2*p+1 : ℕ) : ℝ)+omega q) ∧
      |omega q| ≤ C*q.2 := by
  dsimp only
  obtain ⟨sigma,hsigma,rho,hrho,hKD,hKE,hregular⟩ :=
    bpPertLoc_regular_box hΛ hvStar hm0 hD₀Dom hNotrap hBlowup lam hm huTop
  have red := bpRed_background hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have hs := BpChainA.solution_two_of_three (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm red.2.2.1).1
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have h00 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := h00.symm ▸ hm0
  have hs0 := BpChainA.solution_two_of_three (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0).1
  have hrL := fun q hq => hrho.trans_le (hregular q hq).1
  have hr0 := fun q hq => hrho.trans_le (hregular q hq).2.1
  have hexact := bpPertLoc_actual_exact hp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup lam hm
    huTop ⟨hsigma.1.le,hsigma.2.trans (min_le_right _ _)⟩ hKD hrL hr0
    (fun q hq => (hregular q hq).2.2.1)
  refine ⟨sigma,hsigma,hKD,hKE,(fun q hq => (hregular q hq).2.2),?_⟩
  exact BpChainB.bpPertLoc_estimates_of_inputs (L := -Λ) (neg_pos.mpr hΛ) hlam
    (hsigma.2.trans (min_le_left _ _))
    (by simpa only [neg_neg] using hs) (by simpa only [neg_neg] using hs0)
    huTop.1 hsigma.1.le hrho hKD hKE
    (fun q hq => (hregular q hq).2.2.1) (fun q hq => (hregular q hq).2.2.2)
    (fun q hq => (hregular q hq).1) (fun q hq => (hregular q hq).2.1) hexact

end CriticalCollapse.BpChainC.General
