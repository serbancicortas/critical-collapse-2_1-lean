module

public import CriticalCollapse.Proofs.BpChainB.LocalEnergySource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC(a-d),: every local analytic
estimate on the fixed compact regular rectangle, with a single constant and
the exact energy coefficient. This is the fixed-rectangle part of the node;
constructing that rectangle in the transformed maximal development and the
bootstrap consequence remain separate source obligations. -/
theorem bpPertLoc_estimates_of_inputs {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {p : ℕ} {L u0 uTop vTop rho lam : ℝ}
    (hL : 0 < L) (hlam : lam ≠ 0) (hsigma : vTop ≤ 1)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ uTop) (hvTop : 0 ≤ vTop) (hrho : 0 < rho)
    (hKD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D)
    (hKE : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ E)
    (hrvl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV D rl q)
    (hrv0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, 0 < partialV E r0 q)
    (hrl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, rho ≤ rl q)
    (hr0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 vTop, rho ≤ r0 q) :
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E O0 r0
    let gl := renormLapse D Ol rl
    let theta0 := renormDvPhi E r0 phi0
    let thetal := renormDvPhi D rl phil
    let bl := coneB L u0 D Ol rl
    ∀ (hBPExact : (∀ q ∈ R,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in u0..q.1, perturbationError L E D O0 r0 phi0 Ol rl phil (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV D rl q / partialV E r0 q = Real.exp (-(L / 2) * ∫ t in u0..q.1,
        (rl (t,q.2) * gl (t,q.2) - r0 (t,q.2) * g0 (t,q.2))) ∧
      rl q - r0 q = (∫ t in (0 : ℝ)..q.2, (partialV D rl (q.1,t) - partialV E r0 (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV D rl (q.1,t) - theta0 (q.1,t) ^ 2 * partialV E r0 (q.1,t))) ∧
      partialU D rl q - partialU E r0 q = (∫ t in (0 : ℝ)..q.2,
        (-(L / 2) * rl (q.1,t) * gl (q.1,t) * partialV D rl (q.1,t) -
          (-(L / 2) * r0 (q.1,t) * g0 (q.1,t) * partialV E r0 (q.1,t)))) ∧
      Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q =
        -(∫ t in (0 : ℝ)..q.2, (partialU D rl (q.1,t) * partialV D rl (q.1,t) * thetal (q.1,t) / (2 * rl (q.1,t)) -
          partialU E r0 (q.1,t) * partialV E r0 (q.1,t) * theta0 (q.1,t) / (2 * r0 (q.1,t))))) ∧
      ∀ v ∈ Icc 0 vTop, rl (u0,v) - r0 (u0,v) = 0 ∧
        partialV D rl (u0,v) - partialV E r0 (u0,v) = 0 ∧ thetal (u0,v) - theta0 (u0,v) = lam * v ^ p),
    ∃ C : ℝ, 0 < C ∧ ∃ omega : ℝ × ℝ → ℝ, ∀ q ∈ R,
      |rl q-r0 q|+|gl q-g0 q|+|partialU D rl q-partialU E r0 q|+
        |Real.sqrt (rl q)*partialU D phil q-Real.sqrt (r0 q)*partialU E phi0 q| ≤
          C*|lam| *q.2^(p+1) ∧
      |thetal q-theta0 q|+|partialV D rl q-partialV E r0 q| ≤ C*|lam| *q.2^p ∧
      |thetal q-theta0 q-Real.exp (bl q)*lam*q.2^p| ≤ C*|lam| *q.2^(p+1) ∧
      (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) =
        lam^2*Real.exp (2*coneB L u0 E O0 r0 (q.1,0))*q.2^(2*p+1)*
          (1/((2*p+1 : ℕ) : ℝ)+omega q) ∧
      |omega q| ≤ C*q.2 := by
  dsimp only
  intro hBPExact
  obtain ⟨G,hG,hErr,hGr⟩ := bpPertLoc_gronwallLinearisation_of_inputs hL hl hb hu hvTop hrho hKD hKE hrvl hrv0 hrl hr0 hBPExact
  obtain ⟨T,hT,hTheta⟩ := bpPertLoc_theta_leading_of_inputs hL hl hb hu hvTop hrho hKD hKE hrvl hrv0 hrl hr0 hBPExact
  obtain ⟨W,hW,omega,hEnergy⟩ := bpPertLoc_energy_of_inputs hL hlam hsigma hl hb hu hvTop hrho hKD hKE hrvl hrv0 hrl hr0 hBPExact
  let A := G*Real.exp (G*vTop)
  let C := 1+A+G+T+W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCA : A ≤ C := by dsimp [C]; linarith only [hG,hT,hW]
  have hCG : G ≤ C := by dsimp [C]; linarith only [hA,hT,hW]
  have hCT : T ≤ C := by dsimp [C]; linarith only [hA,hG,hW]
  have hCW : W ≤ C := by dsimp [C]; linarith only [hA,hG,hT]
  have hmax := bpPertLoc_maxima hl hb hu hKD hKE (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne')
  refine ⟨C,hC,omega,?_⟩
  intro q hq
  have hv := hq.2.1
  have hpoint := (hmax.2.2 q.2 hq.2).2 q.1 hq.1
  have hz := (hGr q.2 hq.2).2.2.1
  have hdiv := div_le_self (show 0 ≤ G*|lam| *q.2^(p+1)*Real.exp (G*q.2) by positivity)
    (show (1 : ℝ) ≤ (p : ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg p))
  have he := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.2.2 hG.le))
    (show 0 ≤ G*|lam| *q.2^(p+1) by positivity)
  have ha := mul_le_mul_of_nonneg_right hCA (show 0 ≤ |lam| *q.2^(p+1) by positivity)
  have hsum : |rl q-r0 q|+|renormLapse D Ol rl q-renormLapse E O0 r0 q|+
      |partialU D rl q-partialU E r0 q|+
      |Real.sqrt (rl q)*partialU D phil q-Real.sqrt (r0 q)*partialU E phi0 q| ≤ C*|lam| *q.2^(p+1) := by
    have hh := hpoint.2
    dsimp only [A] at ha
    nlinarith only [hh,hz,hdiv,he,ha]
  refine ⟨hsum,?_,?_,(hEnergy q hq).1,?_⟩
  · exact hpoint.1.trans ((hGr q.2 hq.2).2.2.2.trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hCG (show 0 ≤ |lam| *q.2^p by positivity)]))
  · exact (hTheta q hq).1.trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hCT (show 0 ≤ |lam| *q.2^(p+1) by positivity)])
  · exact (hEnergy q hq).2.trans (mul_le_mul_of_nonneg_right hCW hv)

end CriticalCollapse.BpChainB
