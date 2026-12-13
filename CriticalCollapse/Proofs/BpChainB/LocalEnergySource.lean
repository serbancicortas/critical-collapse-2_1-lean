module

public import CriticalCollapse.Proofs.BpChainB.LocalThetaLeading
public import CriticalCollapse.Proofs.BpChainB.LocalEnergyExpansion

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC(d),: the actual theta-difference
energy has the exact background coefficient and one uniform O(v) omega on K.
All remainder estimates and the background-cone identification are proved
from solution regularity and the complete exact-representations conclusion. -/
theorem bpPertLoc_energy_of_inputs {D E : Set (ℝ × ℝ)}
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
      (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) =
        lam^2*Real.exp (2*coneB L u0 E O0 r0 (q.1,0))*q.2^(2*p+1)*
          (1/((2*p+1 : ℕ) : ℝ)+omega q) ∧
      |omega q| ≤ C*q.2 := by
  dsimp only
  intro hBPExact
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  let theta := fun q => renormDvPhi D rl phil q-renormDvPhi E r0 phi0 q
  let b := fun u => coneB L u0 E O0 r0 (u,0)
  obtain ⟨T,hT,hleading⟩ := bpPertLoc_theta_leading_of_inputs hL hl hb hu hvTop hrho hKD hKE hrvl hrv0 hrl hr0 hBPExact
  obtain ⟨B,hB,hbounds⟩ := local_cone_bounds hL.le hb hu hvTop hKE hrv0
    (fun q hq => hrho.le.trans (hr0 q hq))
  have htc : ContinuousOn theta R := (theta_continuousOn hl hKD (fun q hq => (hrvl q hq).ne')).sub
    (theta_continuousOn hb hKE (fun q hq => (hrv0 q hq).ne'))
  have hslices : ∀ u ∈ Icc u0 uTop, ∃ omega : ℝ → ℝ, ∀ v ∈ Icc 0 vTop,
      (∫ t in (0 : ℝ)..v, theta (u,t)^2) = (Real.exp (b u)*lam)^2*v^(2*p+1)*
        (1/((2*p+1 : ℕ) : ℝ)+omega v) ∧ |omega v| ≤ (2*T+T^2)*v := by
    intro u hu'
    apply local_energy_expansion (mul_ne_zero (Real.exp_pos _).ne' hlam) hT.le ⟨hvTop,hsigma⟩
      (htc.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hu',hv⟩))
    intro t ht
    have hh := (hleading (u,t) ⟨hu',ht⟩).2
    have hb0 : 0 ≤ b u := (hbounds (u,0) ⟨hu',le_rfl,hvTop⟩).1
    have ha : |lam| ≤ |Real.exp (b u)*lam| := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp hb0)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hT.le)
      (pow_nonneg ht.1 (p+1))
    dsimp only [theta,b] at hh ⊢
    have heq : Real.exp (coneB L u0 E O0 r0 (u,0))*lam*t^p = (Real.exp (coneB L u0 E O0 r0 (u,0))*lam)*t^p := by ring
    rw [← heq]
    exact hh.trans hm
  let omega := fun q : ℝ × ℝ => if hu' : q.1 ∈ Icc u0 uTop then
    Classical.choose (hslices q.1 hu') q.2 else 0
  refine ⟨2*T+T^2+1,by positivity,omega,?_⟩
  intro q hq
  have hh := Classical.choose_spec (hslices q.1 hq.1) q.2 hq.2
  have heq : omega q = Classical.choose (hslices q.1 hq.1) q.2 := by simp only [omega,dif_pos hq.1]
  rw [← heq] at hh
  have hA : (Real.exp (b q.1)*lam)^2 = lam^2*Real.exp (2*b q.1) := by
    rw [mul_pow,← Real.exp_nat_mul]
    ring
  rw [hA] at hh
  exact ⟨hh.1,hh.2.trans (by nlinarith only [hq.2.1])⟩

end CriticalCollapse.BpChainB
