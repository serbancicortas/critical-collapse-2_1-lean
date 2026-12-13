module

public import CriticalCollapse.Proofs.BpChainB.IncomingLinearisation
public import CriticalCollapse.Proofs.BpChainB.OutgoingLinearisation
public import CriticalCollapse.Proofs.BpChainB.GronwallSystem

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- Graph node BP-PERT-LOC#gronwall-linearisation: all five source estimates with a single finite positive constant
chosen on the fixed rectangle. The full exact-representations predecessor
is the only open input; all compact bounds and both linearised inequalities
are proved, and the landed integral Gronwall theorem is instantiated. -/
theorem bpPertLoc_gronwallLinearisation_of_inputs {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {p : ℕ} {L u0 uTop vTop rho lam : ℝ}
    (hL : 0 < L)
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
    ∃ C : ℝ, 0 < C ∧
      (∀ q ∈ R, |perturbationError L E D O0 r0 phi0 Ol rl phil q| ≤
        C * localZ u0 uTop E D O0 r0 phi0 Ol rl phil q.2) ∧
      ∀ v ∈ Icc 0 vTop,
        localX u0 uTop E D r0 phi0 rl phil v ≤ C * (|lam| *v^p + localZ u0 uTop E D O0 r0 phi0 Ol rl phil v) ∧
        localZ u0 uTop E D O0 r0 phi0 Ol rl phil v ≤
          C * ∫ t in (0 : ℝ)..v, (|lam| *t^p + localZ u0 uTop E D O0 r0 phi0 Ol rl phil t) ∧
        localZ u0 uTop E D O0 r0 phi0 Ol rl phil v ≤
          C*|lam| *v^(p+1)*Real.exp (C*v)/(p+1) ∧
        localX u0 uTop E D r0 phi0 rl phil v ≤ C*|lam| *v^p := by
  dsimp only
  intro hBPExact
  obtain ⟨A,hA,hIn⟩ := bpPertLoc_incoming_linearisation hL hl hb hu hvTop hrho
    hKD hKE hrvl hrv0 hrl hr0 hBPExact
  obtain ⟨B,hB,hOut⟩ := bpPertLoc_outgoing_linearisation hl hb hu hvTop hrho
    hKD hKE hrvl hrv0 hrl hr0 hBPExact
  obtain ⟨E0,hE,hErr⟩ := bpPertLoc_error_linearisation hl hb hu hvTop hrho hKD hKE
    (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne') hrl hr0
  have hmax := bpPertLoc_maxima hl hb hu hKD hKE
    (fun q hq => (hrvl q hq).ne') (fun q hq => (hrv0 q hq).ne')
  obtain ⟨C,hC,hCE,hbounds⟩ := linearised_system_bounds p hA.le hB.le hE.le hvTop
    hmax.1 hmax.2.1 (fun v hv => (hmax.2.2 v hv).1.2) hIn hOut
  exact ⟨C,hC,fun q hq => (hErr q hq).trans
    (mul_le_mul_of_nonneg_right hCE (hmax.2.2 q.2 hq.2).1.2),hbounds⟩

end CriticalCollapse.BpChainB
