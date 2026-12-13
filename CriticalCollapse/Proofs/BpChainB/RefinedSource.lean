module

public import CriticalCollapse.Proofs.BpChainB.DuPhiSource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-PERT-a: all six
source conclusions with absorption and both scalar/radius derivative steps
proved internally. Only the complete BP-BS, BP-BG and exact-representation
predecessor conclusions remain open. -/
theorem bpPertA_source_of_inputs {p : ℕ} (hp : 2 ≤ p)
    {L u0 uTop vTop v1 A lam epsPrime vp v0 : ℝ}
    (hL : 0 < L) (hA : 0 < A) (huTop : uTop ∈ Ico u0 0)
    (hvTop : 0 ≤ vTop) (hv1 : vTop ≤ v1)
    (hvp : vp ≤ v0) (hv0 : v0 ≤ 1) (hv0U : v0 ≤ |u0|/2000)
    (heps : epsPrime ∈ Icc 0 1) (heps5 : epsPrime ≤ backgroundEps5 L A)
    (hS8 : 330000*L*A*|u0| *vp ≤ 1)
    (D : Set (ℝ × ℝ)) (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ)
    (hb : IsDoubleNullSolution 2 (-L) (Ico u0 0 ×ˢ Icc 0 v1) O0 r0 phi0)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hRD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D)
    (hnorm : ∀ u ∈ Ico u0 0, r0 (u,0) = -u/2) :
    let E := Ico u0 0 ×ˢ Icc 0 v1
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let U := |u0|
    let g0 := renormLapse E O0 r0
    let gl := renormLapse D Ol rl
    let theta0 := renormDvPhi E r0 phi0
    let thetal := renormDvPhi D rl phil
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB L u0 E O0 r0 (u,0)
    let bl := coneB L u0 D Ol rl
    let s := coneS L u0 E O0 r0
    let x := coneX u0 E O0 r0
    let Theta := thetaIntegralDifference E D r0 phi0 rl phil
    let P := backgroundRegion u0 v0 (backgroundEps5 L A) s
    let Pl := perturbationRegion p u0 lam epsPrime vp b gamma s
    ∀ (hRPl : R ⊆ Pl)
      (hH1 : ∀ q ∈ R, 0 < partialV D rl q)
      (hH2 : ∀ q ∈ R, (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1))
      (hH3 : ∀ q ∈ R, gl q ≤ 2*gamma q.1 ∧ |partialU D rl q| ≤ 1)
    (hBPBs : (∀ q ∈ E, 1 ≤ hawkingMass (-L) E O0 r0 q ∧ hawkingMass (-L) E O0 r0 q ≤ 1 + L * r0 q ^ 2) ∧
      (∀ u ∈ Ico u0 0, 8 / (L * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E r0 q = (1 / 2 : ℝ) * Real.exp (-coneB L u0 E O0 r0 q)) ∧
      AntitoneOn (fun u => O0 (u, 0)) (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, Real.exp (-b u) * gamma u = 2 * O0 (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * A) ∧
      (∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / u0) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) ∧
      MonotoneOn s (Ico u0 0) ∧ MonotoneOn b (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) =
        (4 / L) * (Real.exp (b u) - 1)))
    (hBPBg : ∀ q ∈ P,
      ((|q.1| / 2 ≤ r0 q ∧ r0 q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU E r0 q| ∧ |partialU E r0 q| ≤ 1) ∧
        |coneB L u0 E O0 r0 q - b q.1| ≤ Real.log 2 ∧
        Real.exp (-b q.1) / 4 ≤ partialV E r0 q ∧ partialV E r0 q ≤ Real.exp (-b q.1)) ∧
      ((hawkingMass (-L) E O0 r0 q - hawkingMass (-L) E O0 r0 (q.1,0)) / (L * r0 q ^ 2) ≤
        r0 q / r0 (q.1,0) - 1 ∧ r0 q / r0 (q.1,0) - 1 ≤ 200 * q.2 * |q.1| / u0 ^ 2) ∧
      (gamma q.1 ≤ renormLapse E O0 r0 q ∧ renormLapse E O0 r0 q ≤ Real.exp (1 / 2) * gamma q.1) ∧
      (((∫ t in (0 : ℝ)..q.2, renormDvPhi E r0 phi0 (q.1,t) ^ 2 * partialV E r0 (q.1,t)) ≤
          10000 * L * q.2 * |q.1| * Real.exp (-b q.1) * gamma q.1) ∧
        (∫ t in (0 : ℝ)..q.2, renormDvPhi E r0 phi0 (q.1,t) ^ 2) ≤ 40000 * L * q.2 * |q.1| * gamma q.1) ∧
      (∫ t in q.1..0, {t : ℝ | (t,q.2) ∈ P}.indicator
        (fun t => |t| * (gamma t)⁻¹ * (partialU E phi0 (t,q.2)) ^ 2) t) ≤ 50 * L * q.1 ^ 2)
    (hBPExact : (∀ q ∈ R,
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
    ∀ q ∈ R,
      |partialV D rl q - partialV E r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 1) ∧
      (|gl q - g0 q| ≤ 2 * gamma q.1 * Theta q ∧
        Theta q ≤ 2100 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.sqrt (|q.1| * gamma q.1) +
          100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (b q.1)) ∧
      |rl q - r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 2) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 2) ∧
      |partialU D rl q - partialU E r0 q| ≤
        K41 L U A * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1 / 2) * |q.1| ^ (1 / 2 : ℝ) * gamma q.1 +
          K42 L U * lam ^ 2 * q.2 ^ (2 * p + 1) * gamma q.1 ∧
      |Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q| ≤
        K5 L U A * |lam| * |q.1|⁻¹ * q.2 ^ (p + 1) ∧
      Real.exp (-b q.1) * |rl q * gl q - r0 q * g0 q| ≤
        2 * M1 L * |lam| * q.2 ^ (p + 2) * gamma q.1 * Real.exp (-2 * b q.1) * x q.1 +
        400 * lam ^ 2 * q.2 ^ (2 * p + 2) * gamma q.1 * Real.exp (-b q.1) +
        4200 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) *
          (|q.1| * gamma q.1) ^ (3 / 2 : ℝ) +
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1 := by
  dsimp only
  intro hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hAbs := bpPertA_absorption_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hDuR := bpPertA_duR_assembled_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hBPDuPhi := bpPertA_duPhi_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 hv0U heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  exact bpPertA_of_inputs p L u0 A lam (Ico u0 0 ×ˢ Icc 0 v1) D (Icc u0 uTop ×ˢ Icc 0 vTop)
    O0 r0 phi0 Ol rl phil hAbs hDuR hBPDuPhi

end CriticalCollapse.BpChainB
