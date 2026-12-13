module

public import CriticalCollapse.Proofs.BpChainB.AbsorptionIncoming
public import CriticalCollapse.Proofs.BpChainB.AbsorptionClosure
public import CriticalCollapse.Proofs.BpChainB.AbsorptionRegion
public import CriticalCollapse.Proofs.BpChainB.LapseDifference
public import CriticalCollapse.Proofs.BpChainB.RadiusDifference
public import CriticalCollapse.Proofs.BpChainB.EdgeSource

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-PERT-a#absorption:
the complete single sup-absorption, including a1/a2/a3/a6, the actual T=0,
and the literal graph contraction clause. Full BP-BS, BP-BG and the upstream
exact-representation conclusions are retained; the cone and edge steps are
instantiated internally. All derivatives are within the solution domains. -/
theorem bpPertA_absorption_of_inputs {p : ℕ} (hp : 2 ≤ p)
    {L u0 uTop vTop v1 A lam epsPrime vp v0 : ℝ}
    (hL : 0 < L) (hA : 0 < A) (huTop : uTop ∈ Ico u0 0)
    (hvTop : 0 ≤ vTop) (hv1 : vTop ≤ v1)
    (hvp : vp ≤ v0) (hv0 : v0 ≤ 1)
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
    (∀ q ∈ R,
      |partialV D rl q - partialV E r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 1) ∧
      (|gl q - g0 q| ≤ 2 * gamma q.1 * Theta q ∧
        Theta q ≤ 2100 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.sqrt (|q.1| * gamma q.1) +
          100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (b q.1)) ∧
      |rl q - r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 2) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 2) ∧
      Real.exp (-b q.1) * |rl q * gl q - r0 q * g0 q| ≤
        2 * M1 L * |lam| * q.2 ^ (p + 2) * gamma q.1 * Real.exp (-2 * b q.1) * x q.1 +
        400 * lam ^ 2 * q.2 ^ (2 * p + 2) * gamma q.1 * Real.exp (-b q.1) +
        4200 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) *
          (|q.1| * gamma q.1) ^ (3 / 2 : ℝ) +
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1) ∧
      excessSup p L u0 lam E D R O0 r0 rl = 0 ∧
      (∀ q ∈ R, (L / 4) * (8 + 2560000) * A * (q.2 * coneS L u0 E O0 r0 q.1) ≤ 246 / 10000) ∧
      (246 / 10000 : ℝ) < 1 := by
  dsimp only
  intro hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  let gamma := fun u => renormLapse E O0 r0 (u,0)
  let b := fun u => coneB L u0 E O0 r0 (u,0)
  let s := coneS L u0 E O0 r0
  let x := coneX u0 E O0 r0
  let T := excessSup p L u0 lam E D R O0 r0 rl
  let d := fun q : ℝ × ℝ => M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*x q.1 +
    200*lam^2*q.2^(2*p+1)+Real.exp (-b q.1)*T
  have hu0 : u0 < 0 := huTop.1.trans_lt huTop.2
  have hRE : R ⊆ E := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hv1⟩
  have heps50 : 0 ≤ backgroundEps5 L A := by unfold backgroundEps5; positivity
  have hRP := hRPl.trans (perturbationRegion_subset hp hvp hv0 heps5 heps50)
  have hRv0 : ∀ q ∈ E, 0 < partialV E r0 q := by
    intro q hq
    rw [hBPBs.2.2.1 q hq]
    positivity
  have hG0 := gamma_continuousOn hb (Subset.rfl : E ⊆ E) (fun q hq => (hRv0 q hq).ne')
  have hGL := gamma_continuousOn hl hRD (fun q hq => (hH1 q hq).ne')
  have hgc : ContinuousOn gamma (Ico u0 0) := hG0.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,le_rfl,hvTop.trans hv1⟩)
  have hgpos : ∀ u ∈ Ico u0 0, 0 < gamma u := fun u hu =>
    div_pos (hb.2.2.2.2.2.1 _ ⟨hu,le_rfl,hvTop.trans hv1⟩) (hRv0 _ ⟨hu,le_rfl,hvTop.trans hv1⟩)
  have hCone := bpPertA_coneInequalities_of_inputs hL hu0 (hvTop.trans hv1) hA O0 r0 phi0 hb hnorm hBPBs
  have hEdge := bpPertA_edgeIdentities_of_inputs hL huTop hvTop hv1 D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hH1 hH2 hBPBs hBPExact
  have hRne : R.Nonempty := ⟨(u0,0),⟨⟨le_rfl,huTop.1⟩,le_rfl,hvTop⟩⟩
  have hsub : ∀ q ∈ R, ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ R :=
    fun q hq t ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
  have hx0 : ∀ u ∈ Ico u0 0, 0 ≤ x u := by
    intro u hu
    apply intervalIntegral.integral_nonneg hu.1
    intro t ht
    exact Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hgpos t ⟨ht.1,ht.2.trans_lt hu.2⟩).le) _
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    apply intervalIntegral.integral_nonneg hu.1
    intro t ht
    have := (hgpos t ⟨ht.1,ht.2.trans_lt hu.2⟩).le
    positivity
  have hvpQ : ∀ q ∈ R, q.2 ≤ vp := fun q hq => (hRPl hq).2.2.1.trans (min_le_left _ _)
  have hvQ : ∀ q ∈ R, q.2 ≤ 1 := fun q hq => (hvpQ q hq).trans (hvp.trans hv0)
  have hCt : ∀ q ∈ R, (L/4)*(8+2560000)*A*(q.2*s q.1) ≤ (246/10000 : ℝ) := by
    intro q hq
    exact bpPertA_absorption_contraction_region hp hL hA b gamma s heps5 (hRPl hq) (hvQ q hq) (hs0 q.1 (hRE hq).1)
  have hS9Q : ∀ q ∈ R, 26000000*L*A*(q.2*s q.1) ≤ 1 := by
    intro q hq
    nlinarith only [hCt q hq]
  have hS8Q : ∀ q ∈ R, 330000*L*A*|u0| *q.2 ≤ 1 := by
    intro q hq
    exact (mul_le_mul_of_nonneg_left (hvpQ q hq) (by positivity)).trans hS8
  have hExcess := bpPertA_excess_control (p := p) (lam := lam) (D := D) (rl := rl) hL.le hRne (fun q hq => hq.2.1)
    (fun q hq => hx0 q.1 (hRE hq).1) (fun q hq => ?_)
  · have hT0 : 0 ≤ T := hExcess.1.1
    have hDstar : ∀ q ∈ R, ∀ t ∈ Icc 0 q.2,
        |partialV D rl (q.1,t)-partialV E r0 (q.1,t)| ≤ d q := by
      intro q hq t ht
      have hh := hExcess.2 _ (hsub q hq t ht)
      have hp1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (p+1))
        (show 0 ≤ M1 L*|lam| *Real.exp (-b q.1)*x q.1 by have := hx0 q.1 (hRE hq).1; unfold M1; positivity)
      have hp2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (2*p+1)) (show 0 ≤ 200*lam^2 by positivity)
      dsimp only [d]
      nlinarith only [hh,hp1,hp2]
    have hDvcL := (DoubleNull.contDiffOn_partialV (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.mono hRD
    have hDvc0 := (DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.mono hRE
    have htL := theta_continuousOn hl hRD (fun q hq => (hH1 q hq).ne')
    have ht0 := theta_continuousOn hb hRE (fun q hq => (hRv0 q (hRE hq)).ne')
    have hrmajor : ∀ q ∈ R, |rl q-r0 q| ≤ q.2*d q := by
      intro q hq
      rw [(hBPExact.1 q hq).2.2.1]
      have hi := intervalIntegral.integral_mono_on hq.2.1
        (((hDvcL.sub hDvc0).abs.comp (continuous_const.prodMk continuous_id).continuousOn (hsub q hq)).intervalIntegrable_of_Icc (μ := volume) hq.2.1)
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hq.2.1) (hDstar q hq)
      simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
      exact (intervalIntegral.abs_integral_le_integral_abs hq.2.1).trans hi
    have hTheta : ∀ q ∈ R, thetaIntegralDifference E D r0 phi0 rl phil q ≤
        40000*L*T*q.2*|q.1| *gamma q.1*Real.exp (-b q.1)+
        2100*Real.sqrt L*|lam| *q.2^(p+1)*Real.sqrt (|q.1| *gamma q.1)+
        (50+16000000*L*A*|u0| *q.2)*lam^2*q.2^(2*p+1)*Real.exp (b q.1) := by
      intro q hq
      have henergy := theta_energy_bound (b := b q.1) (u := q.1) (gamma := gamma q.1) (lam := lam) (v := q.2) (d := d q) p hL.le (hgpos q.1 (hRE hq).1).le hq.2.1
        (htL.comp (continuous_const.prodMk continuous_id).continuousOn (hsub q hq))
        (ht0.comp (continuous_const.prodMk continuous_id).continuousOn (hsub q hq))
        (hDvcL.comp (continuous_const.prodMk continuous_id).continuousOn (hsub q hq))
        (hDvc0.comp (continuous_const.prodMk continuous_id).continuousOn (hsub q hq))
        (fun t ht => ⟨(hH1 _ (hsub q hq t ht)).le,(hEdge _ (hsub q hq t ht)).2.2.2.2.1.2⟩)
        (hDstar q hq) (hBPBg q (hRP hq)).2.2.2.1.2 (hH2 q hq)
      obtain ⟨_,_,_,_,_,_,_,_,_,h8a,_,_,h8d,_⟩ := hCone q.1 (hRE hq).1
      exact absorption_theta_pass_precise hL (abs_nonneg _) hA.le (abs_nonneg _)
        (hgpos q.1 (hRE hq).1).le hq.2.1 (hS9Q q hq)
        h8a.2 h8d
        (le_refl (d q)) henergy
    have hLapse : ∀ q ∈ R,
        |renormLapse D Ol rl q-renormLapse E O0 r0 q| ≤ 2*gamma q.1*thetaIntegralDifference E D r0 phi0 rl phil q ∧
        |rl q*renormLapse D Ol rl q-r0 q*renormLapse E O0 r0 q| ≤
          2*gamma q.1*|rl q-r0 q|+2*|q.1| *gamma q.1*thetaIntegralDifference E D r0 phi0 rl phil q := by
      intro q hq
      have hrad (t : ℝ) (ht : t ∈ Icc 0 q.2) : 0 < rl (q.1,t) ∧ 0 < r0 (q.1,t) := by
        have hh := (hEdge _ (hsub q hq t ht)).2.1
        have hh0 := (hBPBg _ (hRP (hsub q hq t ht))).1.1.1
        have hz : 0 < |q.1| := abs_pos.mpr (hRE hq).1.2.ne
        constructor <;> linarith
      have hmatch := (hBPExact.1 (q.1,0) (hsub q hq 0 ⟨le_rfl,hq.2.1⟩)).2.2.2.1
      simp only [intervalIntegral.integral_same] at hmatch
      have hgl0 : 0 < renormLapse D Ol rl (q.1,0) := div_pos
        (hl.2.2.2.2.2.1 _ (hRD (hsub q hq 0 ⟨le_rfl,hq.2.1⟩))) (hH1 _ (hsub q hq 0 ⟨le_rfl,hq.2.1⟩))
      apply bpPertA_lapse_difference hl hb hq.2.1 (hgpos q.1 (hRE hq).1).le
        (fun t ht => hRD (hsub q hq t ht)) (fun t ht => hRE (hsub q hq t ht))
        (fun t ht => (hrad t ht).1) (fun t ht => (hrad t ht).2)
        (fun t ht => hH1 _ (hsub q hq t ht)) (fun t ht => hRv0 _ (hRE (hsub q hq t ht)))
        (Real.log_injOn_pos hgl0 (hgpos q.1 (hRE hq).1) (sub_eq_zero.mp hmatch))
        (hH3 q hq).1 ?_ (hBPBg q (hRP hq)).1.1.2
      exact (hBPBg q (hRP hq)).2.2.1.2.trans
        (mul_le_mul_of_nonneg_right (exp_half_le.trans (by norm_num)) (hgpos q.1 (hRE hq).1).le)
    have hmajorD : ∀ q ∈ R, |partialV D rl q-partialV E r0 q| ≤
        M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*x q.1 +
        200*lam^2*q.2^(2*p+1)+Real.exp (-b q.1)*(25/1000)*T := by
      intro q hq
      have hqu := (hRE hq).1
      have hIn : ∀ t ∈ Icc u0 q.1, (t,q.2) ∈ R :=
        fun t ht => ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
      have hsubu : Icc u0 q.1 ⊆ Ico u0 0 := fun t ht => ⟨ht.1,ht.2.trans_lt hqu.2⟩
      have hbc : ContinuousOn b (Icc u0 q.1) := by
        change ContinuousOn (fun u => ∫ t in u0..u, (L/2)*r0 (t,0)*gamma t) (Icc u0 q.1)
        apply Ext.continuousOn_primitive_Icc hqu.1
        exact (continuousOn_const.mul (hb.2.2.2.1.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨hsubu ht,le_rfl,hvTop.trans hv1⟩))).mul (hgc.mono hsubu)
      have hxc : ContinuousOn x (Icc u0 q.1) := by
        change ContinuousOn (fun u => ∫ t in u0..u, (|t| *gamma t)^(3/2 : ℝ)) (Icc u0 q.1)
        apply Ext.continuousOn_primitive_Icc hqu.1
        exact (continuousOn_id.abs.mul (hgc.mono hsubu)).rpow_const (by intro t ht; right; norm_num)
      obtain ⟨hF1,hF2,hF3,hF4,hF5,hF6,hF7,hF7a,hF7b,hF8a,hF8b,hF8c,hF8d,hmono⟩ := hCone q.1 hqu
      obtain ⟨hI1,hI2,hI3,hI5⟩ := absorption_cone_integrals hqu.1 hL hA.le
        (hgc.mono hsubu) hbc hxc (hx0 q.1 hqu) (fun t ht => (hgpos t (hsubu ht)).le)
        (fun t ht => (hCone t (hsubu ht)).1) (fun t ht => (hCone t (hsubu ht)).2.1)
        hF4 hF7.1 hF7.2 (fun t ht => hmono.2.2.1 (hsubu ht) hqu ht.2)
      let P := fun t => |rl (t,q.2)*renormLapse D Ol rl (t,q.2)-r0 (t,q.2)*renormLapse E O0 r0 (t,q.2)|
      have hPc : ContinuousOn P (Icc u0 q.1) :=
        (((hl.2.2.2.1.continuousOn.mono hRD).mul hGL).sub
          ((hb.2.2.2.1.continuousOn.mono hRE).mul (hG0.mono hRE))).abs.comp
            (continuous_id.prodMk continuous_const).continuousOn hIn
      have hInt := absorption_incoming_integral (p := p) (lam := lam) hqu.1 hL hA.le (abs_nonneg _) hq.2.1 hT0
        (hgc.mono hsubu) hbc hxc hPc (fun t ht => (hgpos t (hsubu ht)).le)
        hI1 hI2 hI3 (show (∫ t in u0..q.1, (|t| *gamma t)^(3/2 : ℝ)) = x q.1 from rfl)
        hI5 hF6.2 (fun t ht => ?_)
      · have hdv := bpPertA_radius_difference_integral hL.le hqu.1 hl hb
          (fun t ht => hRD (hIn t ht)) (fun t ht => hRE (hIn t ht))
          (fun t ht => (hH1 _ (hIn t ht)).ne') (fun t ht => (hRv0 _ (hRE (hIn t ht))).ne')
          (show partialV D rl (u0,q.2) = 1/2 ∧ partialV E r0 (u0,q.2) = 1/2 from by
            have h0 := hBPBs.2.2.1 (u0,q.2) (hRE (hIn u0 ⟨le_rfl,hqu.1⟩))
            simp only [coneB,intervalIntegral.integral_same,neg_zero,Real.exp_zero,mul_one] at h0
            exact ⟨by linarith only [(hBPExact.2 q.2 hq.2).2.1,h0],h0⟩)
          (hEdge q hq).1.1 (hEdge q hq).1.2
        apply absorption_radius_pass hL hq.2.1 (hx0 q.1 hqu) hT0 (hS8Q q hq) (hS9Q q hq)
        exact hdv.trans (mul_le_mul_of_nonneg_left hInt (by positivity))
      · have hqt := hIn t ht
        have hh := (hLapse _ hqt).2
        have hr := mul_le_mul_of_nonneg_left (hrmajor _ hqt) (show 0 ≤ 2*gamma t by have := hgpos t (hsubu ht); positivity)
        have hth := mul_le_mul_of_nonneg_left (hTheta _ hqt) (show 0 ≤ 2*|t| *gamma t by have := hgpos t (hsubu ht); positivity)
        have hpow := radius_L_three_halves (mul_nonneg (abs_nonneg t) (hgpos t (hsubu ht)).le)
        dsimp only [P,d]
        rw [hpow,← sq_abs t]
        dsimp only [d] at hr
        rw [show q.2^(p+2) = q.2*q.2^(p+1) by rw [← pow_succ'],
          show q.2^(2*p+2) = q.2*q.2^(2*p+1) by rw [← pow_succ']]
        nlinarith only [hh,hr,hth]
    have hTzero : T = 0 := excessSup_zero_of_majorant hRne hT0 hmajorD
    have hFinalTheta : ∀ q ∈ R, thetaIntegralDifference E D r0 phi0 rl phil q ≤
        2100*Real.sqrt L*|lam| *q.2^(p+1)*Real.sqrt (|q.1| *gamma q.1)+
        100*lam^2*q.2^(2*p+1)*Real.exp (b q.1) := by
      intro q hq
      have hh := hTheta q hq
      rw [hTzero] at hh
      have hb2 := mul_le_mul_of_nonneg_right (bpPertA_absorption_beta2 (hS8Q q hq))
        (show 0 ≤ lam^2*q.2^(2*p+1)*Real.exp (b q.1) by have := hq.2.1; positivity)
      nlinarith only [hh,hb2]
    refine ⟨?_,hTzero,hCt,by norm_num⟩
    intro q hq
    have ha1 := hExcess.2 q hq
    have ha3 := hrmajor q hq
    have ha2 := hFinalTheta q hq
    have ha6 := (hLapse q hq).2
    dsimp only [d] at ha3
    change |partialV D rl q-partialV E r0 q| ≤ M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*x q.1+200*lam^2*q.2^(2*p+1)+Real.exp (-b q.1)*T at ha1
    rw [hTzero] at ha1 ha3
    simp only [mul_zero,add_zero] at ha1 ha3
    refine ⟨ha1,⟨(hLapse q hq).1,ha2⟩,?_,?_⟩
    · calc
        _ ≤ q.2*(M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*x q.1+200*lam^2*q.2^(2*p+1)) := ha3
        _ = _ := by
          simp only [show p+2=(p+1)+1 by omega,show 2*p+2=(2*p+1)+1 by omega,pow_succ]
          ring
    · have h0 := (hgpos q.1 (hRE hq).1).le
      have h3 := mul_le_mul_of_nonneg_left ha3 (show 0 ≤ 2*gamma q.1 by positivity)
      have h2 := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 2*|q.1| *gamma q.1 by positivity)
      have he : Real.exp (-b q.1)*Real.exp (b q.1) = 1 := by rw [← Real.exp_add]; simp
      have he2 : Real.exp (-2*b q.1) = Real.exp (-b q.1)*Real.exp (-b q.1) := by rw [← Real.exp_add]; congr 1; ring
      have hpow := radius_L_three_halves (mul_nonneg (abs_nonneg q.1) h0)
      have hh := mul_le_mul_of_nonneg_left (ha6.trans (add_le_add h3 h2)) (Real.exp_pos (-b q.1)).le
      rw [he2,hpow]
      have hp1 : q.2*q.2^(p+1) = q.2^(p+2) := by rw [← pow_succ']
      have hp2 : q.2*q.2^(2*p+1) = q.2^(2*p+2) := by rw [← pow_succ']
      have heq : Real.exp (-b q.1)*(
          2*gamma q.1*(q.2*(M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*x q.1+200*lam^2*q.2^(2*p+1)))+
          2*|q.1| *gamma q.1*(2100*Real.sqrt L*|lam| *q.2^(p+1)*Real.sqrt (|q.1| *gamma q.1)+100*lam^2*q.2^(2*p+1)*Real.exp (b q.1))) =
          2*M1 L*|lam| *q.2^(p+2)*gamma q.1*(Real.exp (-b q.1)*Real.exp (-b q.1))*x q.1+
          400*lam^2*q.2^(2*p+2)*gamma q.1*Real.exp (-b q.1)+
          4200*Real.sqrt L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*(|q.1| *gamma q.1*Real.sqrt (|q.1| *gamma q.1))+
          200*lam^2*q.2^(2*p+1)*|q.1| *gamma q.1 := by
        calc
          _ = 2*M1 L*|lam| *(q.2*q.2^(p+1))*gamma q.1*(Real.exp (-b q.1)*Real.exp (-b q.1))*x q.1+
            400*lam^2*(q.2*q.2^(2*p+1))*gamma q.1*Real.exp (-b q.1)+
            4200*Real.sqrt L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*(|q.1| *gamma q.1*Real.sqrt (|q.1| *gamma q.1))+
            200*lam^2*q.2^(2*p+1)*|q.1| *gamma q.1*(Real.exp (-b q.1)*Real.exp (b q.1)) := by ring
          _ = _ := by rw [hp1,hp2,he,mul_one]
      exact hh.trans_eq heq
  · refine ⟨(hH1 q hq).le,(hEdge q hq).2.2.2.2.1.2,(hRv0 q (hRE hq)).le,?_⟩
    rw [hBPBs.2.2.1 q (hRE hq)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hEdge q hq).1.2)) (by norm_num)

end CriticalCollapse.BpChainB
