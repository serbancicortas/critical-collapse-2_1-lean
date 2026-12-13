module

public import CriticalCollapse.Proofs.BpChainB.Refined
public import CriticalCollapse.Proofs.BpChainB.DuRadiusIntegration
public import CriticalCollapse.Proofs.BpChainB.DuRadiusIntegrand
public import CriticalCollapse.Proofs.BpChainB.EdgeSource
public import CriticalCollapse.Proofs.BpChainB.ConeSource
public import CriticalCollapse.Proofs.BpChainB.RegionEnergy

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-PERT-a#du-r:
all six field contributions integrate to the exact source a4 estimate.
The full absorption, cone, background, edge and exact-representation
conclusions are retained as predecessor hypotheses. The last is the
upstream representation used by the source BP-IDS integration. -/
theorem bpPertA_duR_of_inputs {p : ℕ} (hp : 2 ≤ p)
    {L u0 uTop vTop v1 A lam epsPrime eps5 vp v0 : ℝ}
    (hL : 0 < L) (hA : 0 < A) (huTop : uTop ∈ Ico u0 0)
    (hvTop : 0 ≤ vTop) (hv1 : vTop ≤ v1)
    (hvp : vp ≤ v0) (hv0 : v0 ≤ 1) (heps : epsPrime ∈ Icc 0 1)
    (heps5 : epsPrime ≤ eps5) (heps50 : 0 ≤ eps5)
    (D : Set (ℝ × ℝ)) (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ)
    (hb : IsDoubleNullSolution 2 (-L) (Ico u0 0 ×ˢ Icc 0 v1) O0 r0 phi0)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hRD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D) :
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
    let P := backgroundRegion u0 v0 eps5 s
    let Pl := perturbationRegion p u0 lam epsPrime vp b gamma s
    ∀ (hRPl : R ⊆ Pl)
      (hH1 : ∀ q ∈ R, 0 < partialV D rl q)
    (hBPAbsorption : (∀ q ∈ R,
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
      (246 / 10000 : ℝ) < 1)
    (hBPCone : ∀ u ∈ Ico u0 0,
      Real.exp (-b u) * gamma u ≤ 2 * A ∧
      1 ≤ (L / 8) * u ^ 2 * gamma u ∧
      (Real.exp (-b u) ≤ (u / u0) ^ 2 ∧ 0 ≤ b u) ∧
      (∫ t in u0..u, t ^ 2 * gamma t) = (16 / L) * s u ∧
      HasDerivWithinAt b ((L / 4) * |u| * gamma u) (Ico u0 0) u ∧
      ((∫ t in u0..u, |t| * gamma t * Real.exp (b t)) = (4 / L) * (Real.exp (b u) - 1) ∧
        (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) ≤ (4 / L) * Real.exp (b u)) ∧
      ((∫ t in u0..u, Real.exp (b t)) ≤ |u0| * Real.exp (b u) ∧
        (∫ t in u0..u, gamma t * Real.exp (-b t)) ≤ 2 * A * |u0|) ∧
      (∀ t ∈ Icc u0 u, Real.exp (-b u / 2) ≤ Real.exp (-b t / 2) ∧
        |t| ^ (3 / 2 : ℝ) ≤ t ^ 2 * |u| ^ (-1 / 2 : ℝ)) ∧
      Real.exp (-b u / 2) * x u ≤ Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (16 / L) * s u ∧
      (Real.sqrt (|u| * gamma u) * Real.exp (-b u) * x u ≤ (32 * A / L) * s u ∧
        |u| * gamma u * Real.exp (-b u) * x u ≤ (32 * A / L) * s u * Real.sqrt (|u| * gamma u)) ∧
      |u| * gamma u * Real.exp (-b u) * x u ≤
        (16 * Real.sqrt (2 * A) / L) * s u * |u| ^ (1 / 2 : ℝ) * gamma u * Real.exp (-b u / 2) ∧
      Real.exp (-b u) * (|u| * gamma u) ^ (3 / 2 : ℝ) ≤
        |u0| * Real.sqrt (2 * A) * Real.exp (-b u / 2) * |u| ^ (1 / 2 : ℝ) * gamma u ∧
      |u| * gamma u ≤ 2 * A * |u0| * Real.exp (b u) ∧
      MonotoneOn b (Ico u0 0) ∧ MonotoneOn s (Ico u0 0) ∧
        MonotoneOn x (Ico u0 0) ∧ AntitoneOn (fun t => O0 (t,0)) (Ico u0 0))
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
    (hBPEdge : ∀ q ∈ R,
      (b q.1 ≤ bl q ∧ b q.1 ≤ coneB L u0 E O0 r0 q) ∧
      |q.1| / 2 ≤ rl q ∧ gamma q.1 ≤ gl q ∧
      (∫ t in (0 : ℝ)..q.2, |thetal (q.1,t) - theta0 (q.1,t)|) ≤
        10 * |lam| * q.2 ^ (p + 1) * Real.exp (b q.1) ∧
      (partialV D rl q = (1 / 2) * Real.exp (-bl q) ∧
        partialV D rl q ≤ (1 / 2) * Real.exp (-b q.1)) ∧
      partialU D rl (q.1,0) = partialU E r0 (q.1,0))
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
    ∀ q ∈ R, |partialU D rl q-partialU E r0 q| ≤
      K41 L U A*|lam| *q.2^(p+1)*Real.exp (-b q.1/2)*|q.1|^(1/2 : ℝ)*gamma q.1 +
      K42 L U*lam^2*q.2^(2*p+1)*gamma q.1 := by
  dsimp only
  intro hRPl hH1 hBPAbsorption hBPCone hBPBg hBPEdge hBPExact
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  let gamma := fun u => renormLapse E O0 r0 (u,0)
  let b := fun u => coneB L u0 E O0 r0 (u,0)
  let s := coneS L u0 E O0 r0
  let x := coneX u0 E O0 r0
  have hu0 : u0 < 0 := huTop.1.trans_lt huTop.2
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  have hRE : R ⊆ E := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hv1⟩
  have hRP := (hRPl.trans (perturbationRegion_subset hp hvp hv0 heps5 heps50))
  have hgpos : ∀ u ∈ Ico u0 0, 0 < gamma u := by
    intro u hu
    have hh := (hBPCone u hu).2.1
    have hcoef : 0 < (L/8)*u^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hu.2.ne)
    exact (mul_pos_iff_of_pos_left hcoef).mp (zero_lt_one.trans_le hh)
  intro q hq
  have hqu : q.1 ∈ Ico u0 0 := (hRE hq).1
  have hz : 0 < |q.1| := abs_pos.mpr hqu.2.ne
  have hzU : |q.1| ≤ |u0| := by rw [abs_of_neg hqu.2,abs_of_neg hu0]; linarith only [hq.1.1]
  have hsub : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ R := fun t ht =>
    ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
  obtain ⟨hF1,hF2,hF3,hF4,hF5,hF6,hF7,hF7a,hF7b,hF8a,hF8b,hF8c,hF8d,hmono⟩ := hBPCone q.1 hqu
  have hs : 0 ≤ s q.1 := by
    have hh := hmono.2.1 ⟨le_rfl,hu0⟩ hqu hqu.1
    simpa only [s,coneS,intervalIntegral.integral_same] using hh
  have hx : 0 ≤ x q.1 := by
    have hh := hmono.2.2.1 ⟨le_rfl,hu0⟩ hqu hqu.1
    simpa only [x,coneX,intervalIntegral.integral_same] using hh
  have hvq : q.2 ≤ 1 := ((hRPl hq).2.2.1.trans (min_le_left _ _)).trans (hvp.trans hv0)
  have hvs : q.2*s q.1 ≤ 1 := by
    have hh := perturbationRegion_P3 hp (hRPl hq) hvq heps.1
    exact hh.trans ((mul_le_mul heps.2 (Real.rpow_le_one hq.2.1 hvq (by norm_num))
      (Real.rpow_nonneg hq.2.1 _) zero_le_one).trans_eq (one_mul 1))
  have hgc0 : ∀ t ∈ Icc 0 q.2, 0 < renormLapse E O0 r0 (q.1,t) :=
    fun t ht => (hgpos q.1 hqu).trans_le (hBPBg _ (hRP (hsub t ht))).2.2.1.1
  have hrv0 : ∀ t ∈ Icc 0 q.2, partialV E r0 (q.1,t) ≠ 0 := by
    intro t ht
    exact (div_ne_zero_iff.mp (hgc0 t ht).ne').2
  have hdvl := (DoubleNull.contDiffOn_partialV (n := 1)
    (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRD (hsub t ht))
  have hdv0 := (DoubleNull.contDiffOn_partialV (n := 1)
    (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRE (hsub t ht))
  have hrcl := hl.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRD (hsub t ht))
  have hrc0 := hb.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRE (hsub t ht))
  have hgcl := (hl.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRD (hsub t ht))).div hdvl
      (fun t ht => (hH1 _ (hsub t ht)).ne')
  have hgc0c := (hb.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRE (hsub t ht))).div hdv0 hrv0
  let F := fun t => rl (q.1,t)*renormLapse D Ol rl (q.1,t)*partialV D rl (q.1,t) -
    r0 (q.1,t)*renormLapse E O0 r0 (q.1,t)*partialV E r0 (q.1,t)
  have hFc : ContinuousOn F (Icc 0 q.2) :=
    ((hrcl.mul hgcl).mul hdvl).sub ((hrc0.mul hgc0c).mul hdv0)
  have hEq : |partialU D rl q-partialU E r0 q| = (L/2)*|∫ t in (0 : ℝ)..q.2, F t| := by
    rw [(hBPExact.1 q hq).2.2.2.2.1]
    have he : (fun t => -(L/2)*rl (q.1,t)*renormLapse D Ol rl (q.1,t)*partialV D rl (q.1,t) -
      (-(L/2)*r0 (q.1,t)*renormLapse E O0 r0 (q.1,t)*partialV E r0 (q.1,t))) =
      (fun t => -(L/2)*F t) := by funext t; dsimp only [F]; ring
    rw [he,intervalIntegral.integral_const_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < L/2)]
  rw [hEq]
  suffices hmain : (L/2)*|∫ t in (0 : ℝ)..q.2, F t| ≤
      K41 L |u0| A*|lam| *q.2^(p+1)*(Real.exp (-b q.1/2)*|q.1|^(1/2 : ℝ)*gamma q.1) +
      K42 L |u0| *lam^2*q.2^(2*p+1)*gamma q.1 by
    nlinarith only [hmain]
  apply duRadius_integrated_majorant (lam := lam) hp hL hU hA.le hq.2.1 hvq hs hvs
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)) (hgpos q.1 hqu).le) (hgpos q.1 hqu).le hFc
  intro t ht
  have hqt := hsub t ht
  have hbg := hBPBg _ (hRP hqt)
  have hedge := hBPEdge _ hqt
  have habs := hBPAbsorption.1 _ hqt
  have hpw := radius_wave_integrand_le (rl := rl (q.1,t)) (gl := renormLapse D Ol rl (q.1,t)) (v := partialV E r0 (q.1,t)) (e := Real.exp (-b q.1)) (gamma := gamma q.1) (hH1 _ hqt).le (by linarith only [hedge.2.2.2.2.1.2])
    (by linarith only [hbg.1.1.1,hz] : 0 ≤ r0 (q.1,t))
    hbg.1.1.2 (hgc0 t ht).le hbg.2.2.1.2 hz.le
  apply radius_six_integrand_bound hL hU hA.le hz hzU (hgpos q.1 hqu).le hx hs ht.1 hF3.2
    (by simpa only [div_pow,sq_abs] using hF3.1) hF8b hF8c hpw habs.1 habs.2.2.2

end CriticalCollapse.BpChainB
