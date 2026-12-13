module

public import CriticalCollapse.Proofs.BpChainB.DuRadiusAssembled
public import CriticalCollapse.Proofs.BpChainB.DuPhiIntegration
public import CriticalCollapse.Proofs.BpChainB.DuPhiCoefficients

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-PERT-a#du-phi:
the actual scalar-wave difference integrates to a5 with the exact K5.
Absorption, du-r, cone and edge estimates are proved internally; only the
complete upstream BP-BS/BP-BG/exact-representations conclusions remain. -/
theorem bpPertA_duPhi_of_inputs {p : ℕ} (hp : 2 ≤ p)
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
    ∀ q ∈ R, |Real.sqrt (rl q)*partialU D phil q-Real.sqrt (r0 q)*partialU E phi0 q| ≤
      K5 L U A*|lam| *|q.1|⁻¹*q.2^(p+1) := by
  dsimp only
  intro hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hAbs := bpPertA_absorption_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hDuR := bpPertA_duR_assembled_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hu0 : u0 < 0 := huTop.1.trans_lt huTop.2
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  have hCone := bpPertA_coneInequalities_of_inputs hL hu0 (hvTop.trans hv1) hA O0 r0 phi0 hb hnorm hBPBs
  have hEdge := bpPertA_edgeIdentities_of_inputs hL huTop hvTop hv1 D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hH1 hH2 hBPBs hBPExact
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  let gamma := fun u => renormLapse E O0 r0 (u,0)
  let b := fun u => coneB L u0 E O0 r0 (u,0)
  let s := coneS L u0 E O0 r0
  let x := coneX u0 E O0 r0
  have hRE : R ⊆ E := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hv1⟩
  have hRP := hRPl.trans (perturbationRegion_subset hp hvp hv0 heps5
    (by unfold backgroundEps5; positivity))
  have hRv0 : ∀ q ∈ E, 0 < partialV E r0 q := by
    intro q hq
    rw [hBPBs.2.2.1 q hq]
    positivity
  have hgpos : ∀ u ∈ Ico u0 0, 0 < gamma u := fun u hu =>
    div_pos (hb.2.2.2.2.2.1 _ ⟨hu,le_rfl,hvTop.trans hv1⟩) (hRv0 _ ⟨hu,le_rfl,hvTop.trans hv1⟩)
  have hT0 := theta_continuousOn hb hRE (fun q hq => (hRv0 q (hRE hq)).ne')
  have hTl := theta_continuousOn hl hRD (fun q hq => (hH1 q hq).ne')
  intro q hq
  have hqu : q.1 ∈ Ico u0 0 := (hRE hq).1
  have hz : 0 < |q.1| := abs_pos.mpr hqu.2.ne
  have hzU : |q.1| ≤ |u0| := by rw [abs_of_neg hqu.2,abs_of_neg hu0]; linarith only [hq.1.1]
  have hsub : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ R := fun t ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
  obtain ⟨hF1,hF2,hF3,hF4,hF5,hF6,hF7,hF7a,hF7b,hF8a,hF8b,hF8c,hF8d,hmono⟩ := hCone q.1 hqu
  have hs : 0 ≤ s q.1 := by
    have hh := hmono.2.1 ⟨le_rfl,hu0⟩ hqu hqu.1
    simpa only [s,coneS,intervalIntegral.integral_same] using hh
  have hx : 0 ≤ x q.1 := by
    have hh := hmono.2.2.1 ⟨le_rfl,hu0⟩ hqu hqu.1
    simpa only [x,coneX,intervalIntegral.integral_same] using hh
  have hvq : q.2 ≤ 1 := ((hRPl hq).2.2.1.trans (min_le_left _ _)).trans (hvp.trans hv0)
  have hvU : q.2 ≤ |u0|/2000 := ((hRPl hq).2.2.1.trans (min_le_left _ _)).trans (hvp.trans hv0U)
  have hS9 : 26000000*L*A*(q.2*s q.1) ≤ 1 := by
    have hh := hAbs.2.2.1 q hq
    nlinarith only [hh]
  have hqv := hq.2.1
  have hg := (hgpos q.1 hqu).le
  let d := M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*x q.1+200*lam^2*q.2^(2*p+1)
  let Q := K41 L |u0| A*|lam| *q.2^(p+1)*Real.exp (-b q.1/2)*|q.1|^(1/2 : ℝ)*gamma q.1+
    K42 L |u0| *lam^2*q.2^(2*p+1)*gamma q.1
  have hd0 : 0 ≤ d := by dsimp only [d]; unfold M1; positivity
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; unfold K41 K42; positivity
  have hDs : ∀ t ∈ Icc 0 q.2, |partialV D rl (q.1,t)-partialV E r0 (q.1,t)| ≤ d := by
    intro t ht
    have hh := (hAbs.1 _ (hsub t ht)).1
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (p+1))
      (show 0 ≤ M1 L*|lam| *Real.exp (-b q.1)*x q.1 by unfold M1; positivity)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (2*p+1)) (show 0 ≤ 200*lam^2 by positivity)
    dsimp only [d]
    nlinarith only [hh,h1,h2]
  have hrs : ∀ t ∈ Icc 0 q.2, |rl (q.1,t)-r0 (q.1,t)| ≤ q.2*d := by
    intro t ht
    have hh := (hAbs.1 _ (hsub t ht)).2.2.1
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (p+2))
      (show 0 ≤ M1 L*|lam| *Real.exp (-b q.1)*x q.1 by unfold M1; positivity)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (2*p+2)) (show 0 ≤ 200*lam^2 by positivity)
    have heq : q.2*d = M1 L*|lam| *q.2^(p+2)*Real.exp (-b q.1)*x q.1+200*lam^2*q.2^(2*p+2) := by
      dsimp [d]
      rw [show p+2 = (p+1)+1 by omega,show 2*p+2 = (2*p+1)+1 by omega,pow_succ,pow_succ]
      ring
    rw [heq]
    nlinarith only [hh,h1,h2]
  have hQs : ∀ t ∈ Icc 0 q.2, |partialU D rl (q.1,t)-partialU E r0 (q.1,t)| ≤ Q := by
    intro t ht
    have hh := hDuR _ (hsub t ht)
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (p+1))
      (show 0 ≤ K41 L |u0| A*|lam| *Real.exp (-b q.1/2)*|q.1|^(1/2 : ℝ)*gamma q.1 by
        have := (hgpos q.1 hqu).le; unfold K41; positivity)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 (2*p+1))
      (show 0 ≤ K42 L |u0| *lam^2*gamma q.1 by have := (hgpos q.1 hqu).le; unfold K42; positivity)
    dsimp only [Q]
    nlinarith only [hh,h1,h2]
  have hdul := (DoubleNull.contDiffOn_partialU (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRD (hsub t ht))
  have hdu0 := (DoubleNull.contDiffOn_partialU (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRE (hsub t ht))
  have hdvl := (DoubleNull.contDiffOn_partialV (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRD (hsub t ht))
  have hdv0 := (DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRE (hsub t ht))
  have hrcl := hl.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRD (hsub t ht))
  have hrc0 := hb.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hRE (hsub t ht))
  have htcl := hTl.comp (continuous_const.prodMk continuous_id).continuousOn (hsub)
  have htc0 := hT0.comp (continuous_const.prodMk continuous_id).continuousOn (hsub)
  have hrln : ∀ t ∈ Icc 0 q.2, rl (q.1,t) ≠ 0 := fun t ht =>
    ((by positivity : 0 < |q.1|/2).trans_le (hEdge _ (hsub t ht)).2.1).ne'
  have hr0n : ∀ t ∈ Icc 0 q.2, r0 (q.1,t) ≠ 0 := fun t ht =>
    ((by positivity : 0 < |q.1|/2).trans_le (hBPBg _ (hRP (hsub t ht))).1.1.1).ne'
  let F := fun t => partialU D rl (q.1,t)*partialV D rl (q.1,t)*renormDvPhi D rl phil (q.1,t)/rl (q.1,t)-
    partialU E r0 (q.1,t)*partialV E r0 (q.1,t)*renormDvPhi E r0 phi0 (q.1,t)/r0 (q.1,t)
  have hFc : ContinuousOn F (Icc 0 q.2) :=
    (((hdul.mul hdvl).mul htcl).div hrcl hrln).sub (((hdu0.mul hdv0).mul htc0).div hrc0 hr0n)
  have hK4 : (∫ t in (0 : ℝ)..q.2, |renormDvPhi D rl phil (q.1,t)-renormDvPhi E r0 phi0 (q.1,t)|) ≤
      10*|lam| *q.2^(p+1)/Real.exp (-b q.1) := by
    rw [Real.exp_neg,div_inv_eq_mul]
    exact (hEdge q hq).2.2.2.1
  have hpoint : ∀ t ∈ Icc 0 q.2, |F t| ≤
      (Real.exp (-b q.1)/|q.1|)*|renormDvPhi D rl phil (q.1,t)-renormDvPhi E r0 phi0 (q.1,t)|+
      |renormDvPhi E r0 phi0 (q.1,t)| *((2*Real.exp (-b q.1)/|q.1|^2)*(q.2*d)+
        (Real.exp (-b q.1)/|q.1|)*Q+(2/|q.1|)*d) := by
    intro t ht
    have hqt := hsub t ht
    have hbg := hBPBg _ (hRP hqt)
    have hedge := hEdge _ hqt
    have hh := scalar_wave_integrand_le (v := partialV E r0 (q.1,t)) (e := Real.exp (-b q.1)) (tl := renormDvPhi D rl phil (q.1,t)) (t := renormDvPhi E r0 phi0 (q.1,t))
      hz hedge.2.1 hbg.1.1.1 (hH3 _ hqt).2 hbg.1.2.1.2 (hH1 _ hqt).le
      (by linarith only [hedge.2.2.2.2.1.2])
    dsimp only [F]
    apply hh.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hrs t ht) (by positivity : 0 ≤ 2*Real.exp (-b q.1)/|q.1|^2))
      (mul_le_mul_of_nonneg_left (hQs t ht) (by positivity : 0 ≤ Real.exp (-b q.1)/|q.1|)))
      (mul_le_mul_of_nonneg_left (hDs t ht) (by positivity : 0 ≤ 2/|q.1|))
  have hInt := scalar_integrated_majorant (p := p) hL.le hz (hgpos q.1 hqu).le hq.2.1
    (Real.exp_pos _).le hd0 hQ0 hFc htc0 (htcl.sub htc0)
    (hBPBg q (hRP hq)).2.2.2.1.2 hK4 hpoint (Real.exp_pos _).ne'
  have hP2 := (hRPl hq).2.2.2.1
  have hDcoef := scalar_D_coefficient hp hL hA.le hz hzU (hgpos q.1 hqu).le hq.2.1 hvq
    hP2 hF1 hF8a.1 hS9 (mul_nonneg hq.2.1 hs) (le_refl d)
  have hQcoef := scalar_Q_coefficient hp hL.le hA.le hz hzU (hgpos q.1 hqu).le hq.2.1 hvq
    hP2 hF1 (le_refl Q)
  have hratio : Real.exp (-b q.1)*q.2/|q.1| ≤ 1/2000 := by
    have hez : Real.exp (-b q.1)/|q.1| ≤ 1/|u0| := by
      apply (div_le_iff₀ hz).mpr
      have hpow : Real.exp (-b q.1) ≤ |q.1|^2/|u0|^2 := by simpa only [div_pow,sq_abs] using hF3.1
      calc
        _ ≤ _ := hpow
        _ ≤ (1/|u0|)*|q.1| := by
          apply (div_le_iff₀ (sq_pos_of_pos hU)).mpr
          have hm := mul_le_mul_of_nonneg_left hzU hz.le
          field_simp
          nlinarith only [hzU]
    have hh := mul_le_mul_of_nonneg_right hez hq.2.1
    have hh' : q.2/|u0| ≤ 1/2000 := (div_le_iff₀ hU).mpr (by linarith only [hvU])
    simp only [div_eq_mul_inv] at hh hh' ⊢
    nlinarith only [hh,hh']
  have hEq : |Real.sqrt (rl q)*partialU D phil q-Real.sqrt (r0 q)*partialU E phi0 q| =
      (1/2 : ℝ)*|∫ t in (0 : ℝ)..q.2, F t| := by
    rw [(hBPExact.1 q hq).2.2.2.2.2]
    have heq : (fun t => partialU D rl (q.1,t)*partialV D rl (q.1,t)*renormDvPhi D rl phil (q.1,t)/(2*rl (q.1,t))-
      partialU E r0 (q.1,t)*partialV E r0 (q.1,t)*renormDvPhi E r0 phi0 (q.1,t)/(2*r0 (q.1,t))) =
      (fun t => (1/2 : ℝ)*F t) := by funext t; dsimp [F]; ring
    rw [heq,intervalIntegral.integral_const_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have hC0 : 0 ≤ 400*Real.sqrt L*q.2*Real.sqrt (|q.1| *gamma q.1)/|q.1| *d := by positivity
  have hratio' := mul_le_mul_of_nonneg_left hratio hC0
  have hA0 : 0 ≤ (1+160000*Real.sqrt L*A*|u0| *(max 1 |u0|)^(1/20 : ℝ))*(|lam| *q.2^(p+1)/|q.1|) := by positivity
  rw [hEq]
  unfold K5
  simp only [div_eq_mul_inv] at hInt hDcoef hQcoef hratio' hA0 ⊢
  nlinarith only [hInt,hDcoef,hQcoef,hratio',hA0]

end CriticalCollapse.BpChainB
