module

public import CriticalCollapse.Proofs.BpChainB.RefinedSource
public import CriticalCollapse.Proofs.BpChainB.TermIIActualBound
public import CriticalCollapse.Proofs.BpChainB.TermIIIActualBound
public import CriticalCollapse.Proofs.BpChainB.CompactIncomingEnergy
public import CriticalCollapse.Proofs.BpChainB.ErrorSplit

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- BP-PERT-b#terms,: the actual source Term II bound, derived from complete predecessor conclusions and the frozen fields. -/
theorem bpPertB_termII_source_of_inputs {p : ℕ} (hp : 2 ≤ p)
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
    let Q := errorIntegral L u0 E D O0 r0 phi0 Ol rl phil
    let I := errorTermI L u0 E D O0 r0 phi0 rl phil
    let II := errorTermII L u0 E O0 r0 phi0 rl
    let III := errorTermIII L u0 E D O0 r0 phi0 Ol rl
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
    (hBPA : ∀ q ∈ R,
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
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1),
    ∀ q ∈ R,
      II q ≤ (185000000000 * L ^ 2 * A ^ 2 * U ^ (-2 : ℝ) * (max 0 (Real.log U) + p) +
        7600000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ)) * q.2 ^ (3 : ℝ) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) := by
  dsimp only
  intro hRPl hH1 hH2 hH3 hBPBs hBPBg hBPA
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
  have heps50 : 0 ≤ backgroundEps5 L A := by
    unfold backgroundEps5
    exact le_min (by norm_num) (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  have hRP := hRPl.trans (perturbationRegion_subset hp hvp hv0 heps5 heps50)
  have hRefined := hBPA
  have hRv : ∀ a ∈ E, 0 < partialV E r0 a := by
    intro a ha
    rw [hBPBs.2.2.1 a ha]
    positivity
  have hG0 := gamma_continuousOn hb (Subset.rfl : E ⊆ E) (fun a ha => (hRv a ha).ne')
  have hgc : ContinuousOn gamma (Ico u0 0) := hG0.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => ⟨ht,le_rfl,hvTop.trans hv1⟩)
  have hgp : ∀ t ∈ Ico u0 0, 0 < gamma t := fun t ht =>
    div_pos (hb.2.2.2.2.2.1 _ ⟨ht,le_rfl,hvTop.trans hv1⟩)
      (hRv _ ⟨ht,le_rfl,hvTop.trans hv1⟩)
  have hCone := bpPertA_coneInequalities_of_inputs hL hu0 (hvTop.trans hv1)
    (show 0 < A from ‹0 < A›) O0 r0 phi0 hb hnorm hBPBs
  have hx0 : ∀ t ∈ Ico u0 0, 0 ≤ x t := by
    intro t ht
    apply intervalIntegral.integral_nonneg ht.1
    intro a ha
    exact Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hgp a ⟨ha.1,ha.2.trans_lt ht.2⟩).le) _
  have hs0 : ∀ t ∈ Ico u0 0, 0 ≤ s t := by
    intro t ht
    apply intervalIntegral.integral_nonneg ht.1
    intro a ha
    have := (hgp a ⟨ha.1,ha.2.trans_lt ht.2⟩).le
    positivity
  have hpc0 := (DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.mono hRE
  have hrc0 := hb.2.2.2.1.continuousOn.mono hRE
  have hrcL := hl.2.2.2.1.continuousOn.mono hRD
  intro a ha
  have hau : a.1 ∈ Ico u0 0 := (hRE ha).1
  have hav : 0 ≤ a.2 := ha.2.1
  have hav1 : a.2 ≤ 1 := ((hRPl ha).2.2.1.trans (min_le_left _ _)).trans (hvp.trans hv0)
  let K := Icc u0 a.1 ×ˢ Icc 0 a.2
  have hKR : K ⊆ R := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans ha.1.2⟩,hq.2.1,hq.2.2.trans ha.2.2⟩
  have hsub : Icc u0 a.1 ⊆ Ico u0 0 := fun t ht => ⟨ht.1,ht.2.trans_lt hau.2⟩
  have hbc : ContinuousOn b (Icc u0 a.1) := by
    change ContinuousOn (fun u => ∫ t in u0..u, (L/2)*r0 (t,0)*gamma t) (Icc u0 a.1)
    apply Ext.continuousOn_primitive_Icc hau.1
    exact (continuousOn_const.mul (hb.2.2.2.1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hsub ht,le_rfl,hvTop.trans hv1⟩))).mul (hgc.mono hsub)
  have hxc : ContinuousOn x (Icc u0 a.1) := by
    apply Ext.continuousOn_primitive_Icc hau.1
    exact (continuousOn_id.abs.mul (hgc.mono hsub)).rpow_const (by norm_num)
  have hF1 : ∀ t ∈ Icc u0 a.1, Real.exp (-b t)*gamma t ≤ 2*A :=
    fun t ht => (hCone t (hsub ht)).1
  have hF3 : ∀ t ∈ Icc u0 a.1, Real.exp (-b t) ≤ t^2/|u0|^2 := by
    intro t ht
    have hh := (hCone t (hsub ht)).2.2.1.1
    simpa only [div_pow,sq_abs] using hh
  have hb0 : ∀ t ∈ Icc u0 a.1, 0 ≤ b t :=
    fun t ht => (hCone t (hsub ht)).2.2.1.2
  obtain ⟨_,_,_,hF4,_,_,_,_,_,_,_,_,_,hMon⟩ := hCone a.1 hau
  have hF7 : ∀ t ∈ Icc u0 a.1,
      Real.exp (-b t)*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*(s a.1)^2 := by
    intro t ht
    obtain ⟨_,_,_,_,_,_,_,_,h7,_⟩ := hCone t (hsub ht)
    exact source_F7_square hL (show 0 ≤ A from le_of_lt ‹0 < A›)
      (abs_pos.mpr (hsub ht).2.ne) (hx0 t (hsub ht)) (hs0 t (hsub ht))
      (hMon.2.1 (hsub ht) hau ht.2) h7
  have hqPower : ∀ t ∈ Icc u0 a.1,
      0 ≤ |t|^(1/(5*p) : ℝ) ∧ |t|^(1/(5*p) : ℝ) ≤ (max 1 |u0|)^(1/10 : ℝ) := by
    intro t ht
    refine ⟨by positivity,termII_small_cone_power hp (abs_pos.mpr (hsub ht).2.ne) ?_⟩
    rw [abs_of_neg (hsub ht).2,abs_of_neg hu0]
    linarith only [ht.1]
  have hP2 : ∀ t ∈ Icc u0 a.1, ∀ z ∈ Icc 0 a.2, lam^2*z^(2*p+1/2 : ℝ) ≤
      Real.exp (-b t)^2*|t| *|t|^(1/(5*p) : ℝ)*gamma t := by
    intro t ht z hz
    have hh := perturbationRegion_P2 (q := (t,z)) hp (hRPl (hKR ⟨ht,hz⟩)) (hgp t (hsub ht)).le
    change lam^2*z^(2*p+1/2 : ℝ) ≤ Real.exp (-2*b t)*|t|^(1+1/(5*p) : ℝ)*gamma t at hh
    have he : Real.exp (-2*b t) = Real.exp (-b t)^2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hrp : |t|^(1+1/(5*p) : ℝ) = |t| *|t|^(1/(5*p) : ℝ) := by
      rw [Real.rpow_add (abs_pos.mpr (hsub ht).2.ne),Real.rpow_one]
    simpa only [he,hrp,mul_assoc] using hh
  have hP3 : a.2^(1/(10*p) : ℝ)*s a.1 ≤ 1 := (hRPl ha).2.2.2.2.trans heps.2
  have henergy : ∀ z ∈ Icc 0 a.2,
      (∫ t in u0..a.1, |t| *(gamma t)⁻¹*(partialU E phi0 (t,z))^2) ≤ 50*L*|u0|^2 := by
    intro z hz
    have hmhi : hawkingMass (-L) E O0 r0 (u0,z) ≤ 1+L*u0^2 := by
      have hmem : (u0,z) ∈ R := hKR ⟨⟨le_rfl,hau.1⟩,hz⟩
      have hrBound := (hBPBg (u0,z) (hRP hmem)).1.1
      have hrSq := (sq_le_sq₀ (by linarith [hrBound.1] : 0 ≤ r0 (u0,z)) (abs_nonneg u0)).mpr hrBound.2
      rw [sq_abs] at hrSq
      exact (hBPBs.1 (u0,z) (hRE hmem)).2.trans
        (by nlinarith only [mul_le_mul_of_nonneg_left hrSq hL.le])
    have henergy := incoming_scalar_energy_compact hb hL.le hau
      (fun t ht => hRE (hKR ⟨ht,hz⟩)) (hgc.mono hsub)
      (fun t ht => hgp t (hsub ht)) (fun t ht => hRv _ (hRE (hKR ⟨ht,hz⟩)))
      (fun t ht => (hBPBg (t,z) (hRP (hKR ⟨ht,hz⟩))).1.1.1)
      (fun t ht => ((hBPBg (t,z) (hRP (hKR ⟨ht,hz⟩))).2.2.1.2).trans
        (by have he := exp_half_le; have := (hgp t (hsub ht)).le; nlinarith))
      (hBPBs.1 (a.1,z) (hRE (hKR ⟨⟨hau.1,le_rfl⟩,hz⟩))).1 hmhi
    simpa only [sq_abs] using henergy.trans
      (by nlinarith only [mul_nonneg hL.le (sq_nonneg u0)] : L*u0^2 ≤ 50*L*u0^2)
  exact termII_bound_of_refined (b := b) (gamma := gamma) (x := x)
    (q := fun t => |t|^(1/(5*p) : ℝ))
    (dR := fun q => rl q-r0 q) (phiU := partialU E phi0)
    hp hau hav hav1 hL (le_of_lt ‹0 < A›) (hs0 a.1 hau)
    hbc (hgc.mono hsub) hxc ((hrcL.sub hrc0).mono hKR) (hpc0.mono hKR)
    (fun t ht => hgp t (hsub ht)) hqPower hF1 hF3 hF7
    (perturbationRegion_P1 hp (hRPl ha)) hP3 hP2
    (fun q hq => (hRefined q (hKR hq)).2.2.1) henergy

end CriticalCollapse.BpChainB
