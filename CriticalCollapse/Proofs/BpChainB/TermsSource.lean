module

public import CriticalCollapse.Proofs.BpChainB.TermIISource
public import CriticalCollapse.Proofs.BpChainB.TermIIISource
public import CriticalCollapse.Proofs.BpChainB.TermIIActualBound
public import CriticalCollapse.Proofs.BpChainB.TermIIIActualBound
public import CriticalCollapse.Proofs.BpChainB.CompactIncomingEnergy
public import CriticalCollapse.Proofs.BpChainB.ErrorSplit

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-PERT-b#terms:
the actual Err split and all three explicit source term bounds. Each analytic
integration and the compact scalar energy follow from the source fields.
Only complete BP-BS, BP-BG and exact-representation predecessor conclusions
remain as named inputs. The graph's literal Term I power is preserved. -/
theorem bpPertB_terms_of_inputs {p : ℕ} (hp : 2 ≤ p)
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
      Q q ≤ 3 * (I q + II q + III q) ∧
      I q ≤ K5 L U A ^ 2 / (7 * U ^ 2) * q.2 ^ (3 / 2 : ℝ) *
        (lam ^ 2 * q.2 ^ (2 * p)) ∧
      II q ≤ (185000000000 * L ^ 2 * A ^ 2 * U ^ (-2 : ℝ) * (max 0 (Real.log U) + p) +
        7600000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ)) * q.2 ^ (3 : ℝ) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) ∧
      III q ≤ (21000000000000000 * L ^ 3 * A ^ 3 * U⁻¹ * q.2 ^ (67 / 20 : ℝ) +
        820000000000 * L ^ 2 * A ^ 3 * U * (max 1 U) ^ (1 / 10 : ℝ) * q.2 ^ (59 / 20 : ℝ) +
        730000000000000 * L ^ 2 * A ^ 2 * q.2 ^ (7 / 5 : ℝ) +
        1640000000000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ) * q.2 ^ (9 / 10 : ℝ)) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) := by
  dsimp only
  intro hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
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
  have hRefined := bpPertA_source_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 hv0U heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hBPExact
  have hII := bpPertB_termII_source_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 hv0U heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hRefined
  have hIII := bpPertB_termIII_source_of_inputs hp hL hA huTop hvTop hv1 hvp hv0 hv0U heps heps5 hS8
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hRPl hH1 hH2 hH3 hBPBs hBPBg hRefined
  have hEdge := bpPertA_edgeIdentities_of_inputs hL huTop hvTop hv1
    D O0 r0 phi0 Ol rl phil hb hl hRD hnorm hH1 hH2 hBPBs hBPExact
  have hRv : ∀ a ∈ E, 0 < partialV E r0 a := by
    intro a ha
    rw [hBPBs.2.2.1 a ha]
    positivity
  have hG0 := gamma_continuousOn hb (Subset.rfl : E ⊆ E) (fun a ha => (hRv a ha).ne')
  have hGL := gamma_continuousOn hl hRD (fun a ha => (hH1 a ha).ne')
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
  have hpcL := (DoubleNull.contDiffOn_partialU (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.mono hRD
  have hrc0 := hb.2.2.2.1.continuousOn.mono hRE
  have hrcL := hl.2.2.2.1.continuousOn.mono hRD
  have htc0 := theta_continuousOn hb hRE (fun a ha => (hRv a (hRE ha)).ne')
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
  refine ⟨?_,?_,?_,?_⟩
  · exact bpPertB_error_split hL.le hau hav hl hb (hKR.trans hRD) (hKR.trans hRE)
      (fun q hq => (hH1 q (hKR hq)).ne') (fun q hq => (hRv q (hRE (hKR hq))).ne')
      (fun q hq => (hEdge q (hKR hq)).2.1) (fun q hq => (hBPBg q (hRP (hKR hq))).1.1)
  · have hI := termI_bound_of_refined hp
      (show 0 ≤ K5 L |u0| A by unfold K5 K41 K42; positivity) hau hav
      (((hrcL.sqrt.mul hpcL).sub (hrc0.sqrt.mul hpc0)).mono hKR) hbc
      (fun t ht => (hCone t (hsub ht)).2.2.1.1)
      (fun t ht z hz => (hRefined (t,z) (hKR ⟨ht,hz⟩)).2.2.2.2.1)
    exact hI.trans (by
      have hpv : a.2^(2*p+3/2 : ℝ) ≤ a.2^(2*p) := by
        rw [← Real.rpow_natCast a.2 (2*p)]
        apply Real.rpow_le_rpow_of_exponent_ge' hav hav1 (by positivity)
        push_cast
        linarith
      have hc : 0 ≤ K5 L |u0| A^2/(7*|u0|^2)*a.2^(3/2 : ℝ)*lam^2 := by positivity
      have hm := mul_le_mul_of_nonneg_left hpv hc
      convert hm using 1 <;> ring)
  · exact hII a ha
  · exact hIII a ha

end CriticalCollapse.BpChainB
