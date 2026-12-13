module

public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis
public import CriticalCollapse.Proofs.BpChainB.Refined
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology MeasureTheory

/-- Graph node BP-PERT-b: full source
error estimate from the complete BP-PERT-a, BP-BS and literal graph terms
conclusions. The stronger cited Term I estimate is proved from a5, so the
weaker graph I clause is retained without a strengthened predecessor binder. -/
theorem bpPertB_of_inputs {p : ℕ} (hp : 2 ≤ p) {L u0 A lam uTop vTop v1 : ℝ}
    (hL : 0 < L) (hu0 : u0 < 0) (hA : 0 < A)
    (huTop : uTop ∈ Ico u0 0) (hvTop : vTop ∈ Icc (0 : ℝ) 1) (hv1 : vTop ≤ v1)
    (D : Set (ℝ × ℝ)) (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ)
    (hb : IsDoubleNullSolution 2 (-L) (Ico u0 0 ×ˢ Icc 0 v1) O0 r0 phi0)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hRD : Icc u0 uTop ×ˢ Icc 0 vTop ⊆ D) :
    let E := Ico u0 0 ×ˢ Icc 0 v1
    let R := Icc u0 uTop ×ˢ Icc 0 vTop
    let U := |u0|
    let g0 := Model2.renormLapse E O0 r0
    let gl := Model2.renormLapse D Ol rl
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB L u0 E O0 r0 (u,0)
    let s := coneS L u0 E O0 r0
    let x := coneX u0 E O0 r0
    let Theta := thetaIntegralDifference E D r0 phi0 rl phil
    let Q := errorIntegral L u0 E D O0 r0 phi0 Ol rl phil
    let I := errorTermI L u0 E D O0 r0 phi0 rl phil
    let II := errorTermII L u0 E O0 r0 phi0 rl
    let III := errorTermIII L u0 E D O0 r0 phi0 Ol rl
    ∀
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
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1)
    (hBPTerms : ∀ q ∈ R,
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
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ))),
    ∀ q ∈ R,
      Q q ≤ Cb p L U A * q.2 ^ (9 / 10 : ℝ) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) ∧
      Cb p L U A * q.2 ^ (9 / 10 : ℝ) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) ≤
        Cb p L U A * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) := by
  dsimp only
  intro hBPBs hBPA hBPTerms
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let R := Icc u0 uTop ×ˢ Icc 0 vTop
  let b := fun u => coneB L u0 E O0 r0 (u,0)
  have hRE : R ⊆ E := fun q hq => ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩, hq.2.1,hq.2.2.trans hv1⟩
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  have hCone : ∀ t ∈ Ico u0 0, (t,(0 : ℝ)) ∈ E :=
    fun t ht => ⟨ht,le_rfl,hvTop.1.trans hv1⟩
  obtain ⟨_, _, hRv, _, _, hDecay, _⟩ := hBPBs
  have hgammaC : ContinuousOn (fun t => Model2.renormLapse E O0 r0 (t,0)) (Ico u0 0) := by
    apply (hb.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hCone).div
      ((DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hCone)
    intro t ht
    change partialV E r0 (t,0) ≠ 0
    rw [hRv _ (hCone t ht)]
    positivity
  apply error_bound_of_cited_terms hp hL hu0 hA E D R O0 r0 phi0 Ol rl phil
    (fun q hq => ⟨hq.2.1, hq.2.2.trans hvTop.2⟩)
  intro q hq
  obtain ⟨hQ, _, hII, hIII⟩ := hBPTerms q hq
  refine ⟨hQ, ?_, hII, hIII⟩
  have hqu : q.1 ∈ Ico u0 0 := (hRE hq).1
  have hqv : 0 ≤ q.2 := hq.2.1
  have hSub : Icc u0 q.1 ×ˢ Icc 0 q.2 ⊆ R := fun z hz =>
    ⟨⟨hz.1.1,hz.1.2.trans hq.1.2⟩,hz.2.1,hz.2.2.trans hq.2.2⟩
  have hC : ContinuousOn (fun z => Real.sqrt (rl z) * partialU D phil z -
      Real.sqrt (r0 z) * partialU E phi0 z) (Icc u0 q.1 ×ˢ Icc 0 q.2) :=
    (((hl.2.2.2.1.continuousOn.mono (hSub.trans hRD)).sqrt).mul
      ((DoubleNull.contDiffOn_partialU (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.mono (hSub.trans hRD))).sub
      (((hb.2.2.2.1.continuousOn.mono (hSub.trans hRE)).sqrt).mul
        ((DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.mono (hSub.trans hRE)))
  have hbC : ContinuousOn b (Icc u0 q.1) := by
    change ContinuousOn (fun u => ∫ t in u0..u,
      (L / 2) * r0 (t,0) * Model2.renormLapse E O0 r0 (t,0)) (Icc u0 q.1)
    have hsub : Icc u0 q.1 ⊆ Ico u0 0 := fun t ht => ⟨ht.1,ht.2.trans_lt hqu.2⟩
    apply Ext.continuousOn_primitive_Icc hqu.1
    exact (continuousOn_const.mul (hb.2.2.2.1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hCone t (hsub ht)))).mul (hgammaC.mono hsub)
  apply termI_bound_of_refined hp (show 0 ≤ K5 L |u0| A by unfold K5 K41 K42; positivity) hqu hqv hC hbC
    (fun t ht => (hDecay t ⟨ht.1,ht.2.trans_lt hqu.2⟩).2)
  intro t ht z hz
  exact (hBPA (t,z) (hSub ⟨ht,hz⟩)).2.2.2.2.1

end CriticalCollapse.BpChainB
