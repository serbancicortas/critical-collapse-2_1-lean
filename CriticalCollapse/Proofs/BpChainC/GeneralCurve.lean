module

public import CriticalCollapse.Proofs.BpChainC.GeneralCurveAnalysis
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology BpChainB DoubleNull

/-- Graph node BP-CURVE, every integer p >= 2, in the
source bar-coordinate exterior rectangle E. Every clause of BP-BS is
retained. Smoothness and within-domain derivatives use the frozen solution
carrier. The positive cutoffs are those fixed before lambda. -/
theorem bpCurve_of_inputs {p : ℕ} (hp : 2 ≤ p) {L u0 v1 A lam epsPrime v0Prime : ℝ}
    (hL : 0 < L) (hu0 : u0 < 0) (hv1 : 0 ≤ v1) (hA : 0 < A)
    (hlam : lam ≠ 0) (heps : 0 < epsPrime) (hv0 : 0 < v0Prime)
    (O r phi : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 3 (-L) (Ico u0 0 ×ˢ Icc 0 v1) O r phi) :
    let E := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := fun u => Model2.renormLapse E O r (u, 0)
    let b := fun u => coneB L u0 E O r (u, 0)
    let s := coneS L u0 E O r
    let vSharp := curveHeight p lam b gamma
    ∀ (BP_BS : (∀ q ∈ E, 1 ≤ hawkingMass (-L) E O r q ∧ hawkingMass (-L) E O r q ≤ 1 + L * r q ^ 2) ∧
      (∀ u ∈ Ico u0 0, 8 / (L * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E r q = (1 / 2 : ℝ) * Real.exp (-coneB L u0 E O r q)) ∧
      AntitoneOn (fun u => O (u, 0)) (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, Real.exp (-b u) * gamma u = 2 * O (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * A) ∧
      (∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / u0) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) ∧
      MonotoneOn s (Ico u0 0) ∧ MonotoneOn b (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) =
        (4 / L) * (Real.exp (b u) - 1))),
    ContinuousOn vSharp (Ico u0 0) ∧
    (∀ u ∈ Ico u0 0, 0 < vSharp u ∧
      |lam| * vSharp u ^ p = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (gamma u)) ∧
    Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
    ∃ uC ∈ Ioo u0 0, ∀ u ∈ Ico uC 0,
      (u, vSharp u) ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s := by
  dsimp only
  intro BP_BS
  let E := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := fun u => Model2.renormLapse E O r (u, 0)
  let b := fun u => coneB L u0 E O r (u, 0)
  let s := coneS L u0 E O r
  obtain ⟨hmass, hgamma, hdv, hOanti, hOg, hlog, hblim, hsb, hsmono, hbmono, hint⟩ := BP_BS
  have hmap : MapsTo (fun u : ℝ => (u, (0 : ℝ))) (Ico u0 0) E :=
    fun _ hu => ⟨hu, le_rfl, hv1⟩
  have hdvpos : ∀ u ∈ Ico u0 0, 0 < partialV E r (u, 0) := by
    intro u hu
    rw [hdv _ (hmap hu)]
    positivity
  have hγpos : ∀ u ∈ Ico u0 0, 0 < gamma u := by
    intro u hu
    exact (div_pos (by norm_num : (0 : ℝ) < 8)
      (mul_pos hL (sq_pos_of_ne_zero hu.2.ne))).trans_le (hgamma u hu)
  have hV : ContinuousOn (fun u : ℝ => partialV E r (u, 0)) (Ico u0 0) :=
    ((contDiffOn_partialV (n := 0) (hsol.2.2.2.1.of_le (by norm_num))
      hsol.2.1).continuousOn).comp (by fun_prop) hmap
  have hO : ContinuousOn (fun u : ℝ => O (u, 0)) (Ico u0 0) :=
    hsol.2.2.1.continuousOn.comp (by fun_prop) hmap
  have hγcont : ContinuousOn gamma (Ico u0 0) :=
    hO.div hV (fun u hu => (hdvpos u hu).ne')
  have hbEq : EqOn b (fun u => -Real.log (2 * partialV E r (u, 0))) (Ico u0 0) := by
    intro u hu
    change b u = -Real.log (2 * partialV E r (u, 0))
    rw [hdv _ (hmap hu)]
    change b u = -Real.log (2 * ((1 / 2 : ℝ) * Real.exp (-b u)))
    rw [show 2 * ((1 / 2 : ℝ) * Real.exp (-b u)) = Real.exp (-b u) by ring, Real.log_exp, neg_neg]
  have hbcont : ContinuousOn b (Ico u0 0) := by
    apply ContinuousOn.congr _ hbEq
    exact ((continuousOn_const.mul hV).log (fun u hu => (mul_pos (by norm_num) (hdvpos u hu)).ne')).neg
  have hu00 : u0 ∈ Ico u0 0 := ⟨le_rfl, hu0⟩
  have hb0 : b u0 = 0 := by simp [b, coneB]
  have hs0 : s u0 = 0 := by simp [s, coneS]
  have hbpos : ∀ u ∈ Ico u0 0, 0 ≤ b u := by
    intro u hu
    have hh : b u0 ≤ b u := hbmono hu00 hu hu.1
    simpa only [hb0] using hh
  have hspos : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hh : s u0 ≤ s u := hsmono hu00 hu hu.1
    simpa only [hs0] using hh
  refine ⟨curveHeight_continuousOn hp hlam hbcont hγcont, ?_,
    curveHeight_tendsto hp hlam hu0 hA hγpos (fun u hu => (hOg u hu).2)
      (fun u hu => (hlog u hu).2), ?_⟩
  · intro u hu
    simpa only [b, gamma, E] using
      curveHeight_identity (b := b) hp hlam hu.2 (hγpos u hu)
  · exact curveHeight_mem_region hp hlam hu0 hA heps hv0 hγpos
      (fun u hu => (hOg u hu).2) (fun u hu => (hlog u hu).2) hbpos hspos hsb

end CriticalCollapse.BpChainC.General
