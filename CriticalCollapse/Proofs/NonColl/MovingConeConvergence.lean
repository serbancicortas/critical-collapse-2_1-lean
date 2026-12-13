module

public import CriticalCollapse.Proofs.NonColl.SharedRadialInterval

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §§5–6 and BRANCH-NEGATIVE L.317–326). The fixed exterior
comparison cutoff may correspond to a moving endpoint in the common
mixed-data chart. The complete BN-05e estimates imply convergence of
the actual twice-radius datum of the larger retained cone. -/
theorem mainNoncollapsingProposition_convergenceOnCIn_atMovingEndpoint_of_inputs
    {c η a V₀ Vsharp c₀ εdiff : ℝ}
    {r₀ d₀ : ℝ → ℝ} {r φ comparison : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (ha : a < 0) (hsharp : 0 < Vsharp) (hwidth : Vsharp ≤ V₀)
    (hc₀ : 0 < c₀) (hεdiff : 0 < εdiff)
    (hr₀ : DifferentiableOn ℝ r₀ (Icc 0 V₀))
    (hLower : ∀ V ∈ Icc 0 V₀,
      c₀ * |a| ^ (c ^ 2 + 2) ≤ derivWithin r₀ (Icc 0 V₀) V)
    (hrIn : 0 < r₀ (Vsharp / 2))
    (hCharts : ∀ ε ∈ Ioo (0 : ℝ) εdiff,
      let z := comparison ε Vsharp
      z ≤ b ε ∧ BijOn (r ε) (Icc a z) (Icc 0 (r ε z)) ∧
      StrictMonoOn (r ε) (Icc a (b ε)))
    (hBN05e :
      let z := fun ε => comparison ε Vsharp
      let d := fun ε ρ => φ ε (Function.invFunOn (r ε) (Icc a (z ε)) ρ)
      ∃ C > 0, ContDiffOn ℝ 2 d₀ (Icc 0 (r₀ V₀)) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εdiff,
        ContDiffOn ℝ 2 (d ε) (Icc 0 (r ε (z ε))) ∧
        (∀ i ≤ 2, ∀ ρ ∈ Icc 0 (r ε (z ε)),
          |iteratedDerivWithin i (d ε) (Icc 0 (r ε (z ε))) ρ -
            iteratedDerivWithin i d₀ (Icc 0 (r₀ V₀)) ρ| ≤ C * ε) ∧
        ∀ w ∈ Icc 0 Vsharp,
          |r ε (comparison ε w) - r₀ w| ≤ C * ε * |a| ^ (c ^ 2 + 2 - 2 * η)) :
    let rIn := r₀ (Vsharp / 2)
    let d := fun ε ρ => φ ε (Function.invFunOn
      (fun v => 2 * r ε v) (Icc a (b ε)) (2 * ρ))
    ∃ εfam > 0, ∃ C > 0,
      εfam ≤ εdiff ∧ ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εfam,
        rIn < r ε (comparison ε Vsharp) ∧ rIn < r ε (b ε) ∧
        ContDiffOn ℝ 2 (d ε) (Icc 0 rIn) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (d ε) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε := by
  intro rIn d
  let z := fun ε => comparison ε Vsharp
  let dShort := fun ε ρ => φ ε (Function.invFunOn (r ε) (Icc a (z ε)) ρ)
  obtain ⟨C,hC,hd₀,hLocal⟩ := hBN05e
  let E := C * |a| ^ (c ^ 2 + 2 - 2 * η)
  let μ := c₀ * |a| ^ (c ^ 2 + 2) * (Vsharp - Vsharp / 2) / 2
  have haAbs : 0 < |a| := abs_pos.mpr ha.ne
  have hE : 0 < E := mul_pos hC (Real.rpow_pos_of_pos haAbs _)
  have hμ : 0 < μ := div_pos
    (mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos haAbs _)) (by linarith)) (by norm_num)
  have hBgCover : rIn ≤ r₀ V₀ := by
    have h := bn10_radiusMargins (E := 0) (ε := 0) (R := r₀ Vsharp) ha hc₀ hsharp
      hwidth hr₀ hLower (by simp) (by simpa only [zero_mul] using hμ.le)
    change r₀ (Vsharp / 2) ≤ r₀ V₀
    linarith [h.2.2.1,h.2.2.2]
  let εfam := min εdiff (μ / E)
  refine ⟨εfam,lt_min hεdiff (div_pos hμ hE),C,hC,min_le_left _ _,
    hd₀.mono (Icc_subset_Icc le_rfl hBgCover),?_⟩
  intro ε hε
  obtain ⟨hDiff,hCap⟩ := lt_min_iff.mp hε.2
  have hAdmissible : ε ∈ Ioo (0 : ℝ) εdiff := ⟨hε.1,hDiff⟩
  obtain ⟨hdShort,hEstimate,hRadius⟩ := hLocal ε hAdmissible
  have hError : |r ε (z ε) - r₀ Vsharp| ≤ E * ε := by
    simpa only [z,E,mul_right_comm C] using hRadius Vsharp ⟨hsharp.le,le_rfl⟩
  have hSmall : E * ε ≤ μ := by
    rw [mul_comm]
    exact (le_div_iff₀ hE).mp hCap.le
  have hMargin := (bn10_radiusMargins ha hc₀ hsharp hwidth hr₀ hLower hError hSmall).2.1
  have hR : rIn < r ε (z ε) := (lt_add_of_pos_right rIn hμ).trans_le hMargin
  obtain ⟨hzb,hBij,hMono⟩ := hCharts ε hAdmissible
  have hNested : Icc a (z ε) ⊆ Icc a (b ε) := Icc_subset_Icc le_rfl hzb
  have hRadialSub : Icc (0 : ℝ) rIn ⊆ Icc 0 (r ε (z ε)) :=
    Icc_subset_Icc le_rfl hR.le
  have hz : a ≤ z ε := by
    have hZero : (0 : ℝ) ∈ Icc 0 (r ε (z ε)) := ⟨le_rfl,hrIn.le.trans hR.le⟩
    obtain ⟨x,hx,_⟩ := hBij.surjOn hZero
    exact hx.1.trans hx.2
  have hEnds := hMono.monotoneOn (hNested ⟨hz,le_rfl⟩)
    ⟨hz.trans hzb,le_rfl⟩ hzb
  have hEq : EqOn (dShort ε) (d ε) (Icc 0 rIn) := by
    intro ρ hρ
    let x := Function.invFunOn (r ε) (Icc a (z ε)) ρ
    have hx := hBij.surjOn.mapsTo_invFunOn (hRadialSub hρ)
    have hrx : r ε x = ρ := hBij.invOn_invFunOn.2 (hRadialSub hρ)
    have hinj : InjOn (fun v => 2 * r ε v) (Icc a (b ε)) := by
      intro p hp q hq heq
      exact hMono.injOn hp hq (by linarith)
    have hid := hinj.leftInvOn_invFunOn (hNested hx)
    change Function.invFunOn (fun v => 2 * r ε v) (Icc a (b ε)) (2 * r ε x) = x at hid
    rw [hrx] at hid
    change φ ε x = φ ε (Function.invFunOn (fun v => 2 * r ε v) (Icc a (b ε)) (2 * ρ))
    rw [hid]
  refine ⟨hR,hR.trans_le hEnds,(hdShort.mono hRadialSub).congr hEq.symm,?_⟩
  intro i hi ρ hρ
  rw [← iteratedDerivWithin_congr hEq hρ]
  exact mainNoncollapsing_convergenceOnCIn_restrict hrIn hR.le hBgCover hdShort hd₀
    (fun j hj s hs => hEstimate j hj s (hRadialSub hs)) i hi ρ hρ

end CriticalCollapse.NonColl
