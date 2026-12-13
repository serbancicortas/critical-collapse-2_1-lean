module

public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2). Adding an outgoing chart term
to a moving-fibre field adds its fixed right-interval jets to each
right trace. The term may include the logarithmic power Jacobian and
the clipped cone anomaly. -/
theorem rrF1T2_rightAddedTrace {ι : Type*} {l : Filter ι}
    {a b : ℝ} {V : ι → ℝ} {B : ℝ → ℝ} {L : ι → ℝ → ℝ} {d₁ d₂ d₃ : ℝ}
    (hab : a < b) (hB : ContDiffOn ℝ 3 B (Icc a b))
    (hV : Tendsto V l (𝓝[Icc a b] a))
    (hf : ∀ᶠ u in l, V u ∈ Ioc a b ∧ ContDiffOn ℝ 3 (L u) (Icc a (V u))) :
    let J := fun u => Icc a (V u)
    let G := fun u t => L u t + B t
    Tendsto (fun u => derivWithin (L u) (J u) (V u)) l (𝓝 d₁) →
    Tendsto (fun u => iteratedDerivWithin 2 (L u) (J u) (V u)) l (𝓝 d₂) →
    Tendsto (fun u => iteratedDerivWithin 3 (L u) (J u) (V u)) l (𝓝 d₃) →
    Tendsto (fun u => derivWithin (G u) (J u) (V u)) l
      (𝓝 (d₁ + derivWithin B (Icc a b) a)) ∧
    Tendsto (fun u => iteratedDerivWithin 2 (G u) (J u) (V u)) l
      (𝓝 (d₂ + iteratedDerivWithin 2 B (Icc a b) a)) ∧
    Tendsto (fun u => iteratedDerivWithin 3 (G u) (J u) (V u)) l
      (𝓝 (d₃ + iteratedDerivWithin 3 B (Icc a b) a)) := by
  intro J G hd₁ hd₂ hd₃
  let I := Icc a b
  have ha : a ∈ I := ⟨le_rfl,hab.le⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have limits {j : ℕ} (hj : j ≤ 3) {d : ℝ}
      (hd : Tendsto (fun u => iteratedDerivWithin j (L u) (J u) (V u)) l (𝓝 d)) :
      Tendsto (fun u => iteratedDerivWithin j (G u) (J u) (V u)) l
        (𝓝 (d + iteratedDerivWithin j B I a)) := by
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have t := ((hB.continuousOn_iteratedDerivWithin hj' hI) a ha).tendsto.comp hV
    apply (hd.add t).congr'
    filter_upwards [hf] with u hu
    have sub : J u ⊆ I := Icc_subset_Icc_right hu.1.2
    have hJ : UniqueDiffOn ℝ (J u) := uniqueDiffOn_Icc hu.1.1
    have hx : V u ∈ J u := ⟨hu.1.1.le,le_rfl⟩
    have hB' : iteratedDerivWithin j B (J u) (V u) = iteratedDerivWithin j B I (V u) := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset sub hJ hI (hB.of_le hj') hx]
    change iteratedDerivWithin j (L u) (J u) (V u) + iteratedDerivWithin j B I (V u) = _
    rw [← hB']
    exact (iteratedDerivWithin_fun_add hx hJ ((hu.2.of_le hj') _ hx)
      (((hB.mono sub).of_le hj') _ hx)).symm
  refine ⟨?_, limits (by decide) hd₂, limits (by decide) hd₃⟩
  simpa only [iteratedDerivWithin_one] using limits (j := 1) (by decide)
    (by simpa only [iteratedDerivWithin_one] using hd₁)

end CriticalCollapse.RrChainC
