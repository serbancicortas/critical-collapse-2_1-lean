module

public import CriticalCollapse.Proofs.C3Fwd.FullJetConsequences
public import CriticalCollapse.Proofs.P51x289.LocalLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology GtCt14 P51x289

/-- P53G-CONV (P52-GAPS L249–273), full compact Frechet convergence
and C1 bounds from actual all-order coordinate rates. -/
theorem p53gConv_exterior_jet_consequences {m : ℕ} {a T χ : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (ha : a < 0) (ha1 : |a| ≤ 1) (hT : 0 < T) (hχ : 0 < χ)
    (hf : ContDiffOn ℝ m f (exterior a T))
    (hF : ∀ ε : ℝ, 0 < ε → ε < -a → ContDiffOn ℝ m (F ε) (exteriorAux a ε T))
    (hrate : ∀ ε₀ ∈ Ioo 0 (-a), ∃ C ≥ 1, ∀ ε ∈ Ioc 0 ε₀,
      JetDist m (exteriorAux a ε₀ T) (F ε) f (C*ε^χ)) :
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -a → ∃ M ≥ 1,
      (∀ ε ∈ Ioc 0 ε₀, ∀ j ≤ m, ∀ p ∈ exteriorAux a ε₀ T,
        ‖iteratedFDerivWithin ℝ j (F ε) (exteriorAux a ε₀ T) p‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ j (F ε) (exteriorAux a ε₀ T) p-
          iteratedFDerivWithin ℝ j f (exteriorAux a ε₀ T) p‖ ≤ M*ε^χ) ∧
      (∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ → ∀ j ≤ m,
        ∀ p ∈ exteriorAux a ε₀ T,
        ‖iteratedFDerivWithin ℝ j (F δ) (exteriorAux a ε₀ T) p-
          iteratedFDerivWithin ℝ j (F ε) (exteriorAux a ε₀ T) p‖ ≤ M*ε^χ)) ∧
    localCkLimit m a T F f := by
  constructor
  all_goals
    intro ε₀ hε₀ hε₀a
    let D := exteriorAux a ε₀ T
    have hab : a < -ε₀ := by linarith only [hε₀a]
    have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
    have hsub : D ⊆ exterior a T := prod_mono
      (fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε₀)⟩) Subset.rfl
    obtain ⟨C,hC,hc⟩ := hrate ε₀ ⟨hε₀,hε₀a⟩
    have he1 : ε₀ ≤ 1 := by
      rw [abs_of_neg ha] at ha1
      exact hε₀a.le.trans ha1
    have hh := p53gConv_compact_jet_consequences (isCompact_Icc.prod isCompact_Icc) hD m
      (by linarith : 0 ≤ C) hχ hε₀ he1 (hf.mono hsub)
      (fun ε hε => (hF ε hε.1 (hε.2.trans_lt hε₀a)).mono
        (prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl)) hc
  · exact hh.1
  · exact hh.2

end CriticalCollapse.C3Fwd
