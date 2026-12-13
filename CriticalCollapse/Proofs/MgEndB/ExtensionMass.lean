module

public import CriticalCollapse.Proofs.MgEndB.CubicExtension
public import CriticalCollapse.Proofs.Elem.DataMass

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory intervalIntegral

/-- The old data mass is invariant under the cubic continuation, with
within-domain derivatives compared on their respective closed carriers. -/
theorem cubicExtension_dataMass {Λ R Re ρ : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hRRe : R ≤ Re) (hd : ContDiffOn ℝ 3 d (Icc 0 R)) (hρ : ρ ∈ Icc 0 R) :
    Elem.dataMass Λ Re (cubicExtension R d) ρ = Elem.dataMass Λ R d ρ := by
  let de := cubicExtension R d
  have hc : ContDiff ℝ 3 de := cubicExtension_contDiff hR hd
  have he : EqOn de d (Icc 0 R) := cubicExtension_eqOn hR hd
  have hder : ∀ x ∈ Icc 0 R,
      derivWithin de (Icc 0 Re) x = derivWithin d (Icc 0 R) x := by
    intro x hx
    rw [← derivWithin_subset (Icc_subset_Icc_right hRRe) ((uniqueDiffOn_Icc hR) x hx)
      ((hc.differentiable (by norm_num) x).differentiableWithinAt)]
    exact derivWithin_congr he (he hx)
  have hΩ : ∀ x ∈ Icc 0 R, Elem.dataOmega2 Re de x = Elem.dataOmega2 R d x := by
    intro x hx
    unfold Elem.dataOmega2
    congr 1
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    dsimp only
    rw [hder t ⟨ht.1,ht.2.trans hx.2⟩]
  have hInt : (∫ t in (0:ℝ)..ρ, Elem.dataOmega2 Re de t*t) =
      ∫ t in (0:ℝ)..ρ, Elem.dataOmega2 R d t*t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hρ.1] at ht
    dsimp only
    rw [hΩ t ⟨ht.1,ht.2.trans hρ.2⟩]
  dsimp only [Elem.dataMass]
  rw [hΩ ρ hρ,hInt]

end CriticalCollapse.MgEndB
