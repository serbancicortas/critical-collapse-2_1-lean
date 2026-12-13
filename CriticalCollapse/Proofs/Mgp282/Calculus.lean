module

public import CriticalCollapse.Proofs.Mgp282.Carriers

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L582): radial coordinate derivative. -/
lemma radial_partialV {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) : partialV U (fun p => p.2) q = 1 := by
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt
    (L := ContinuousLinearMap.snd ℝ ℝ ℝ) hasFDerivWithinAt_snd hu]
  simp

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L582): the classical radial
product rule gives the stated first derivative of Ψ. -/
lemma psi_partialV {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q)
    (hw : DifferentiableWithinAt ℝ (partialV U w) U q) :
    partialV U (psi U w) q = 3 / 2 * q.2 ^ (1 / 2 : ℝ) * partialV U w q +
      q.2 ^ (3 / 2 : ℝ) * partialV U (partialV U w) q := by
  have hd : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => p.2 ^ (3 / 2 : ℝ)) U q :=
    differentiableWithinAt_snd.rpow_const (Or.inr (by norm_num))
  have hp := partialV_comp_real (h := fun x : ℝ => x ^ (3 / 2 : ℝ)) hu
    (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))) differentiableWithinAt_snd
  rw [radial_partialV hu] at hp
  norm_num at hp
  unfold psi
  rw [DoubleNull.partialV_mul hu hd hw, hp]

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L582): Ψ and its radial derivative
are continuous whenever the two source radial derivatives of w are continuous. -/
lemma psi_regular {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hw : DifferentiableOn ℝ (partialV U w) U)
    (hw2 : ContinuousOn (partialV U (partialV U w)) U) :
    DifferentiableOn ℝ (psi U w) U ∧ ContinuousOn (partialV U (psi U w)) U := by
  have c1 : Continuous (fun q : ℝ × ℝ => q.2 ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_snd
  have c3 : Continuous (fun q : ℝ × ℝ => q.2 ^ (3 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_snd
  refine ⟨fun q hq => ?_, ?_⟩
  · exact (differentiableWithinAt_snd.rpow_const (Or.inr (by norm_num))).mul (hw q hq)
  · exact (((continuousOn_const.mul c1.continuousOn).mul hw.continuousOn).add
      (c3.continuousOn.mul hw2)).congr (fun q hq => psi_partialV (hu q hq) (hw q hq))

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L580): first radial derivative of B. -/
lemma sourceB_partialV {U : Set (ℝ × ℝ)} {gb : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q)
    (hb : DifferentiableWithinAt ℝ (partialU U gb) U q) :
    partialV U (sourceB U gb) q = partialU U gb q +
      q.2 * partialV U (partialU U gb) q := by
  unfold sourceB
  rw [DoubleNull.partialV_mul hu differentiableWithinAt_snd hb, radial_partialV hu]
  ring

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L580): second radial derivative of B,
without requiring a third full derivative of gamma-bar. -/
lemma sourceB_partialV_two {U : Set (ℝ × ℝ)} {gb : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hb : DifferentiableOn ℝ (partialU U gb) U)
    (hbr : DifferentiableOn ℝ (partialV U (partialU U gb)) U)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    partialV U (partialV U (sourceB U gb)) q =
      2 * partialV U (partialU U gb) q +
        q.2 * partialV U (partialV U (partialU U gb)) q := by
  rw [Calc.partialV_congr (fun p hp => sourceB_partialV (hu p hp) (hb p hp)) hq,
    DoubleNull.partialV_add (g := fun p => p.2 * partialV U (partialU U gb) p)
      (hu q hq) (hb q hq) (differentiableWithinAt_snd.mul (hbr q hq)),
    DoubleNull.partialV_mul (hu q hq) differentiableWithinAt_snd (hbr q hq),
    radial_partialV (hu q hq)]
  ring

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L583): classical second radial
product rule, using existence of the source first derivatives. -/
lemma product_partialV_two {U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hf : DifferentiableOn ℝ f U)
    (hg : DifferentiableOn ℝ g U) (hfr : DifferentiableOn ℝ (partialV U f) U)
    (hgr : DifferentiableOn ℝ (partialV U g) U) {q : ℝ × ℝ} (hq : q ∈ U) :
    partialV U (partialV U (fun p => f p * g p)) q =
      partialV U (partialV U f) q * g q +
      2 * partialV U f q * partialV U g q + f q * partialV U (partialV U g) q := by
  have he : EqOn (partialV U (fun p => f p * g p))
      (fun p => partialV U f p * g p + f p * partialV U g p) U :=
    fun p hp => DoubleNull.partialV_mul (hu p hp) (hf p hp) (hg p hp)
  rw [Calc.partialV_congr he hq,
    DoubleNull.partialV_add (f := fun p => partialV U f p * g p)
      (g := fun p => f p * partialV U g p) (hu q hq)
      ((hfr q hq).mul (hg q hq)) ((hf q hq).mul (hgr q hq)),
    DoubleNull.partialV_mul (hu q hq) (hfr q hq) (hg q hq),
    DoubleNull.partialV_mul (hu q hq) (hf q hq) (hgr q hq)]
  ring

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L580): the two radial derivatives
of B exist and are continuous under exactly the listed geometric regularity. -/
lemma sourceB_regular {U : Set (ℝ × ℝ)} {gb : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hb : DifferentiableOn ℝ (partialU U gb) U)
    (hbr : DifferentiableOn ℝ (partialV U (partialU U gb)) U)
    (hbrr : ContinuousOn (partialV U (partialV U (partialU U gb))) U) :
    DifferentiableOn ℝ (sourceB U gb) U ∧
    DifferentiableOn ℝ (partialV U (sourceB U gb)) U ∧
    ContinuousOn (partialV U (partialV U (sourceB U gb))) U := by
  have he : EqOn (partialV U (sourceB U gb))
      (fun p => partialU U gb p + p.2 * partialV U (partialU U gb) p) U :=
    fun p hp => sourceB_partialV (hu p hp) (hb p hp)
  refine ⟨fun q hq => differentiableWithinAt_snd.mul (hb q hq), ?_, ?_⟩
  · intro q hq
    exact ((hb q hq).add (differentiableWithinAt_snd.mul (hbr q hq))).congr
      (fun p hp => he hp) (he hq)
  · exact ((continuousOn_const.mul hbr.continuousOn).add
      (continuous_snd.continuousOn.mul hbrr)).congr
        (fun q hq => sourceB_partialV_two hu hb hbr hq)

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L583): the expanded source G is
continuous; its definition is the actual second radial derivative of B X. -/
lemma sourceG_regular {U : Set (ℝ × ℝ)} {gb X : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hB : DifferentiableOn ℝ (sourceB U gb) U)
    (hBr : DifferentiableOn ℝ (partialV U (sourceB U gb)) U)
    (hBrr : ContinuousOn (partialV U (partialV U (sourceB U gb))) U)
    (hX : DifferentiableOn ℝ X U) (hXr : DifferentiableOn ℝ (partialV U X) U)
    (hXrr : ContinuousOn (partialV U (partialV U X)) U) :
    (∀ q ∈ U, sourceG U gb X q = Real.sqrt q.2 *
      (partialV U (partialV U (sourceB U gb)) q * X q +
        2 * partialV U (sourceB U gb) q * partialV U X q +
        sourceB U gb q * partialV U (partialV U X) q)) ∧
    ContinuousOn (sourceG U gb X) U := by
  have he : ∀ q ∈ U, sourceG U gb X q = Real.sqrt q.2 *
      (partialV U (partialV U (sourceB U gb)) q * X q +
        2 * partialV U (sourceB U gb) q * partialV U X q +
        sourceB U gb q * partialV U (partialV U X) q) := by
    intro q hq
    unfold sourceG
    rw [product_partialV_two hu hB hX hBr hXr hq]
  refine ⟨he, ?_⟩
  exact ((Real.continuous_sqrt.comp continuous_snd).continuousOn.mul
    (((hBrr.mul hX.continuousOn).add
      ((continuousOn_const.mul hBr.continuousOn).mul hXr.continuousOn)).add
        (hB.continuousOn.mul hXrr))).congr he

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L584): H is continuous away
from the centre, by the displayed source formula and continuity of its factors. -/
lemma sourceH_continuousOn {U : Set (ℝ × ℝ)} {Λ : ℝ} {gb gam X w : ℝ × ℝ → ℝ}
    (hr : ∀ q ∈ U, q.2 ≠ 0) (hgb : ContinuousOn gb U)
    (hgam : ContinuousOn gam U) (hX : ContinuousOn X U)
    (hgbr : ContinuousOn (partialV U gb) U) (hp : ContinuousOn (psi U w) U)
    (hpr : ContinuousOn (partialV U (psi U w)) U)
    (hG : ContinuousOn (sourceG U gb X) U) :
    ContinuousOn (sourceH Λ U gb gam X w) U := by
  have hs : ContinuousOn (fun q : ℝ × ℝ => q.2) U := continuous_snd.continuousOn
  exact (((((hgb.div hs hr).neg.mul hpr).add
    (((continuousOn_const.mul hgb).div (continuousOn_const.mul (hs.pow 2))
      (fun q hq => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr q hq)))).mul hp)).add
    (((continuousOn_const.mul hgbr).mul hpr))).add
    (((((continuousOn_const.mul hgam).mul (hs.pow 2)).mul (hX.pow 2)).mul hp))).add hG

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282

/-- Graph node MG-PSI-REG#stepB (MASS-GAP L590): the radial coordinate
is constant under the Bondi time partial. -/
lemma radial_partialU {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) : partialU U (fun p => p.2) q = 0 := by
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt
    (L := ContinuousLinearMap.snd ℝ ℝ ℝ) hasFDerivWithinAt_snd hu]
  simp

end CriticalCollapse.Mgp282
