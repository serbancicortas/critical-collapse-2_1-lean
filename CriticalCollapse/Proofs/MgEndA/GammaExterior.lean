module

public import CriticalCollapse.Proofs.MgEndA.GammaVariation

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

section
variable {n : ℕ} {Λ κ uIn V0 ε CE : ℝ}
variable {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
variable
    (hB0In51 :
      IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r φ ∧
      (∀ u ∈ Ico uIn 0,
        Ω2 (u, 0) = Ωminus (u, 0) ∧ r (u, 0) = rminus (u, 0) ∧ φ (u, 0) = φminus (u, 0)) ∧
      (∀ p ∈ (Ico uIn 0 ×ˢ Icc 0 V0),
            CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
            CE⁻¹ * |p.1|⁻¹ ≤ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φ p| ∧ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φ p| ≤ CE * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φ) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) φ))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)) ∧
            |r p - -p.1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) r p + 1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 1) ∧
            |partialV (Ico uIn 0 ×ˢ Icc 0 V0) r p - κ / 2 * |p.1| ^ ((b0c n) ^ 2 + 2)| ≤
              CE * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.1| ^ (2 - (b0alpha n))) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i] r) p| ≤ CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1) + 1)) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) r p| ≤ CE ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) r))) p| ≤
                CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            CE⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ CE * |p.1| ^ ((b0c n) ^ 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 p| ≤ CE * |p.1| ^ ((b0c n) ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) (fun q => Real.log (Ω2 q))))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1))))

variable (hn : 4 ≤ n) (hκ : 0 < κ) (hCE : 0 < CE)
variable (hsmall : |uIn| ≤ min (1 / 2)
  ((κ / (4 * CE)) ^ (1 / (2 - b0alpha n))))

variable (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
include hn hκ hCE hsmall hB0In51 hV0

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(arXiv v1 L.2417): integrate the actual exterior Ray-v logarithmic derivative.
The uniform coefficient depends only on the fixed source constants and V0. -/
theorem mgAppMass_gammaExteriorRelative_of_inputs :
    ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
      |physicalGamma (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r (u,V) /
        physicalGamma (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r (u,0) - 1| ≤
        (Real.exp ((4*CE^3/κ)*V0)*(4*CE^3/κ))*V*|u|^(b0c n^2+1) := by
  let D := Ico uIn 0 ×ˢ Icc 0 V0
  have hD : regionExt uIn V0 = D := by
    ext p
    simp only [D,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc,and_assoc]
  have hExt := mgApp_exteriorPositivity_of_inputs hB0In51 hn hκ hCE hsmall
  intro u hu V hV
  have hmap : MapsTo (fun W : ℝ => (u,W)) (Icc 0 V0) D := fun W hW => ⟨hu,hW⟩
  have hv : ∀ W ∈ Icc 0 V0, 0 < partialV D r (u,W) := by
    intro W hW
    have hh := hExt (u,W) (by simpa only [hD] using hmap hW)
    rw [hD] at hh
    exact hh.2.trans_le hh.1
  have hGpos : ∀ W ∈ Icc 0 V0, 0 < physicalGamma D Ω2 r (u,W) := by
    intro W hW
    exact div_pos (hB0In51.1.2.2.2.2.2.1 (u,W) (hmap hW)) (hv W hW)
  have hder : ∀ W ∈ Icc 0 V0,
      HasDerivWithinAt (fun t => Real.log (physicalGamma D Ω2 r (u,t)))
        (partialV D (fun q => Real.log (physicalGamma D Ω2 r q)) (u,W)) (Icc 0 V0) W := by
    intro W hW
    have hO : DifferentiableWithinAt ℝ Ω2 D (u,W) :=
      hB0In51.1.2.2.1.differentiableOn (by norm_num) (u,W) (hmap hW)
    have hr := DoubleNull.differentiableWithinAt_partialV
      (hB0In51.1.2.2.2.1.of_le (by norm_num))
      hB0In51.1.2.1 (hmap hW)
    have hG : DifferentiableWithinAt ℝ (physicalGamma D Ω2 r) D (u,W) := by
      change DifferentiableWithinAt ℝ (fun q => Ω2 q / partialV D r q) D (u,W)
      simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using! hO.mul (hr.inv (hv W hW).ne')
    exact B0.hasDerivWithinAt_vslice (hG.log (hGpos W hW).ne') hmap
  have hK : 0 < 4*CE^3/κ := by positivity
  have hxu : |u| ≤ 1 := by
    have huIn : uIn < 0 := hu.1.trans_lt hu.2
    have hx : |u| ≤ |uIn| := by rw [abs_of_neg hu.2,abs_of_neg huIn]; linarith [hu.1]
    exact hx.trans ((le_min_iff.mp hsmall).1.trans (by norm_num))
  have hxp : |u|^(b0c n^2+1) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) hxu (by positivity)
  have hh := mgAppMass_gammaRelative_of_logDerivative hV0.le
    (show 0 ≤ (4*CE^3/κ)*|u|^(b0c n^2+1) by positivity) hGpos hder
    (fun W hW => mgAppMass_logGammaExterior_of_inputs hB0In51 hn hκ hCE hsmall (u,W) (hmap hW)) V hV
  refine hh.trans ?_
  calc
    _ ≤ (Real.exp ((4*CE^3/κ)*V0)*((4*CE^3/κ)*|u|^(b0c n^2+1)))*V := by
      apply mul_le_mul_of_nonneg_right _ hV.1
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxp hK.le) hV0.le
    _ = _ := by ring

include hB0Sol

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(arXiv v1 L.2417): the same relative estimate for gamma formed with the original
physical domain derivative. The restriction equality is proved on the closed
exterior strip, including V=0 and V=V0. -/
theorem mgAppMass_gammaPhysicalRelative_of_inputs :
    ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
      |physicalGamma (b0P n uIn V0) Ω2 r (u,V) /
        physicalGamma (b0P n uIn V0) Ω2 r (u,0) - 1| ≤
        (Real.exp ((4*CE^3/κ)*V0)*(4*CE^3/κ))*V*|u|^(b0c n^2+1) := by
  let D := Ico uIn 0 ×ˢ Icc 0 V0
  have hsub : D ⊆ b0P n uIn V0 := by
    intro q hq
    exact ⟨hq.1.1,hq.1.2,(b0Vchart_neg (n := n) hq.1.2).le.trans hq.2.1,hq.2.2⟩
  have hEq : ∀ q ∈ D, physicalGamma (b0P n uIn V0) Ω2 r q = physicalGamma D Ω2 r q := by
    intro q hq
    unfold physicalGamma
    rw [Model2.partialV_subset hsub hB0In51.1.2.1 hq
      (hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
  intro u hu V hV
  rw [hEq (u,V) ⟨hu,hV⟩,hEq (u,0) ⟨hu,⟨le_rfl,hV0.le⟩⟩]
  exact mgAppMass_gammaExteriorRelative_of_inputs hB0In51 hn hκ hCE hsmall hV0 u hu V hV

end
end CriticalCollapse.MgEndA
