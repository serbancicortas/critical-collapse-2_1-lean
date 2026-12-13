module

public import CriticalCollapse.Proofs.MgEndA.ExteriorInputs
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(arXiv v1 L.2417-2418), analytic integration step: a bound for the within-interval
logarithmic derivative gives a quantitative relative lapse bound. -/
theorem mgAppMass_gammaRelative_of_logDerivative
    {G G' : ℝ → ℝ} {V0 K : ℝ} (hV0 : 0 ≤ V0) (hK : 0 ≤ K)
    (hG : ∀ V ∈ Icc 0 V0, 0 < G V)
    (hder : ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun W => Real.log (G W)) (G' V) (Icc 0 V0) V)
    (hbound : ∀ V ∈ Icc 0 V0, |G' V| ≤ K) :
    ∀ V ∈ Icc 0 V0, |G V / G 0 - 1| ≤ (Real.exp (K*V0)*K)*V := by
  intro V hV
  have hlog : |Real.log (G V)-Real.log (G 0)| ≤ K*V := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' hder
        (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t (Ico_subset_Icc_self ht)) V hV
  have hB : 0 ≤ K*V0 := mul_nonneg hK hV0
  have hx : Real.log (G V)-Real.log (G 0) ∈ Icc (-(K*V0)) (K*V0) := by
    exact abs_le.mp (hlog.trans (mul_le_mul_of_nonneg_left hV.2 hK))
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (C := Real.exp (K*V0))
    (fun t (_ht : t ∈ Icc (-(K*V0)) (K*V0)) => Real.differentiableAt_exp)
    (fun t (ht : t ∈ Icc (-(K*V0)) (K*V0)) => by
      simpa only [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)] using
        Real.exp_le_exp.mpr ht.2)
    (convex_Icc (-(K*V0)) (K*V0)) (show (0 : ℝ) ∈ Icc (-(K*V0)) (K*V0) by constructor <;> linarith) hx
  have heq : Real.exp (Real.log (G V)-Real.log (G 0)) = G V / G 0 := by
    rw [Real.exp_sub, Real.exp_log (hG V hV), Real.exp_log (hG 0 ⟨le_rfl,hV0⟩)]
  simp only [Real.exp_zero, Real.norm_eq_abs, sub_zero, heq] at he
  exact he.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hlog (Real.exp_pos (K*V0)).le)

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
include hn hκ hCE hsmall hB0In51

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(arXiv v1 L.2417), derivative estimate on the exterior domain, obtained from
Ray-v, H3 and H8 of the COMPLETE IN51 input and its absolute H7 positivity
threshold. No derivative estimate is assumed as a premise. -/
theorem mgAppMass_logGammaExterior_of_inputs :
    ∀ p ∈ Ico uIn 0 ×ˢ Icc 0 V0,
      |partialV (Ico uIn 0 ×ˢ Icc 0 V0)
        (fun q => Real.log (physicalGamma (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r q)) p| ≤
        (4*CE^3/κ)*|p.1|^(b0c n^2+1) := by
  let D := Ico uIn 0 ×ˢ Icc 0 V0
  have hD : regionExt uIn V0 = D := by
    ext p
    simp only [D,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc,and_assoc]
  have hExt := mgApp_exteriorPositivity_of_inputs hB0In51 hn hκ hCE hsmall
  intro p hp
  have hpos := hExt p (by simpa only [hD] using hp)
  rw [hD] at hpos
  have hv : 0 < partialV D r p := hpos.2.trans_le hpos.1
  have hu : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
  rcases hB0In51.2.2 p hp with ⟨_h1,_h2,_h3,_h4,h5,_h6,_h7,_h8,_h9,h10,_rest⟩
  have hr : |r p| ≤ CE*|p.1| := by
    simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      using h10 0 (by omega)
  have hf : |partialV D φ p| ≤ CE*|p.1|^(b0c n^2+1) := by
    simpa only [Function.iterate_one,Nat.cast_one,one_mul] using h5 1 (by omega) (by omega)
  have heq := Ident.pDvLogGamma_fst hB0In51.1 hp hv.ne'
  change |partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q)) p| ≤ _
  rw [heq,abs_div,abs_mul,abs_pow,abs_of_pos hv]
  have hnume : |r p| *|partialV D φ p|^2 ≤ (CE*|p.1|)*(CE*|p.1|^(b0c n^2+1))^2 := by
    gcongr
  calc
    |r p| *|partialV D φ p|^2/partialV D r p ≤
        ((CE*|p.1|)*(CE*|p.1|^(b0c n^2+1))^2)/(κ/4*|p.1|^(b0c n^2+2)) :=
      div_le_div₀ (by positivity) hnume hpos.2 hpos.1
    _ = (4*CE^3/κ)*|p.1|^(b0c n^2+1) := by
      have hP : |p.1|^(b0c n^2+2) = |p.1|^(b0c n^2+1)*|p.1| := by
        rw [show b0c n^2+2 = (b0c n^2+1)+1 by ring, Real.rpow_add hu, Real.rpow_one]
      rw [hP]
      field_simp [hκ.ne', (Real.rpow_pos_of_pos hu (b0c n^2+1)).ne', hu.ne']

end
end CriticalCollapse.MgEndA
