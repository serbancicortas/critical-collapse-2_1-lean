module

public import CriticalCollapse.Proofs.H4Glue.DomainAlgebra

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-R4II (H4-CHECK L104–106): the seven-product
fourth-radius identity follows from the frozen Raychaudhuri equation
on the solution's own domain. The log lapse is the actual log of the
positive frozen lapse, and the scalar needs only C3 regularity. -/
theorem h4R4II_identity_domain {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let ell := fun q => Real.log (Ω q)
    (partialV D)^[4] r p =
      (partialV D)^[3] ell p * partialV D r p+
      2*(partialV D)^[2] ell p*(partialV D)^[2] r p+
      partialV D ell p*(partialV D)^[3] r p-
      ((partialV D)^[2] r p*(partialV D φ p)^2+
        4*partialV D r p*partialV D φ p*(partialV D)^[2] φ p+
        2*r p*((partialV D)^[2] φ p)^2+
        2*r p*partialV D φ p*(partialV D)^[3] φ p) := by
  let ell := fun q => Real.log (Ω q)
  have hD := hsol.2.1
  have hR : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have hφ : ContDiffOn ℝ 3 φ D := hsol.2.2.2.2.1
  have hl : ContDiffOn ℝ 3 ell D := hsol.2.2.1.log
    (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hRV : ContDiffOn ℝ 2 (partialV D r) D :=
    Calc.contDiffOn_partialV hD (hR.of_le (by norm_num))
  have hLV : ContDiffOn ℝ 2 (partialV D ell) D := Calc.contDiffOn_partialV hD hl
  have hφV : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ
  let f := fun q => partialV D ell q*partialV D r q
  let g := fun q => -1*(r q*(partialV D φ q*partialV D φ q))
  have hf : ContDiffOn ℝ 2 f D := hLV.mul hRV
  have hsq : ContDiffOn ℝ 2 (fun q => partialV D φ q*partialV D φ q) D := hφV.mul hφV
  have hg0 : ContDiffOn ℝ 2 (fun q => r q*(partialV D φ q*partialV D φ q)) D :=
    (hR.of_le (by norm_num)).mul hsq
  have hg : ContDiffOn ℝ 2 g D := contDiffOn_const.mul hg0
  have hfg : EqOn (partialV D (fun q => f q+g q))
      (fun q => partialV D f q+partialV D g q) D :=
    fun q hq => DoubleNull.partialV_add (hD q hq)
      (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  have heq : EqOn ((partialV D)^[2] r) (fun q => f q+g q) D := by
    intro q hq
    rw [h4R4II_raychaudhuri hsol hq]
    dsimp [f,g,ell]
    ring
  have he := Calc.iterate_partialV_congr 2 heq hp
  change (partialV D)^[4] r p = partialV D (partialV D (fun q => f q+g q)) p at he
  rw [Calc.partialV_congr hfg hp,
    DoubleNull.partialV_add (hD p hp)
      ((Calc.contDiffOn_partialV hD hf).differentiableOn one_ne_zero p hp)
      ((Calc.contDiffOn_partialV hD hg).differentiableOn one_ne_zero p hp)] at he
  change (partialV D)^[4] r p =
    partialV D (partialV D f) p+(partialV D)^[2] g p at he
  rw [Trans.h4c_leib2 hD (by norm_num : 2 ≤ 2) hLV hRV hp,
    Trans.h4c_iter_const_mul hD (-1) 2 hg0 hp] at he
  dsimp only at he
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at he
  rw [Trans.h4c_leib2 hD (by norm_num : 2 ≤ 2) (hR.of_le (by norm_num)) hsq hp] at he
  dsimp only at he
  rw [Trans.h4c_leib2 hD (by norm_num : 2 ≤ 2) hφV hφV hp,
    DoubleNull.partialV_mul (hD p hp)
      (hφV.differentiableOn (by norm_num) p hp)
      (hφV.differentiableOn (by norm_num) p hp)] at he
  dsimp only at he
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at he ⊢
  rw [he]
  dsimp [ell]
  ring

end CriticalCollapse.H4Glue
