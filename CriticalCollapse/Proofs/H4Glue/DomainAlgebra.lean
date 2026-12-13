module

public import CriticalCollapse.Proofs.H4Glue.RadiusFourth
public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.Reg41b.PureV

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784): the
Raychaudhuri equation used in the fourth-radius calculation follows
from the frozen solution on its own domain. -/
theorem h4R4II_raychaudhuri {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    EqOn ((partialV D)^[2] r)
      (fun p => partialV D (fun q => Real.log (Ω q)) p * partialV D r p -
        r p * (partialV D φ p)^2) D := by
  obtain ⟨_,hD,hΩ,hr,_,hpos,heq⟩ := hsol
  have hrV : ContDiffOn ℝ 2 (partialV D r) D :=
    Calc.contDiffOn_partialV hD (hr.of_le (by norm_num))
  intro p hp
  have hh := B0.reg41_ray_expanded hD (hΩ.differentiableOn (by norm_num))
    (hrV.differentiableOn (by norm_num)) hpos hp (0,1) (r p)
    (partialV D φ p) ((heq p hp).2.2.2.2)
  change partialV D (partialV D r) p = _
  change partialV D (partialV D r) p =
    partialV D r p * partialV D (fun q => Real.log (Ω q)) p -
      r p * (partialV D φ p)^2 at hh
  rw [hh]
  ring

private theorem secondV_add {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hg : ContDiffOn ℝ 2 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    (partialV D)^[2] (fun q => f q+g q) p =
      (partialV D)^[2] f p+(partialV D)^[2] g p := by
  have he : EqOn (partialV D (fun q => f q+g q))
      (fun q => partialV D f q+partialV D g q) D :=
    fun q hq => DoubleNull.partialV_add (hD q hq)
      (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  change partialV D (partialV D (fun q => f q+g q)) p = _
  rw [Calc.partialV_congr he hp]
  exact DoubleNull.partialV_add (hD p hp)
    ((Calc.contDiffOn_partialV hD hf).differentiableOn one_ne_zero p hp)
    ((Calc.contDiffOn_partialV hD hg).differentiableOn one_ne_zero p hp)

/-- Graph nodes H4-MIX and H4-RII#exponent-bookkeeping (H4-CHECK
L81–85): on the smooth Region II domain the six-term identity holds
for the frozen mixed jet itself. No rectangle extending the physical
solution is required. The domain condition is the within-derivative
Schwarz condition used by the landed transport theorem. -/
theorem h4Mix_domain {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hint : D ⊆ closure (interior D)) (hr : ∀ q ∈ D, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    (partialV D)^[3] (partialU D φ) p =
      -(2*r p)⁻¹*(5*partialV D r p*(partialV D)^[2] (partialU D φ) p+
        4*(partialV D)^[2] r p*partialV D (partialU D φ) p+
        partialU D r p*(partialV D)^[3] φ p+
        2*partialV D (partialU D r) p*(partialV D)^[2] φ p+
        (partialV D)^[2] (partialU D r) p*partialV D φ p+
        (partialV D)^[3] r p*partialU D φ p) := by
  have hD := hsol.2.1
  have hR : ContDiffOn ℝ 4 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 4 φ D := hsol.2.2.2.2.1
  have hRU : ContDiffOn ℝ 3 (partialU D r) D := Calc.contDiffOn_partialU hD hR
  have hRV : ContDiffOn ℝ 3 (partialV D r) D := Calc.contDiffOn_partialV hD hR
  have hφU : ContDiffOn ℝ 3 (partialU D φ) D := Calc.contDiffOn_partialU hD hφ
  have hφV : ContDiffOn ℝ 3 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ
  have hφVU : ContDiffOn ℝ 2 (partialV D (partialU D φ)) D :=
    Calc.contDiffOn_partialV hD hφU
  have hP1 : ContDiffOn ℝ 2 (fun q => partialU D r q*partialV D φ q) D :=
    (hRU.mul hφV).of_le (by norm_num)
  have hP2 : ContDiffOn ℝ 2 (fun q => partialV D r q*partialU D φ q) D :=
    (hRV.mul hφU).of_le (by norm_num)
  have hw : EqOn (fun q => 2*(r q*partialV D (partialU D φ) q))
      (fun q => -1*(partialU D r q*partialV D φ q+
        partialV D r q*partialU D φ q)) D := by
    intro q hq
    dsimp only
    rw [Calc.partialV_partialU_comm hD hint (hφ.of_le (by norm_num)) hq]
    have he := (hsol.2.2.2.2.2.2 q hq).1
    nlinarith only [he]
  have he := Calc.iterate_partialV_congr 2 hw hp
  rw [Trans.h4c_iter_const_mul hD 2 2 ((hR.of_le (by norm_num)).mul hφVU) hp,
    Trans.h4c_iter_const_mul hD (-1) 2 (hP1.add hP2) hp] at he
  dsimp only at he
  rw [secondV_add hD hP1 hP2 hp] at he
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at he
  rw [Trans.h4c_leib2 hD (by norm_num : 2 ≤ 2) (hR.of_le (by norm_num)) hφVU hp,
    Trans.h4c_leib2 hD (by norm_num : 2 ≤ 3) hRU hφV hp,
    Trans.h4c_leib2 hD (by norm_num : 2 ≤ 3) hRV hφU hp] at he
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at he ⊢
  have hrne : r p ≠ 0 := (hr p hp).ne'
  field_simp [hrne]
  nlinarith only [he]

end CriticalCollapse.H4Glue
