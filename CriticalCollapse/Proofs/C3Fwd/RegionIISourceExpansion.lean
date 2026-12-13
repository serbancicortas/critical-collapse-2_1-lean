module

public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.Reg41b.PureV

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Derivative identities on the solution domain.
section
open Set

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
end

-- The thirteen-product source identity on the solution domain.
section
open Set

/-- Graph node H4-RII#exponent-bookkeeping (H4MG-CLOSE L43–52):
the thirteen-product source identity on the actual smooth solution
domain. All derivatives are frozen within-domain derivatives, including
on its boundary. The mixed formula is derived from the wave equation. -/
theorem h4Rii_source_thirteen_products_domain {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hint : D ⊆ closure (interior D))
    (hr : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let s := Real.sqrt (r p)
    let rV := ((partialV D)^[1] r) p
    let rVV := ((partialV D)^[2] r) p
    let rVVV := ((partialV D)^[3] r) p
    let rVVVV := ((partialV D)^[4] r) p
    let rU := partialU D r p
    let rUV := ((partialV D)^[1] (partialU D r)) p
    let rUVV := ((partialV D)^[2] (partialU D r)) p
    let φU := partialU D φ p
    let φV := ((partialV D)^[1] φ) p
    let φVV := ((partialV D)^[2] φ) p
    let φVVV := ((partialV D)^[3] φ) p
    let φUV := ((partialV D)^[1] (partialU D φ)) p
    let φUVV := ((partialV D)^[2] (partialU D φ)) p
    (partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p =
      φU*rVVVV/(2*s)-2*φUVV*rV^2/s^3-15*φU*rV^4/(16*s^7)-3*φU*rVV^2/(4*s^3)+
      3*φUV*rVVV/(2*s)+3*φUVV*rVV/(2*s)+9*φUV*rV^3/(8*s^5)-
      13*φUV*rV*rVV/(4*s^3)-5*φU*rV*rVVV/(4*s^3)-φVV*rV*rUV/(2*s^3)-
      φV*rV*rUVV/(4*s^3)-φVVV*rV*rU/(4*s^3)+9*φU*rV^2*rVV/(4*s^5) := by
  have hmix := h4Mix_domain hsol hint hr hp
  have hexp := Trans.h4Trans_expansion hsol le_rfl hr hp
  change 2*(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p = _ at hexp
  change ((partialV D)^[3] (partialU D φ)) p = _ at hmix
  change 2*(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p =
    ((partialV D)^[4] r) p*partialU D φ p/Real.sqrt (r p)+
    ((partialV D)^[1] r) p*((partialV D)^[3] (partialU D φ)) p/Real.sqrt (r p)+
    3*((partialV D)^[3] r) p*((partialV D)^[1] (partialU D φ)) p/Real.sqrt (r p)+
    3*((partialV D)^[2] r) p*((partialV D)^[2] (partialU D φ)) p/Real.sqrt (r p)-
    3/2*((partialV D)^[1] r) p^2*((partialV D)^[2] (partialU D φ)) p/Real.sqrt (r p)^3-
    3/2*((partialV D)^[2] r) p^2*partialU D φ p/Real.sqrt (r p)^3-
    2*((partialV D)^[1] r) p*((partialV D)^[3] r) p*partialU D φ p/Real.sqrt (r p)^3-
    9/2*((partialV D)^[1] r) p*((partialV D)^[2] r) p*((partialV D)^[1] (partialU D φ)) p/Real.sqrt (r p)^3+
    9/4*((partialV D)^[1] r) p^3*((partialV D)^[1] (partialU D φ)) p/Real.sqrt (r p)^5+
    9/2*((partialV D)^[1] r) p^2*((partialV D)^[2] r) p*partialU D φ p/Real.sqrt (r p)^5-
    15/8*((partialV D)^[1] r) p^4*partialU D φ p/Real.sqrt (r p)^7 at hexp
  rw [hmix] at hexp
  have hs : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr (hr p hp)).ne'
  have hs2 : Real.sqrt (r p)^2=r p := Real.sq_sqrt (hr p hp).le
  dsimp only
  have heq : 2*(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p =
      2*(partialU D φ p*((partialV D)^[4] r) p/(2*Real.sqrt (r p))-
        2*((partialV D)^[2] (partialU D φ)) p*((partialV D)^[1] r) p^2/Real.sqrt (r p)^3-
        15*partialU D φ p*((partialV D)^[1] r) p^4/(16*Real.sqrt (r p)^7)-
        3*partialU D φ p*((partialV D)^[2] r) p^2/(4*Real.sqrt (r p)^3)+
        3*((partialV D)^[1] (partialU D φ)) p*((partialV D)^[3] r) p/(2*Real.sqrt (r p))+
        3*((partialV D)^[2] (partialU D φ)) p*((partialV D)^[2] r) p/(2*Real.sqrt (r p))+
        9*((partialV D)^[1] (partialU D φ)) p*((partialV D)^[1] r) p^3/(8*Real.sqrt (r p)^5)-
        13*((partialV D)^[1] (partialU D φ)) p*((partialV D)^[1] r) p*((partialV D)^[2] r) p/(4*Real.sqrt (r p)^3)-
        5*partialU D φ p*((partialV D)^[1] r) p*((partialV D)^[3] r) p/(4*Real.sqrt (r p)^3)-
        ((partialV D)^[2] φ) p*((partialV D)^[1] r) p*((partialV D)^[1] (partialU D r)) p/(2*Real.sqrt (r p)^3)-
        ((partialV D)^[1] φ) p*((partialV D)^[1] r) p*((partialV D)^[2] (partialU D r)) p/(4*Real.sqrt (r p)^3)-
        ((partialV D)^[3] φ) p*((partialV D)^[1] r) p*partialU D r p/(4*Real.sqrt (r p)^3)+
        9*partialU D φ p*((partialV D)^[1] r) p^2*((partialV D)^[2] r) p/(4*Real.sqrt (r p)^5)) := by
    rw [hexp]
    rw [show (2*r p)⁻¹=(2*Real.sqrt (r p)^2)⁻¹ by rw [hs2]]
    simp only [Function.iterate_one]
    field_simp [hs]
    ring
  linarith only [heq]
end

end CriticalCollapse.C3Fwd
