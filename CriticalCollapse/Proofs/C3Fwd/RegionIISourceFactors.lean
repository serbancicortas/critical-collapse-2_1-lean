module

public import CriticalCollapse.Proofs.C3Fwd.RegionIISourceIntegral

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Conversion of the weighted scalar estimates.
section
/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source-row conversion (arXiv v1 L.1801,1787; H4MG-CLOSE L31–42).
A sqrt(r)-weighted source estimate gives the unweighted derivative
estimate with the explicit factor 2, using the source radius lower bound.
The auxiliary M is a nonnegative source expression, not a result bundle. -/
theorem h4Rii_remove_sqrt_weight {U r x C M : ℝ}
    (hU : 0 < U) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hr : U/4 ≤ r) (hx : |Real.sqrt r*x| ≤ C*M) :
    |x| ≤ 2*C*(U^(-(1/2:ℝ))*M) := by
  have hr0 : 0 < r := (div_pos hU (by norm_num : (0:ℝ)<4)).trans_le hr
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  have hi := h4Rii_invSqrt_bound hU (by norm_num : (2:ℝ) ≤ 2) hr
  calc |x| = |(Real.sqrt r)⁻¹| *|Real.sqrt r*x| := by
        rw [← abs_mul]; congr 1; field_simp
    _ ≤ (2*U^(-(1/2:ℝ)))*(C*M) := mul_le_mul hi hx (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source scalar second-row conversion (arXiv v1 L.1801).
The printed sqrt(r) bound produces exactly the monomials in the
source factor table, without assuming an unweighted second derivative. -/
theorem h4Rii_second_scalar_weight {n c U V W r x C : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 0 ≤ C)
    (hr : U/4 ≤ r)
    (hx : |Real.sqrt r*x| ≤ C*(V^(n-2)+U^(2*c+5/2))) :
    |x| ≤ 2*C*(sourceMonomial U V W (-1/2,n-2,0)+
      sourceMonomial U V W (2*c+2,0,0)) := by
  have hh := h4Rii_remove_sqrt_weight hU hC
    (show 0 ≤ V^(n-2)+U^(2*c+5/2) by positivity) hr hx
  have he : U^(-(1/2:ℝ))*(V^(n-2)+U^(2*c+5/2)) =
      sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c+2,0,0) := by
    simp only [sourceMonomial, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
      Prod.fst, Prod.snd, mul_add]
    rw [← Real.rpow_add hU]
    norm_num [show -(1/2:ℝ)+(2*c+5/2)=2*c+2 by ring]
  simpa only [he] using hh

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source scalar third-row conversion (arXiv v1 L.1846).
All three printed monomials and their multiplicative curve factor are
retained, with an explicit uniform coefficient. -/
theorem h4Rii_third_scalar_weight {n c U V W r x C : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 0 ≤ C)
    (hr : U/4 ≤ r)
    (hx : |Real.sqrt r*x| ≤
      C*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2))) :
    |x| ≤ 2*C*(sourceMonomial U V W (3*c+3,0,0)+
      sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c+1,n-2,-1/2)) := by
  have hh := h4Rii_remove_sqrt_weight hU hC
    (show 0 ≤ U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2) by positivity) hr hx
  have he : U^(-(1/2:ℝ))*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2)) =
      sourceMonomial U V W (3*c+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+
        sourceMonomial U V W (c+1,n-2,-1/2) := by
    simp only [sourceMonomial, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
      Prod.fst, Prod.snd, mul_add]
    have h1 : U^(-(1/2:ℝ))*U^(3*c+7/2) = U^(3*c+3) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    have h2 : U^(-(1/2:ℝ))*U^(c+3/2) = U^(c+1) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    calc _ = U^(-(1/2:ℝ))*U^(3*c+7/2)+U^(-(1/2:ℝ))*V^(n-3)+
          (U^(-(1/2:ℝ))*U^(c+3/2))*V^(n-2)*W^(-(1/2:ℝ)) := by ring
      _ = _ := by rw [h1,h2]; norm_num
  simpa only [he] using hh
end

-- Pointwise bounds for the source factors.
section
open Set

/-- Graph node H4-RII#exponent-bookkeeping, quantitative source
conversion (BRANCH-ZERO L124–140; arXiv v1 L.1744–1875).
All printed pointwise bounds are retained, including weighted scalar
rows, both sides of the radius/lapse comparisons, mixed derivatives,
and the boundary lapse term. The sixteen factor rows are derived with
an explicit coefficient depending only on C and |Lambda|. Schwarz and
the radius wave equation supply the mixed-radius row. This is a source
conversion helper, not the complete B0-IN41 qualitative contract. -/
theorem h4Rii_paper_pointwise_to_factors
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hint : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    {n c C : ℝ} {curve : ℝ → ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hC : 2 ≤ C)
    (hu : p.1 < 0) (hu1 : |p.1| ≤ 1) (hV : p.2 < 0) (hcurve : curve p.2 < 0)
    (hsmall : C*|p.1|^(c+1) ≤ 1/4)
    (hpreliminary : |r p+p.1/2| ≤ C*|p.1|^(c+2) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^2)
    (hpointwise :
      let dU := partialU D
      let dV := partialV D
      let γV := fun q => Ω q / dV r q
      let lΩV := fun q => Real.log (Ω q);
        C⁻¹ * |p.1| ≤ r p ∧ r p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * n - 1) * |p.1| ^ (-c))⁻¹ ≤ γV p ∧
        γV p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * n - 1) * |p.1| ^ (-c))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c + 2) + |p.2| ^ (2 * n - 1)) ≤ dV r p ∧
        dV r p ≤ C * (|p.1| ^ (c + 2) + |p.2| ^ (2 * n - 1)) ∧
        C⁻¹ * |p.1| ^ (c) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (c) ∧
        -- `du phi leading asymptotic`
        |dU φ p - (Real.sqrt c / |p.1|)| ≤ C * |p.1| ^ (1-c*(c+1)) ∧
        -- `bound for dV phi II`
        |dV φ p| ≤ C * (|p.2| ^ (n - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c + 1)) ∧
        |dU (dV φ) p| ≤ C * (|p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (curve p.2, p.2)| ≤
          C * (|p.1| ^ (c + 1) + |p.2| ^ (n - 1) * |curve p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C * (|p.1| ^ (2 * c + 3) +
          |p.1| ^ (c + 2) * |p.2| ^ (n - 1) * |curve p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * n - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C * (|p.2| ^ (n - 2) + |p.1| ^ (2 * c + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (n - 2) + |p.1| ^ (2 * c + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ C * (|p.1| ^ (c) + |p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          C * (|p.1| ^ (2 * c + 2) + |p.2| ^ (n - 2) * |curve p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C * |p.1| ^ (c) ∧
        |dU (dV (dV r)) p| ≤ C * (|p.1| ^ (2 * c + 2) +
          |p.2| ^ (n - 1) * |curve p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C * (|p.1| ^ (3 * c + 4) +
          |p.1| ^ (c + 2) * |p.2| ^ (n - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * n - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C * (|p.1| ^ (3 * c + 7 / 2) + |p.2| ^ (n - 3) +
          |p.2| ^ (n - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ C * (|p.1| ^ (3 * c + 3) +
          |p.2| ^ (n - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (n - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C * (|p.1| ^ (4 * c + 5) +
          |p.1| ^ (c + 2) * |p.2| ^ (n - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (n - 3))) :
    |p.1|/4 ≤ r p ∧
    let C := 10*(1+|Λ|)*C^2;
      |(partialU D φ p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-1,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (1-c*(c+1),0,0)) ∧
      |(((partialV D)^[1] r) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (c+2,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*n-1,0)) ∧
      |(((partialV D)^[2] r) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (2*c+3,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+2,n-1,-1/2)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*n-2,0)) ∧
      |(((partialV D)^[3] r) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (3*c+4,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+2,n-2,-1/2)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*n-3,0)) ∧
      |(partialU D r p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (0,0,0)) ∧
      |(((partialV D)^[1] (partialU D r)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (c+1,0,0)) ∧
      |(((partialV D)^[2] (partialU D r)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (2*c+2,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+1,n-1,-1/2)) ∧
      |(((partialV D)^[1] φ) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,n-1,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+1,0,0)) ∧
      |(((partialV D)^[1] (partialU D φ)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-3/2,n-1,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c,0,0)) ∧
      |(((partialV D)^[2] φ) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,n-2,0)+sourceMonomial |p.1| |p.2| |curve p.2| (2*c+2,0,0)) ∧
      |(((partialV D)^[2] (partialU D φ)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-3/2,n-2,0)+sourceMonomial |p.1| |p.2| |curve p.2| (2*c+1,0,0)) ∧
      |(((partialV D)^[3] φ) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (3*c+3,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,n-3,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+1,n-2,-1/2)) ∧
      |r p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((1),(0),(0))) ∧
      |((partialV D)^[1] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((c + 1),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 1),(-1/2))) ∧
      |((partialV D)^[2] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((2*c + 2),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 2),(-1/2))) ∧
      |((partialV D)^[3] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((3*c + 3),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 2),(-1/2))+sourceMonomial |p.1| |p.2| |curve p.2| ((-1/2),(n - 3),(0))) := by
  dsimp only at hpointwise ⊢
  let B := 10*(1+|Λ|)*C^2
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hBC : C ≤ B := by
    dsimp only [B]
    nlinarith only [hC,abs_nonneg Λ,mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
  have hB2C : 2*C ≤ B := by
    dsimp only [B]
    nlinarith only [hC,abs_nonneg Λ,mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hVp : 0 < |p.2| := abs_pos.mpr hV.ne
  have hW : 0 < |curve p.2| := abs_pos.mpr hcurve.ne
  have hrad : |p.1|/4 ≤ r p := by
    have hh := (abs_le.mp hpreliminary.1).1
    have he : |p.1|^(c+2) = |p.1|^(c+1)*|p.1| := by
      rw [show c+2=(c+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
    rw [he] at hh
    have hneg : p.1 = -|p.1| := by rw [abs_of_neg hu,neg_neg]
    nlinarith only [hh,hneg,mul_le_mul_of_nonneg_right hsmall hU.le]
  have hr : 0 < r p := (div_pos hU (by norm_num : (0:ℝ)<4)).trans_le hrad
  have hrow0 := hpointwise.1
  have hrow1 := hpointwise.2.1
  have hrow2 := hpointwise.2.2.1
  have hrow3 := hpointwise.2.2.2.1
  have hrow4 := hpointwise.2.2.2.2.1
  have hrow5 := hpointwise.2.2.2.2.2.1
  have hrow6 := hpointwise.2.2.2.2.2.2.1
  have hrow7 := hpointwise.2.2.2.2.2.2.2.1
  have hrow8 := hpointwise.2.2.2.2.2.2.2.2.1
  have hrow9 := hpointwise.2.2.2.2.2.2.2.2.2.1
  have hrow10 := hpointwise.2.2.2.2.2.2.2.2.2.2.1
  have hrow11 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow12 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow13 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow14 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow15 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow16 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow17 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow18 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow19 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow20 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow21 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow22 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow23 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrow24 := hpointwise.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmφ1 := Calc.iterate_partialV_partialU_comm hsol.2.1 hint 1
    (hsol.2.2.2.2.1.of_le (by norm_num)) hp
  have hmφ2 := Calc.iterate_partialV_partialU_comm hsol.2.1 hint 2
    (hsol.2.2.2.2.1.of_le (by norm_num)) hp
  have hmr1 := Calc.iterate_partialV_partialU_comm hsol.2.1 hint 1
    (hsol.2.2.2.1.of_le (by norm_num)) hp
  have hmr2 := Calc.iterate_partialV_partialU_comm hsol.2.1 hint 2
    (hsol.2.2.2.1.of_le (by norm_num)) hp
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at hmφ1 hmφ2 hmr1 hmr2
  have hp2 := h4Rii_second_scalar_weight hU hVp hW hC0 hrad hrow15
  have hp3 := h4Rii_third_scalar_weight hU hVp hW hC0 hrad hrow22
  have hru : |partialU D r p| ≤ 2*C := by
    have hpow : |p.1|^2 ≤ 1 := by nlinarith only [hU.le,hu1]
    have hh := (abs_sub_abs_le_abs_sub (partialU D r p) (-(1/2:ℝ))).trans
      (by simpa only [sub_neg_eq_add] using hpreliminary.2)
    norm_num at hh
    have hpow' : p.1^2 ≤ 1 := by simpa only [sq_abs] using hpow
    nlinarith only [hh,mul_le_mul_of_nonneg_left hpow' hC0,hC]
  have hpu : |partialU D φ p| ≤ C*(|p.1|^(-1:ℝ)+|p.1|^(1-c*(c+1))) := by
    have hh := (abs_sub_abs_le_abs_sub (partialU D φ p) (Real.sqrt c/|p.1|)).trans hrow8
    have hcs : |Real.sqrt c| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_one).2 hc1
    have hdiv : abs (Real.sqrt c / |p.1|) ≤ C*|p.1|^(-1:ℝ) := by
      rw [abs_div,abs_of_pos hU,Real.rpow_neg_one]
      have : |Real.sqrt c| ≤ C := hcs.trans (by linarith only [hC])
      exact (div_le_div_of_nonneg_right this hU.le).trans_eq (by ring)
    linarith only [hh,hdiv]
  have hrv : |(partialV D)^[1] (partialU D r) p| ≤
      B*sourceMonomial |p.1| |p.2| |curve p.2| (c+1,0,0) := by
    have he := (hsol.2.2.2.2.2.2 p hp).2.1
    rw [← hmr1] at he
    have heabs : 2*|(partialV D)^[1] (partialU D r) p| = |Λ| *|Ω p| *|r p| := by
      calc _ = |2*((partialV D)^[1] (partialU D r) p)| := by rw [abs_mul]; norm_num
        _ = _ := by simp only [Function.iterate_one]; rw [he,abs_mul,abs_mul]
    have hΩ : |Ω p| ≤ C*|p.1|^c := by rw [abs_of_pos (hsol.2.2.2.2.2.1 p hp)]; exact hrow7
    have hrup : |r p| ≤ C*|p.1| := by rw [abs_of_pos hr]; exact hrow1
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hΩ (abs_nonneg Λ)) hrup
      (abs_nonneg _) (by positivity : 0 ≤ |Λ| *(C*|p.1|^c))
    have hexp : |p.1|^c*|p.1| = |p.1|^(c+1) := by rw [Real.rpow_add hU,Real.rpow_one]
    have hcB : |Λ| *C^2 ≤ B := by
      dsimp only [B]; nlinarith only [abs_nonneg Λ,sq_nonneg C,mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
    have hcoef := mul_le_mul_of_nonneg_right hcB (Real.rpow_nonneg hU.le (c+1))
    simp only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,mul_one]
    have hs : |Λ| *(C*|p.1|^c)*(C*|p.1|) = (|Λ| *C^2)*|p.1|^(c+1) := by
      calc _ = (|Λ| *C^2)*(|p.1|^c*|p.1|) := by ring
        _ = _ := by rw [hexp]
    rw [hs] at hprod
    linarith only [heabs,hprod,hcoef,abs_nonneg ((partialV D)^[1] (partialU D r) p)]
  refine ⟨hrad,?_⟩
  refine ⟨?_,?_⟩
  · have hh := hpu
    have hh' : |(partialU D φ p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (-1,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (1-c*(c+1),0,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hpos : 0 < partialV D r p := by
      exact (mul_pos (inv_pos.mpr (by linarith only [hC] : 0<C))
        (by positivity : 0 < |p.1|^(c+2)+|p.2|^(2*n-1))).trans_le hrow4
    have hh : |partialV D r p| ≤ C*(|p.1|^(c+2)+|p.2|^(2*n-1)) := by
      rw [abs_of_pos hpos]; exact hrow5
    have hh' : |(((partialV D)^[1] r) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (c+2,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*n-1,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hrow13
    have hh' : |(((partialV D)^[2] r) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (2*c+3,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+2,n-1,-1/2)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*n-2,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hrow21
    have hh' : |(((partialV D)^[3] r) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (3*c+4,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+2,n-2,-1/2)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*n-3,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,one_mul,mul_one] using
      hru.trans hB2C
  refine ⟨?_,?_⟩
  · exact hrv
  refine ⟨?_,?_⟩
  · have hh := hrow20
    rw [← hmr2] at hh
    have hh' : |(((partialV D)^[2] (partialU D r)) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (2*c+2,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+1,n-1,-1/2)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hrow9
    have hh' : |(((partialV D)^[1] φ) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,n-1,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+1,0,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hrow10
    rw [← hmφ1] at hh
    have hh' : |(((partialV D)^[1] (partialU D φ)) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (-3/2,n-1,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c,0,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hp2
    have hh' : |(((partialV D)^[2] φ) p)| ≤ (2*C)*(sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,n-2,0)+sourceMonomial |p.1| |p.2| |curve p.2| (2*c+2,0,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hB2C
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hrow16
    rw [← hmφ2] at hh
    have hh' : |(((partialV D)^[2] (partialU D φ)) p)| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| (-3/2,n-2,0)+sourceMonomial |p.1| |p.2| |curve p.2| (2*c+1,0,0)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hp3
    have hh' : |(((partialV D)^[3] φ) p)| ≤ (2*C)*(sourceMonomial |p.1| |p.2| |curve p.2| (3*c+3,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,n-3,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c+1,n-2,-1/2)) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hB2C
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh : |r p| ≤ C*|p.1| := by rw [abs_of_pos hr]; exact hrow1
    have hh' : |r p| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| ((1),(0),(0))) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh : |partialV D (fun q => Real.log (Ω q)) p| ≤
        C*(|p.1|^(c+1)+|p.2|^(n-1)*|curve p.2|^(-(1/2):ℝ)) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hrow12
    have hh' : |((partialV D)^[1] (fun q => Real.log (Ω q))) p| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| ((c + 1),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 1),(-1/2))) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  refine ⟨?_,?_⟩
  · have hh := hrow18
    have hh' : |((partialV D)^[2] (fun q => Real.log (Ω q))) p| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| ((2*c + 2),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 2),(-1/2))) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
  · have hh := hrow23
    have hh' : |((partialV D)^[3] (fun q => Real.log (Ω q))) p| ≤ (C)*(sourceMonomial |p.1| |p.2| |curve p.2| ((3*c + 3),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 2),(-1/2))+sourceMonomial |p.1| |p.2| |curve p.2| ((-1/2),(n - 3),(0))) := by
      simpa only [sourceMonomial,Prod.fst,Prod.snd,Real.rpow_zero,Real.rpow_one,
        mul_one,one_mul,Function.iterate_succ_apply',Function.iterate_zero,id_eq,neg_div,
        mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hBC
      (by unfold sourceMonomial; positivity))
end

end CriticalCollapse.C3Fwd
