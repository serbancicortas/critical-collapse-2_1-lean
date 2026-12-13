module

public import CriticalCollapse.Proofs.LocexLean.JetAlgebra
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Graph node LOCEX-JET: the second derivatives
of log W, using only C² regularity within the domain and positive W. -/
theorem locexJet_log_second {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {W : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W D) (hpos : ∀ q ∈ D, 0 < W q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (fun q => Real.log (W q))) p =
      (W p)⁻¹ * partialU D (partialU D W) p - (W p)⁻¹ ^ 2 * partialU D W p ^ 2 ∧
    partialV D (partialV D (fun q => Real.log (W q))) p =
      (W p)⁻¹ * partialV D (partialV D W) p - (W p)⁻¹ ^ 2 * partialV D W p ^ 2 := by
  have hdW := hW.differentiableOn (by norm_num)
  have hne := (hpos p hp).ne'
  have hdi : DifferentiableWithinAt ℝ (fun q => (W q)⁻¹) D p := (hdW p hp).inv hne
  have hdu := DoubleNull.differentiableWithinAt_partialU hW hD hp
  have hdv := DoubleNull.differentiableWithinAt_partialV hW hD hp
  have hlogU : EqOn (partialU D (fun q => Real.log (W q)))
      (fun q => (W q)⁻¹ * partialU D W q) D :=
    fun q hq => GT03.partialU_log (hD q hq) (hdW q hq) (hpos q hq).ne'
  have hlogV : EqOn (partialV D (fun q => Real.log (W q)))
      (fun q => (W q)⁻¹ * partialV D W q) D :=
    fun q hq => GT03.partialV_log (hD q hq) (hdW q hq) (hpos q hq).ne'
  have hi := ((hasFDerivAt_inv' hne).comp_hasFDerivWithinAt p
    (hdW p hp).hasFDerivWithinAt).fderivWithin (hD p hp)
  have hiU : partialU D (fun q => (W q)⁻¹) p = -(W p)⁻¹ ^ 2 * partialU D W p := by
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hi
    simpa [partialU,Function.comp_def,pow_two,mul_comm,mul_left_comm,mul_assoc] using he
  have hiV : partialV D (fun q => (W q)⁻¹) p = -(W p)⁻¹ ^ 2 * partialV D W p := by
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hi
    simpa [partialV,Function.comp_def,pow_two,mul_comm,mul_left_comm,mul_assoc] using he
  rw [partialU_congr hlogU hp,partialV_congr hlogV hp,
    DoubleNull.partialU_mul (hD p hp) hdi hdu,DoubleNull.partialV_mul (hD p hp) hdi hdv,
    hiU,hiV]
  constructor <;> ring

/-- Graph node LOCEX-JET: the log-lapse wave equation
is exactly the nonsingular polynomial lapse equation E3 wherever W is positive. -/
theorem locexJet_lapse_polynomial {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {Λ : ℝ} {W φ : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W D)
    (hpos : ∀ q ∈ D, 0 < W q) {p : ℝ × ℝ} (hp : p ∈ D)
    (heq : partialU D (partialU D (fun q => Real.log (W q))) p -
      partialV D (partialV D (fun q => Real.log (W q))) p =
      partialV D φ p ^ 2 - partialU D φ p ^ 2 + 2 * |Λ| * W p) :
    W p * partialU D (partialU D W) p =
      W p * partialV D (partialV D W) p + partialU D W p ^ 2 - partialV D W p ^ 2 +
      W p ^ 2 * (partialV D φ p ^ 2 - partialU D φ p ^ 2) + 2 * |Λ| * W p ^ 3 := by
  obtain ⟨hu,hv⟩ := locexJet_log_second hD hW hpos hp
  rw [hu,hv] at heq
  have hn := (hpos p hp).ne'
  field_simp [hn] at heq
  nlinarith [heq]


/-- Graph node LOCEX-JET: isolate W_(l+2)
from the product W W_ρρ using W₀=1; the lower sum is empty when l=0. -/
theorem locexJet_lapse_isolate (l : ℕ) (W : ℕ → ℝ) (S : ℝ) (hW0 : W 0 = 1)
    (he : (∑ i ∈ range (l+1), (l.choose i : ℝ)* (W (l-i)*W (i+2))) = S) :
    W (l+2) = -(∑ i ∈ range l, (l.choose i : ℝ)*(W (l-i)*W (i+2))) + S := by
  rw [sum_range_succ] at he
  simp only [Nat.sub_self,Nat.choose_self,Nat.cast_one,one_mul,hW0] at he
  linarith

/-- Graph node LOCEX-JET: all-order lapse recursion
in the equivalent iterated-binomial form of the cubic and quartic product sums.
This internal field version assumes the polynomial equation on the closed domain;
its only analytic regularity is W in C^(l+2) and φ in C^(l+1). -/
theorem locexJet_lapse_field {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) (l : ℕ) {Λ : ℝ} {W φ : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ (l+2 : ℕ) W D) (hφ : ContDiffOn ℝ (l+1 : ℕ) φ D)
    (heq : ∀ p ∈ D, W p * partialU D (partialU D W) p =
      W p * partialV D (partialV D W) p + partialU D W p ^ 2 - partialV D W p ^ 2 +
      W p ^ 2*(partialV D φ p ^ 2 - partialU D φ p ^ 2) + 2 * |Λ| * W p ^ 3)
    {p : ℝ × ℝ} (hp : p ∈ D) (hW0 : W p = 1) :
    (partialU D)^[l+2] W p =
      -(∑ i ∈ range l, (l.choose i : ℝ) * ((partialU D)^[l-i] W p*(partialU D)^[i+2] W p)) +
      (∑ i ∈ range (l+1), (l.choose i : ℝ) *
        ((partialU D)^[l-i] W p * partialV D (partialV D ((partialU D)^[i] W)) p +
        (partialU D)^[l-i+1] W p*(partialU D)^[i+1] W p -
        partialV D ((partialU D)^[l-i] W) p*partialV D ((partialU D)^[i] W) p)) +
      jetProduct (jetProduct (radialSequence D W p) (radialSequence D W p))
        (jetProduct (radialSequence D (partialV D φ) p) (radialSequence D (partialV D φ) p)) l -
      jetProduct (jetProduct (radialSequence D W p) (radialSequence D W p))
        (jetProduct (radialSequence D (partialU D φ) p) (radialSequence D (partialU D φ) p)) l +
      2 * |Λ| * jetProduct (jetProduct (radialSequence D W p) (radialSequence D W p))
        (radialSequence D W p) l := by
  let A := fun q => W q*partialV D (partialV D W) q
  let B := fun q => partialU D W q*partialU D W q
  let C := fun q => partialV D W q*partialV D W q
  let E := fun q => (W q*W q)*(partialV D φ q*partialV D φ q)
  let F := fun q => (W q*W q)*(partialU D φ q*partialU D φ q)
  let G := fun q => (W q*W q)*W q
  have hWn : ContDiffOn ℝ l W D := hW.of_le (by exact_mod_cast (by omega : l ≤ l+2))
  have hWu1 : ContDiffOn ℝ (l+1 : ℕ) (partialU D W) D := contDiffOn_dirD (e := (1,0)) hD hW
  have hWv1 : ContDiffOn ℝ (l+1 : ℕ) (partialV D W) D := contDiffOn_dirD (e := (0,1)) hD hW
  have hWu : ContDiffOn ℝ l (partialU D W) D := hWu1.of_le (by exact_mod_cast Nat.le_succ l)
  have hWv : ContDiffOn ℝ l (partialV D W) D := hWv1.of_le (by exact_mod_cast Nat.le_succ l)
  have hWuu : ContDiffOn ℝ l (partialU D (partialU D W)) D := contDiffOn_dirD (e := (1,0)) hD hWu1
  have hWvv : ContDiffOn ℝ l (partialV D (partialV D W)) D := contDiffOn_dirD (e := (0,1)) hD hWv1
  have hφu : ContDiffOn ℝ l (partialU D φ) D := contDiffOn_dirD (e := (1,0)) hD hφ
  have hφv : ContDiffOn ℝ l (partialV D φ) D := contDiffOn_dirD (e := (0,1)) hD hφ
  have hA : ContDiffOn ℝ l A D := hWn.mul hWvv
  have hB : ContDiffOn ℝ l B D := hWu.mul hWu
  have hC : ContDiffOn ℝ l C D := hWv.mul hWv
  have hE : ContDiffOn ℝ l E D := (hWn.mul hWn).mul (hφv.mul hφv)
  have hF : ContDiffOn ℝ l F D := (hWn.mul hWn).mul (hφu.mul hφu)
  have hG : ContDiffOn ℝ l G D := (hWn.mul hWn).mul hWn
  have hGs : ContDiffOn ℝ l (fun q => 2 * |Λ| * G q) D := contDiffOn_const.mul hG
  have hpoly : EqOn (fun q => W q*partialU D (partialU D W) q)
      (fun q => ((A q+B q-C q)+E q-F q)+2 * |Λ| * G q) D := by
    intro q hq
    dsimp only [A,B,C,E,F,G]
    linear_combination heq q hq
  have he := iterU_congr l hpoly hp
  change radialSequence D (fun q => W q*partialU D (partialU D W) q) p l =
    radialSequence D (fun q => ((A q+B q-C q)+E q-F q)+2 * |Λ| * G q) p l at he
  rw [locexJet_sequence_add hD l (((hA.add hB).sub hC).add hE |>.sub hF) hGs hp,
    locexJet_sequence_sub hD l (((hA.add hB).sub hC).add hE) hF hp,
    locexJet_sequence_add hD l ((hA.add hB).sub hC) hE hp,
    locexJet_sequence_sub hD l (hA.add hB) hC hp,
    locexJet_sequence_add hD l hA hB hp] at he
  have hscaled := locexJet_iterU_const_mul hD l hG (2 * |Λ|) hp
  dsimp only at hscaled
  change radialSequence D (fun q => 2 * |Λ| * G q) p l = 2 * |Λ| * radialSequence D G p l at hscaled
  rw [hscaled,locexJet_sequence_four hD l hWn hWn hφv hφv hp,
    locexJet_sequence_four hD l hWn hWn hφu hφu hp,
    locexJet_sequence_three hD l hWn hWn hWn hp] at he
  have hlead := locexJet_product_rule hD l hWn hWuu hp
  have hsumA := locexJet_product_rule hD l hWn hWvv hp
  have hsumB := locexJet_product_rule hD l hWu hWu hp
  have hsumC := locexJet_product_rule hD l hWv hWv hp
  change radialSequence D (fun q => W q*partialU D (partialU D W) q) p l = _ at hlead
  change radialSequence D A p l = _ at hsumA
  change radialSequence D B p l = _ at hsumB
  change radialSequence D C p l = _ at hsumC
  rw [hlead,hsumA,hsumB,hsumC] at he
  have hUU : ∀ i : ℕ, (partialU D)^[i] (partialU D (partialU D W)) p = (partialU D)^[i+2] W p := by
    intro i
    rw [show i+2 = i+(1+1) by omega,Function.iterate_add_apply]
    rfl
  simp_rw [hUU] at he
  have hiso := locexJet_lapse_isolate l (fun i => (partialU D)^[i] W p) _ hW0 he
  rw [hiso]
  have hsA : (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i] W p*(partialU D)^[i] (partialV D (partialV D W)) p)) =
      ∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i] W p*partialV D (partialV D ((partialU D)^[i] W)) p) := by
    apply sum_congr rfl
    intro i hi
    rw [locexJet_iterU_partialVV_comm hD hcl i
      (hW.of_le (by exact_mod_cast (by have := mem_range.mp hi; omega : i+2 ≤ l+2))) hp]
  have hsB : (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i] (partialU D W) p*(partialU D)^[i] (partialU D W) p)) =
      ∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i+1] W p*(partialU D)^[i+1] W p) := by
    apply sum_congr rfl
    intro i hi
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  have hsC : (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i] (partialV D W) p*(partialU D)^[i] (partialV D W) p)) =
      ∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (partialV D ((partialU D)^[l-i] W) p*partialV D ((partialU D)^[i] W) p) := by
    apply sum_congr rfl
    intro i hi
    rw [locexJet_iterU_partialV_comm hD hcl (l-i)
      (hW.of_le (by exact_mod_cast (by omega : l-i+1 ≤ l+2))) hp,
      locexJet_iterU_partialV_comm hD hcl i
      (hW.of_le (by exact_mod_cast (by have := mem_range.mp hi; omega : i+1 ≤ l+2))) hp]
  rw [hsA,hsB,hsC]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  ring

end CriticalCollapse.LocexLean
