module

public import CriticalCollapse.Proofs.Remainder.ScalarCommutedIdentity
public import CriticalCollapse.Proofs.Remainder.ScalarJetScale
public import CriticalCollapse.Proofs.Remainder.ExteriorScalarTransport

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1: the actual second scalar difference
from normalized lower scalar/radius estimates and transformed cone
data. The source has no second scalar difference input: the background
second scalar jet is shared. The commuted equation, all coefficient
derivatives, within-slice transport and positive-radius division are
proved internally. This is an analytic source-estimate reduction. -/
theorem extD2_scalar_from_normalized_estimates {C M B E : ℝ}
    (hC : 0 < C) (hM : 0 ≤ M) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ K > 0, ∀ a b W Λ β η ε : ℝ,
      a < b → b < 0 → 0 < W → -1 ≤ a → 0 ≤ η → 0 ≤ 2*β-1/2-η →
      ε ∈ Icc (0:ℝ) 1 → |b|^η ≤ E*ε →
      ∀ Ω r φ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ →
      IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE →
      let Q := Icc a b ×ˢ Icc 0 W
      let s : ℝ × ℝ → Fin 8 → ℝ := fun p =>
        ![|p.1|,1,|p.1| *|p.1|^β,|p.1|^β,|p.1| *(|p.1|^β)^2,
          |p.1|^β,(|p.1|^β)^2,1/|p.1|]
      let y : ℝ × ℝ → Fin 8 → ℝ := fun p =>
        ![r p,partialU Q r p,partialV Q r p,partialU Q (partialV Q r) p,
          partialV Q (partialV Q r) p,partialV Q φ p,partialV Q (partialV Q φ) p,partialU Q φ p]
      let yE : ℝ × ℝ → Fin 8 → ℝ := fun p =>
        ![rE p,partialU Q rE p,partialV Q rE p,partialU Q (partialV Q rE) p,
          partialV Q (partialV Q rE) p,partialV Q φE p,partialV Q (partialV Q φ) p,partialU Q φE p]
      let z := fun p i => y p i/s p i
      let zE := fun p i => yE p i/s p i
      (∀ p ∈ Q, (∀ i, |z p i| ≤ C) ∧ (∀ i, |zE p i| ≤ C) ∧
        C⁻¹ ≤ z p 0 ∧ C⁻¹ ≤ zE p 0) →
      (∀ p ∈ Q, ∀ i, |zE p i-z p i| ≤ M*ε*|p.1|^(-η)) →
      (∀ V ∈ Icc 0 W,
        |partialV Q (partialV Q φE) (b,V)-(1-ε)*partialV Q (partialV Q φ) (b,V)| ≤ B*|b|^(2*β)) →
      ∀ p ∈ Q,
        |partialV Q (partialV Q φE) p-(1-ε)*partialV Q (partialV Q φ) p| ≤
          K*ε*|p.1|^(2*β-η) := by
  obtain ⟨KS,hKS,HS⟩ := scalar_commuted_source_scaled hC hM
  let K := C*(B*E+KS/2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro a b W Λ β η ε hab hb hW ha hη hβ hε hsmall Ω r φ ΩE rE φE hs he
    Q s y yE z zE hnorm hdiff hedge p hp
  have hQ := hs.2.1
  have hcl : Q ⊆ closure (interior Q) := by
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hab.ne,closure_interior_Icc hW.ne]
  have hx (q : ℝ × ℝ) (hq : q ∈ Q) : 0 < |q.1| :=
    abs_pos.mpr (hq.1.2.trans_lt hb).ne
  have hsPos (q : ℝ × ℝ) (hq : q ∈ Q) (i : Fin 8) : 0 < s q i := by
    have := hx q hq
    fin_cases i <;> dsimp [s] <;> positivity
  have hradius (q : ℝ × ℝ) (hq : q ∈ Q) :
      |q.1|/C ≤ r q ∧ |q.1|/C ≤ rE q ∧ rE q ≤ C*|q.1| := by
    obtain ⟨_,hnE,hr,hrE⟩ := hnorm q hq
    change C⁻¹ ≤ r q/|q.1| at hr
    change C⁻¹ ≤ rE q/|q.1| at hrE
    have hr' := (le_div_iff₀ (hx q hq)).mp hr
    have hrE' := (le_div_iff₀ (hx q hq)).mp hrE
    have hupper := (abs_le.mp (hnE 0)).2
    change rE q/|q.1| ≤ C at hupper
    refine ⟨by simpa only [div_eq_mul_inv,mul_comm] using hr',
      by simpa only [div_eq_mul_inv,mul_comm] using hrE',
      (div_le_iff₀ (hx q hq)).mp hupper⟩
  have hr (q : ℝ × ℝ) (hq : q ∈ Q) : 0 < r q :=
    (div_pos (hx q hq) hC).trans_le (hradius q hq).1
  have hrE (q : ℝ × ℝ) (hq : q ∈ Q) : 0 < rE q :=
    (div_pos (hx q hq) hC).trans_le (hradius q hq).2.1
  let G := fun q => scalarTransportJetMap (yE q) 1-(1-ε)*scalarTransportJetMap (y q) 1-
    (1-ε)*(scalarTransportJetMap (yE q) 0-scalarTransportJetMap (y q) 0)*y q 6
  have hSource (q : ℝ × ℝ) (hq : q ∈ Q) : |G q| ≤ KS*ε*|q.1|^(2*β-1-η) := by
    let x := |q.1|
    let t := x^β
    let w := ε*x^(-η)
    have hx0 := hx q hq
    have hx1 : x ≤ 1 := by dsimp only [x]; rw [abs_of_neg (hq.1.2.trans_lt hb)]; linarith only [ha,hq.1.1]
    have hw : ε ≤ w := by
      have H := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show -η ≤ (0:ℝ) by linarith)
      simpa only [Real.rpow_zero,mul_one] using mul_le_mul_of_nonneg_left H hε.1
    obtain ⟨hz,hzE,hz0,hzE0⟩ := hnorm q hq
    have hd : ∀ i, |zE q i-z q i| ≤ M*w := by
      intro i
      simpa only [w,mul_assoc] using hdiff q hq i
    have H := HS x t hx0 (Real.rpow_pos_of_pos hx0 β) (z q) (zE q)
      hz hzE hz0 hzE0 ε w hε hw hd
    have rebuild (Y : ℝ × ℝ → Fin 8 → ℝ) :
        (fun i => s q i*(Y q i/s q i)) = Y q := by
      funext i
      exact mul_div_cancel₀ (Y q i) (hsPos q hq i).ne'
    change |scalarTransportJetMap (fun i => s q i*zE q i) 1-
      (1-ε)*scalarTransportJetMap (fun i => s q i*z q i) 1-
      (1-ε)*(scalarTransportJetMap (fun i => s q i*zE q i) 0-
        scalarTransportJetMap (fun i => s q i*z q i) 0)*(s q 6*z q 6)| ≤ KS*w*t^2/x at H
    have hy : (fun i => s q i*z q i) = y q := rebuild y
    have hyE : (fun i => s q i*zE q i) = yE q := rebuild yE
    have hy6 : s q 6*z q 6 = y q 6 := congrFun hy 6
    rw [hy,hyE,hy6] at H
    apply H.trans_eq
    have ht : t^2 = x^(2*β) := by dsimp [t]; rw [mul_comm (2:ℝ) β,Real.rpow_mul hx0.le,Real.rpow_two]
    calc
      _ = KS*ε*((x^(-η)*x^(2*β))/x^(1:ℝ)) := by dsimp only [w]; rw [ht,Real.rpow_one]; ring
      _ = KS*ε*x^((-η+2*β)-1) := by rw [← Real.rpow_add hx0,← Real.rpow_sub hx0]
      _ = _ := by dsimp only [x]; congr 1; ring
  let f := fun u => partialV Q (partialV Q φE) (u,p.2)-(1-ε)*partialV Q (partialV Q φ) (u,p.2)
  let df := fun u => partialU Q (partialV Q (partialV Q φE)) (u,p.2)-
    (1-ε)*partialU Q (partialV Q (partialV Q φ)) (u,p.2)
  have hReg := Calc.contDiffOn_partialV hQ (Calc.contDiffOn_partialV hQ hs.2.2.2.2.1)
  have hRegE := Calc.contDiffOn_partialV hQ (Calc.contDiffOn_partialV hQ he.2.2.2.2.1)
  have hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (df u) (Icc a b) u := by
    intro u hu
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (hRegE.differentiableOn one_ne_zero _ ⟨hu,hp.2⟩)).sub
      ((Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
        (hReg.differentiableOn one_ne_zero _ ⟨hu,hp.2⟩)).const_mul (1-ε))
  have hR : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => rE (u,p.2))
      (partialU Q rE (u,p.2)) (Icc a b) u := by
    intro u hu
    exact Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (he.2.2.2.1.differentiableOn (by norm_num) _ ⟨hu,hp.2⟩)
  have hODE : ∀ u ∈ Icc a b,
      2*df u+(partialU Q rE (u,p.2)/rE (u,p.2))*f u = G (u,p.2) := by
    intro u hu
    exact scalarTransportJetMap_difference hcl hcl hs he hr hrE ⟨hu,hp.2⟩ ⟨hu,hp.2⟩
  have H := exterior_scalar_jet_transport hab hb hβ hε.1 hE hB hKS.le hC hR hf
    (fun u hu => (hradius (u,p.2) ⟨hu,hp.2⟩).2) hODE
    (fun u hu => hSource (u,p.2) ⟨hu,hp.2⟩) hsmall (hedge p.2 hp.2) p.1 hp.1
  exact H

end CriticalCollapse.Remainder
