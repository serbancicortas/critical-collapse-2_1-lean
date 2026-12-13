module

public import CriticalCollapse.Proofs.H4Glue.ExteriorUniform

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L227–246): all integral, joint
continuity, fourth-scalar, uniform-power and within-V derivative clauses,
including V=0, from the full B0-IN51 E1/E1'/H1–H13 conclusion.
The displayed K(C,w) is independent of uin, the exterior width and the
solution instance. The one-sided derivative is derived from recovered
C4 scalar regularity; it is not an added fourth-scalar hypothesis. -/
theorem h4Ext_full_from_background_of_inputs {Q : Rectangle} {Λ uin b w C κ : ℝ} {n : ℕ}
    {Ω r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hw : w = (2*(n:ℝ)-1)/(2*(n:ℝ))+1)
    (huin : uin < 0) (hb : 0 < b) (hI : Q.I = Ico uin 0) (hJ : Q.J = Icc 0 b)
    (hC : 2 ≤ C) (hsmall : C*|uin|^w ≤ 1/4)
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ Q.domain Ω r φ ∧
      EqOn Ω Ωminus {p | p.1 ∈ Ico uin 0 ∧ p.2 = 0} ∧
      EqOn r rminus {p | p.1 ∈ Ico uin 0 ∧ p.2 = 0} ∧
      EqOn φ φminus {p | p.1 ∈ Ico uin 0 ∧ p.2 = 0} ∧
      ∀ p ∈ Q.domain,
        C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)| ∧
        C⁻¹*|p.1|⁻¹ ≤ |partialU Q.domain φ p| ∧
        |partialU Q.domain φ p| ≤ C*|p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |v Q j φ p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |v Q (j-1) (partialU Q.domain (partialV Q.domain φ)) p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
        |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
        |partialU Q.domain r p+1/2| ≤ C*|p.1|^w ∧
        |partialV Q.domain r p-κ/2*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-(w-1)*w) ∧
        (∀ i : ℕ, i ≤ 4 → |v Q i r p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
        |partialU Q.domain r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |v Q (i-1) (partialU Q.domain (partialV Q.domain r)) p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
        C⁻¹*|p.1|^(w-1) ≤ Ω p ∧ Ω p ≤ C*|p.1|^(w-1) ∧
        |partialU Q.domain Ω p| ≤ C*|p.1|^(w-2) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |v Q j (fun q => Real.log (Ω q)) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |v Q (j-1) (partialU Q.domain (partialV Q.domain (fun q => Real.log (Ω q)))) p| ≤
            C*|p.1|^((j:ℝ)*w-1)))
    : let K := 1+(100*C^12)/(4*w-1/2+1)+8*(max (2*C^8) ((100*C^12)/(4*w-1/2+1)))^3
      0 < K ∧
      ContinuousOn (fun p : ℝ × ℝ => ∫ t in p.1..0, v Q 3
        (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,p.2)) Q.domain ∧
      ∀ u ∈ Ico uin 0,
        ContDiffOn ℝ 4 (fun V => φ (u,V)) (Icc 0 b) ∧
        ContinuousOn (iteratedDerivWithin 4 (fun V => φ (u,V)) (Icc 0 b)) (Icc 0 b) ∧
        ∀ V ∈ Icc 0 b,
          (iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V =
              ∫ t in u..0, v Q 3
                (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V)) ∧
          |iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V| ≤
              K*|u|^(4*w+1/2) ∧
          |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc 0 b) V| ≤ K*|u|^(4*w) ∧
          HasDerivWithinAt
            (iteratedDerivWithin 2
              (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b))
            (∫ t in u..0, v Q 3
              (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V))
            (Icc 0 b) V := by
  have hsol := hB0IN51.1
  have hrows := hB0IN51.2.2.2.2
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 ≤ w := by
    rw [hw]
    have : 0 ≤ (2*(n:ℝ)-1)/(2*(n:ℝ)) := div_nonneg (by linarith) (by positivity)
    linarith only [this]
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hrad : ∀ p ∈ Q.domain, |p.1|/4 ≤ r p := by
    intro p hp
    have hpI : p.1 ∈ Ico uin 0 := hI ▸ hp.1
    have hU : 0 < |p.1| := abs_pos.mpr hpI.2.ne
    have hUin : |p.1| ≤ |uin| := by
      rw [abs_of_neg hpI.2,abs_of_neg huin]
      linarith only [hpI.1]
    have hsize : C*|p.1|^w ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hUin hw0) hC0).trans hsmall
    have hrow := (hrows p hp).2.2.2.2.2.2.1
    rw [Real.rpow_add hU,Real.rpow_one] at hrow
    have hneg : p.1 = -|p.1| := by rw [abs_of_neg hpI.2,neg_neg]
    have hh := (abs_le.mp hrow).1
    nlinarith only [hh,hneg,mul_le_mul_of_nonneg_right hsize hU.le]
  have hr : ∀ p ∈ Q.domain, 0 < r p := by
    intro p hp
    have hpI : p.1 ∈ Ico uin 0 := hI ▸ hp.1
    exact (div_pos (abs_pos.mpr hpI.2.ne) (by norm_num : (0:ℝ) < 4)).trans_le (hrad p hp)
  have hfull := h4Ext_explicit_constant_from_background_of_inputs hn hw
    huin hb hI hJ hC hsmall hB0IN51
  refine ⟨hfull.1,hfull.2.1,?_⟩
  intro u hu
  have he := hfull.2.2 u hu
  refine ⟨he.1,he.2.1,?_⟩
  have hmap : MapsTo (fun v => (u,v)) (Icc 0 b) Q.domain := by
    intro v hv
    exact ⟨hI.symm ▸ hu,hJ.symm ▸ hv⟩
  have hR : ContDiffOn ℝ 3 (fun v => Real.sqrt (r (u,v))) (Icc 0 b) :=
    ((hsol.2.2.2.1.of_le (by norm_num : (3:WithTop ℕ∞) ≤ 4)).comp
      (contDiffOn_const.prodMk contDiffOn_id) hmap).sqrt
      (fun v hv => (hr _ (hmap hv)).ne')
  have hφD : ContDiffOn ℝ 3 (derivWithin (fun t => φ (u,t)) (Icc 0 b)) (Icc 0 b) :=
    he.1.derivWithin (uniqueDiffOn_Icc hb) (by norm_num)
  have hF := hR.mul hφD
  intro V hV
  have heV := he.2.2 V hV
  refine ⟨heV.1,heV.2.1,heV.2.2,?_⟩
  have hd := (hF.differentiableOn_iteratedDerivWithin (m := 2)
    (by norm_num) (uniqueDiffOn_Icc hb) V hV).hasDerivWithinAt
  have hEq : derivWithin
      (iteratedDerivWithin 2
        (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b))
      (Icc 0 b) V =
      ∫ t in u..0, v Q 3
        (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V) := by
    simpa only [show (3:ℕ)=2+1 from rfl,iteratedDerivWithin_succ] using heV.1
  rwa [hEq] at hd

end CriticalCollapse.H4Glue
