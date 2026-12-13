module

public import CriticalCollapse.Proofs.H4Glue.ExteriorPhysicalEndpoint
public import CriticalCollapse.Proofs.H4Glue.ExteriorParameterIntegral
public import CriticalCollapse.Proofs.H4Glue.ExteriorJointContinuity
public import CriticalCollapse.Proofs.H4Glue.ExteriorFourthTrace
public import CriticalCollapse.Proofs.H4Glue.ExteriorWeights

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L227–246): the explicit-constant exterior
conclusion from the derived source rows, with C3 scalar/C4 radius.
Endpoint vanishing, transport integration, dominated within-interval
differentiation, C4 scalar recovery and the uniform fourth weight are
proved. The coefficient is the displayed function of C and w alone, independent
of uin, the exterior width, the solution fields and the evaluation point.
This is a helper using source rows, not a replacement B0-IN51 contract. -/
theorem h4Ext_explicit_constant_of_rows {Q : Rectangle} {Λ uin b w C : ℝ} {n : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hw : w = (2*(n:ℝ)-1)/(2*(n:ℝ))+1)
    (huin : uin < 0) (hb : 0 < b) (hI : Q.I = Ico uin 0) (hJ : Q.J = Icc 0 b)
    (hC : 2 ≤ C) (hB0IN51 : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p)
    (hB0IN51_rad : ∀ p ∈ Q.domain, |p.1|/4 ≤ r p)
    (hB0IN51_upper : ∀ p ∈ Q.domain, r p ≤ C*|p.1|)
    (hB0IN51_r1 : ∀ p ∈ Q.domain, |v Q 1 r p| ≤ C*|p.1|^(w+1))
    (hB0IN51_r2 : ∀ p ∈ Q.domain, |v Q 2 r p| ≤ C*|p.1|^(2*w+1))
    (hB0IN51_r3 : ∀ p ∈ Q.domain, |v Q 3 r p| ≤ C*|p.1|^(3*w+1))
    (hB0IN51_r4 : ∀ p ∈ Q.domain, |v Q 4 r p| ≤ C*|p.1|^(4*w+1))
    (hB0IN51_pu : ∀ p ∈ Q.domain, |partialU Q.domain φ p| ≤ C*|p.1|^(-1:ℝ))
    (hB0IN51_puv : ∀ p ∈ Q.domain, |v Q 1 (partialU Q.domain φ) p| ≤ C*|p.1|^(w-1))
    (hB0IN51_puvv : ∀ p ∈ Q.domain, |v Q 2 (partialU Q.domain φ) p| ≤ C*|p.1|^(2*w-1))
    (hB0IN51_pv : ∀ p ∈ Q.domain, |v Q 1 φ p| ≤ C*|p.1|^w)
    (hB0IN51_pvv : ∀ p ∈ Q.domain, |v Q 2 φ p| ≤ C*|p.1|^(2*w))
    (hB0IN51_pvvv : ∀ p ∈ Q.domain, |v Q 3 φ p| ≤ C*|p.1|^(3*w))
    (hB0IN51_ru : ∀ p ∈ Q.domain, |partialU Q.domain r p| ≤ C*|p.1|^(0:ℝ))
    (hB0IN51_ruv : ∀ p ∈ Q.domain, |v Q 1 (partialU Q.domain r) p| ≤ C*|p.1|^w)
    (hB0IN51_ruvv : ∀ p ∈ Q.domain, |v Q 2 (partialU Q.domain r) p| ≤ C*|p.1|^(2*w))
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
          |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc 0 b) V| ≤ K*|u|^(4*w) := by
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : 1 ≤ w := by
    rw [hw]
    have hh : 0 ≤ (2*(n:ℝ)-1)/(2*(n:ℝ)) := div_nonneg (by linarith) (by positivity)
    linarith only [hh]
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hp2 : -1 < 3*w-1/2 := by linarith only [hw1]
  have hp3 : -1 < 4*w-1/2 := by linarith only [hw1]
  let S := fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))
  let q2 := fun t V => v Q 2 S (t,V)
  let q3 := fun t V => v Q 3 S (t,V)
  let G := fun u V => v Q 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (u,V)
  have hdomain : Q.domain = Ico uin 0 ×ˢ Icc 0 b := by simp only [Rectangle.domain,hI,hJ]
  have hsource := h4Ext_source_third_continuous hB0IN51 hr
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => q2 p.1 p.2) (Ico uin 0 ×ˢ Icc 0 b) := by
    simpa only [← hdomain] using hsource.1.continuousOn
  have hc3 : ContinuousOn (fun p : ℝ × ℝ => q3 p.1 p.2) (Ico uin 0 ×ˢ Icc 0 b) := by
    simpa only [← hdomain] using hsource.2
  have hbound2 : ∀ t ∈ Ico uin 0, ∀ V ∈ Icc 0 b, |q2 t V| ≤ (10*C^9)*|t|^(3*w-1/2) := by
    intro t ht V hV
    have hp : (t,V) ∈ Q.domain := hdomain.symm ▸ ⟨ht,hV⟩
    exact h4Ext_source_second_bound_of_inputs hB0IN51 hr hp (abs_pos.mpr ht.2.ne) hC
      (hB0IN51_rad _ hp) (hB0IN51_r1 _ hp) (hB0IN51_r2 _ hp) (hB0IN51_r3 _ hp)
      (hB0IN51_pu _ hp) (hB0IN51_puv _ hp) (hB0IN51_puvv _ hp)
  have hbound3 : ∀ t ∈ Ico uin 0, ∀ V ∈ Icc 0 b, |q3 t V| ≤ (100*C^12)*|t|^(4*w-1/2) := by
    intro t ht V hV
    have hp : (t,V) ∈ Q.domain := hdomain.symm ▸ ⟨ht,hV⟩
    exact h4Ext_source_bound_of_inputs hB0IN51 hr hp (abs_pos.mpr ht.2.ne) hC
      (hB0IN51_rad _ hp) (hB0IN51_pu _ hp) (hB0IN51_r4 _ hp)
      (hB0IN51_r1 _ hp) (hB0IN51_r2 _ hp) (hB0IN51_r3 _ hp)
      (hB0IN51_ru _ hp) (hB0IN51_ruv _ hp) (hB0IN51_ruvv _ hp)
      (hB0IN51_pv _ hp) (hB0IN51_puv _ hp) (hB0IN51_pvv _ hp)
      (hB0IN51_puvv _ hp) (hB0IN51_pvvv _ hp)
  have hendpoint := h4Ext_physical_endpoint_of_inputs huin hb hI hJ hw1 hC hB0IN51 hr
    hB0IN51_rad hB0IN51_upper hB0IN51_r1 hB0IN51_r2 hB0IN51_r3
    hB0IN51_pu hB0IN51_puv hB0IN51_puvv hB0IN51_pv hB0IN51_pvv hB0IN51_pvvv
  let CY := (100*C^12)/(4*w-1/2+1)
  let CF := 8*(max (2*C^8) CY)^3
  let K := 1+CY+CF
  have hden : 0 < 4*w-1/2+1 := by linarith only [hw1]
  have hCY : 0 ≤ CY := div_nonneg (by positivity) hden.le
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hCYK : CY ≤ K := by dsimp [K]; linarith only [hCF]
  have hCFK : CF ≤ K := by dsimp [K]; linarith only [hCY]
  change 0 < K ∧ _
  refine ⟨hK,?_,?_⟩
  · have hh := h4Ext_joint_integral_continuous huin hp3
      (by positivity : 0 ≤ 100*C^12) hc3 hbound3
    simpa only [← hdomain] using hh
  intro u hu
  have huI : u ∈ Q.I := hI.symm ▸ hu
  have hU : 0 < |u| := abs_pos.mpr hu.2.ne
  have hsub : Ico u 0 ×ˢ Icc 0 b ⊆ Ico uin 0 ×ˢ Icc 0 b :=
    fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hparam := h4Ext_parameter_integral hu.2 hp2 hp3
    (by positivity : 0 ≤ 100*C^12) (by positivity : 0 ≤ 10*C^9)
    (hc2.mono hsub) (hc3.mono hsub) (q2 := q2) (q3 := q3) ?_ ?_ ?_
  · have ht := h4Ext_second_transport_trace hB0IN51 hr huI
    simp only [hJ] at ht
    have hD : ∀ V ∈ Icc 0 b, HasDerivWithinAt
        (iteratedDerivWithin 2
          (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b))
        (∫ t in u..0, q3 t V) (Icc 0 b) V := by
      intro V hV
      exact (hparam.2.1 V hV).congr_of_mem
        (fun v hv => (ht hv).symm.trans (hendpoint u hu v hv)) hV
    have hmap : MapsTo (fun v => (u,v)) (Icc 0 b) Q.domain := by
      intro v hv
      exact hdomain.symm ▸ ⟨hu,hv⟩
    have hR : ContDiffOn ℝ 3 (fun v => r (u,v)) (Icc 0 b) :=
      (hB0IN51.2.2.2.1.of_le (by norm_num)).comp
        (contDiffOn_const.prodMk contDiffOn_id) hmap
    have hφ : ContDiffOn ℝ 3 (fun v => φ (u,v)) (Icc 0 b) :=
      hB0IN51.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
    have hRj (j : ℕ) (hj : j ≤ 3) (V : ℝ) (hV : V ∈ Icc 0 b) :
        iteratedDerivWithin j (fun v => r (u,v)) (Icc 0 b) V = v Q j r (u,V) := by
      simpa only [hJ] using h4Glue_slice_jets (k := 3)
        (hB0IN51.2.2.2.1.of_le (by norm_num)) huI j hj (hJ.symm ▸ hV)
    have hφj (j : ℕ) (hj : j ≤ 3) (V : ℝ) (hV : V ∈ Icc 0 b) :
        iteratedDerivWithin j (fun v => φ (u,v)) (Icc 0 b) V = v Q j φ (u,V) := by
      simpa only [hJ] using h4Glue_slice_jets (k := 3) hB0IN51.2.2.2.2.1 huI j hj (hJ.symm ▸ hV)
    have hsize : ∀ V ∈ Icc 0 b, |∫ t in u..0, q3 t V| ≤ CY*|u|^(4*w+1/2) := by
      intro V hV
      simpa only [CY,show 4*w-1/2+1=4*w+1/2 by ring] using hparam.2.2 V hV
    have hrec := h4Ext_fourth_trace_bound hb hU hC hCY hR hφ
      (fun V hV => hr _ (hmap hV)) (fun V hV => hB0IN51_rad _ (hmap hV))
      (fun V hV => by rw [← iteratedDerivWithin_one,hRj 1 (by omega) V hV]; exact hB0IN51_r1 _ (hmap hV))
      (fun V hV => by rw [hRj 2 (by omega) V hV]; exact hB0IN51_r2 _ (hmap hV))
      (fun V hV => by rw [hRj 3 le_rfl V hV]; exact hB0IN51_r3 _ (hmap hV))
      (fun V hV => by rw [← iteratedDerivWithin_one,hφj 1 (by omega) V hV]; exact hB0IN51_pv _ (hmap hV))
      (fun V hV => by rw [hφj 2 (by omega) V hV]; exact hB0IN51_pvv _ (hmap hV))
      (fun V hV => by rw [hφj 3 le_rfl V hV]; exact hB0IN51_pvvv _ (hmap hV))
      hparam.1 hsize hD
    refine ⟨hrec.1,hrec.2.1,?_⟩
    intro V hV
    have hY : iteratedDerivWithin 3
        (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V =
          ∫ t in u..0, q3 t V := by
      rw [show (3:ℕ)=2+1 from rfl,iteratedDerivWithin_succ]
      exact (hD V hV).derivWithin (uniqueDiffOn_Icc hb V hV)
    refine ⟨hY,?_,?_⟩
    · rw [hY]
      exact (hsize V hV).trans (mul_le_mul_of_nonneg_right hCYK (by positivity))
    · exact (hrec.2.2 V hV).trans (mul_le_mul_of_nonneg_right hCFK (by positivity))
  · intro t ht V hV
    have hp : (t,V) ∈ Q.domain := hdomain.symm ▸ ⟨⟨hu.1.trans ht.1,ht.2⟩,hV⟩
    simpa only [q2,q3,hJ] using h4Ext_second_source_derivative hB0IN51 hr (t,V) hp
  · intro t ht V hV
    exact hbound2 t ⟨hu.1.trans ht.1,ht.2⟩ V hV
  · intro t ht V hV
    exact hbound3 t ⟨hu.1.trans ht.1,ht.2⟩ V hV

end CriticalCollapse.H4Glue
