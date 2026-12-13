module

public import CriticalCollapse.Proofs.C3Fwd.ExteriorEndpointAnalysis
public import CriticalCollapse.Proofs.C3Fwd.ExteriorSourceWeights

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Transport integration from the exterior endpoint.
section
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L237–240): integrate the genuine
second transport jet back from u=0 using only the derived exterior rows.
The vanishing endpoint trace, source integrability and FTC identity are
all proved here from C3 scalar/C4 radius and the landed H4 transport.
The coefficient and weight are uniform in the outgoing slice. -/
theorem h4Ext_physical_endpoint_of_inputs {Q : Rectangle} {Λ uin b w C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (huin : uin < 0) (hb : 0 < b) (hI : Q.I = Ico uin 0) (hJ : Q.J = Icc 0 b)
    (hw : 1 ≤ w) (hC : 2 ≤ C)
    (hB0IN51 : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p)
    (hrad : ∀ p ∈ Q.domain, |p.1|/4 ≤ r p)
    (hrupper : ∀ p ∈ Q.domain, r p ≤ C*|p.1|)
    (hr1 : ∀ p ∈ Q.domain, |v Q 1 r p| ≤ C*|p.1|^(w+1))
    (hr2 : ∀ p ∈ Q.domain, |v Q 2 r p| ≤ C*|p.1|^(2*w+1))
    (hr3 : ∀ p ∈ Q.domain, |v Q 3 r p| ≤ C*|p.1|^(3*w+1))
    (hpu : ∀ p ∈ Q.domain, |partialU Q.domain φ p| ≤ C*|p.1|^(-1:ℝ))
    (hpuv : ∀ p ∈ Q.domain, |v Q 1 (partialU Q.domain φ) p| ≤ C*|p.1|^(w-1))
    (hpuvv : ∀ p ∈ Q.domain, |v Q 2 (partialU Q.domain φ) p| ≤ C*|p.1|^(2*w-1))
    (hpv : ∀ p ∈ Q.domain, |v Q 1 φ p| ≤ C*|p.1|^w)
    (hpvv : ∀ p ∈ Q.domain, |v Q 2 φ p| ≤ C*|p.1|^(2*w))
    (hpvvv : ∀ p ∈ Q.domain, |v Q 3 φ p| ≤ C*|p.1|^(3*w)) :
    ∀ u ∈ Ico uin 0, ∀ V ∈ Icc 0 b,
      v Q 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (u,V) =
        ∫ t in u..0, v Q 2
          (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))) (t,V) := by
  let F := fun p => Real.sqrt (r p)*partialV Q.domain φ p
  let S := fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))
  have hF : ContDiffOn ℝ 2 F Q.domain :=
    (((hB0IN51.2.2.2.1.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')).mul
      (Calc.contDiffOn_partialV Q.unique hB0IN51.2.2.2.2.1))
  have hGc : ContinuousOn (v Q 2 F) Q.domain := (v_regular Q 2 0 hF).continuousOn
  have hqc : ContinuousOn (v Q 2 S) Q.domain :=
    (h4Ext_source_third_continuous hB0IN51 hr).1.continuousOn
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  intro u hu V hV
  have hmap : MapsTo (fun t => (t,V)) (Ico u 0) Q.domain := by
    intro t ht
    exact ⟨hI.symm ▸ ⟨hu.1.trans ht.1,ht.2⟩,hJ.symm ▸ hV⟩
  have hGbound : ∀ t ∈ Ico u 0,
      |v Q 2 F (t,V)| ≤ (4*(2*C^8)^2)*|t|^(3*w+1/2) := by
    intro t ht
    exact h4Ext_second_transport_bound_of_inputs hb hJ hB0IN51 hr (hmap ht)
      (abs_pos.mpr ht.2.ne) hC (hrad _ (hmap ht)) (hrupper _ (hmap ht))
      (hr1 _ (hmap ht)) (hr2 _ (hmap ht)) (hr3 _ (hmap ht))
      (hpv _ (hmap ht)) (hpvv _ (hmap ht)) (hpvvv _ (hmap ht))
  have hqbound : ∀ t ∈ Ico u 0,
      |v Q 2 S (t,V)| ≤ (10*C^9)*|t|^(3*w-1/2) := by
    intro t ht
    exact h4Ext_source_second_bound_of_inputs hB0IN51 hr (hmap ht)
      (abs_pos.mpr ht.2.ne) hC (hrad _ (hmap ht)) (hr1 _ (hmap ht))
      (hr2 _ (hmap ht)) (hr3 _ (hmap ht)) (hpu _ (hmap ht))
      (hpuv _ (hmap ht)) (hpuvv _ (hmap ht))
  apply h4Ext_integral_from_endpoint hu.2 (by linarith only [hw] : -1 < 3*w-1/2)
    (by linarith only [hw] : 0 < 3*w+1/2) (by positivity)
    (hGc.comp (continuous_id.prodMk continuous_const).continuousOn hmap)
    (hqc.comp (continuous_id.prodMk continuous_const).continuousOn hmap) ?_ hGbound hqbound
  intro t ht
  have hd := Trans.h4Trans_commuted_slice Q.ordI Q.nontrivialI Q.ordJ Q.nontrivialJ
    hB0IN51 (by norm_num : 1 ≤ 2) (by norm_num : 2+1 ≤ 3) hr (hmap ht)
  exact hd.mono (fun x hx => hI.symm ▸ ⟨hu.1.trans hx.1,hx.2⟩)
end

-- Recovery and bounds for the fourth scalar jet.
section
open Set

/-- Graph node H4-EXT (H4-CHECK L240–246): recover and bound the
fourth scalar jet from the differentiated transport integral and the
printed scalar/radius rows. Square-root weights and C4 scalar regularity
are both derived. The coefficient is independent of the evaluation V. -/
theorem h4Ext_fourth_trace_bound {a b U w C CY : ℝ} {r f H : ℝ → ℝ}
    (hab : a < b) (hU : 0 < U) (hC : 2 ≤ C) (hCY : 0 ≤ CY)
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < r v)
    (hrad : ∀ v ∈ Icc a b, U/4 ≤ r v)
    (hr1 : ∀ v ∈ Icc a b, |derivWithin r (Icc a b) v| ≤ C*U^(w+1))
    (hr2 : ∀ v ∈ Icc a b, |iteratedDerivWithin 2 r (Icc a b) v| ≤ C*U^(2*w+1))
    (hr3 : ∀ v ∈ Icc a b, |iteratedDerivWithin 3 r (Icc a b) v| ≤ C*U^(3*w+1))
    (hf1 : ∀ v ∈ Icc a b, |derivWithin f (Icc a b) v| ≤ C*U^w)
    (hf2 : ∀ v ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) v| ≤ C*U^(2*w))
    (hf3 : ∀ v ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) v| ≤ C*U^(3*w))
    (hH : ContinuousOn H (Icc a b))
    (hHbound : ∀ v ∈ Icc a b, |H v| ≤ CY*U^(4*w+1/2))
    (hd : ∀ v ∈ Icc a b, HasDerivWithinAt
      (iteratedDerivWithin 2
        (fun t => Real.sqrt (r t)*derivWithin f (Icc a b) t) (Icc a b))
      (H v) (Icc a b) v) :
    ContDiffOn ℝ 4 f (Icc a b) ∧
    ContinuousOn (iteratedDerivWithin 4 f (Icc a b)) (Icc a b) ∧
    (∀ v ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) v| ≤
      8*(max (2*C^8) CY)^3*U^(4*w)) := by
  have hs : ContDiffOn ℝ 3 (fun v => Real.sqrt (r v)) (Icc a b) :=
    hr.sqrt (fun v hv => (hpos v hv).ne')
  have he := h4Ext_recover_fourth hab hs hf
    (fun v hv => Real.sqrt_pos.mpr (hpos v hv)) hH hd
  refine ⟨he.1,he.2.1,?_⟩
  intro v hv
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hc8 : C ≤ C^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 (by norm_num : (1:ℕ) ≤ 8)
  have hCH : C ≤ max (2*C^8) CY :=
    (hc8.trans (by nlinarith only [pow_nonneg hC0 8])).trans (le_max_left _ _)
  have hbig : 1 ≤ max (2*C^8) CY := hC1.trans hCH
  have hj := h4Ext_sqrt_jet_bounds hab hr hpos hv hU hC (hrad v hv)
    (hr1 v hv) (hr2 v hv) (hr3 v hv)
  have hz : |(Real.sqrt (r v))⁻¹| ≤ C*U^(-1/2:ℝ) := by
    simpa only [neg_div] using h4Rii_invSqrt_bound hU hC (hrad v hv)
  have hh := h4Ext_fourth_jet_weight hU hbig
    (hz.trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
    ((hHbound v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (hj.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hj.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hj.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((hf1 v hv).trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
    ((hf2 v hv).trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
    ((hf3 v hv).trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
  rw [he.2.2 v hv]
  convert hh using 1
  congr 1
  simp only [iteratedDerivWithin_one]
  ring
end

-- The exterior estimate with an explicit constant.
section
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
end

-- The exterior coordinate rectangle.
section
open Set B0.Hyp51

/-- H4-CHECK L227 and BRANCH-ZERO L1846: the actual exterior
coordinate rectangle [uin,0) × [0,V0]. This is the source domain,
with its nondegeneracy proved from the standing source signs. -/
def h4ExteriorRectangle (uin V0 : ℝ) (huin : uin < 0) (hV0 : 0 < V0) : Rectangle where
  I := Ico uin 0
  J := Icc 0 V0
  ordI := ordConnected_Ico
  ordJ := ordConnected_Icc
  nontrivialI := ⟨uin,⟨le_rfl,huin⟩,uin/2,⟨by linarith,by linarith⟩,by linarith⟩
  nontrivialJ := ⟨0,⟨le_rfl,hV0.le⟩,V0,⟨hV0.le,le_rfl⟩,hV0.ne⟩
end

end CriticalCollapse.C3Fwd
