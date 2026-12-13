module

public import CriticalCollapse.Proofs.H4Glue.SliceJets
public import CriticalCollapse.Proofs.H4Glue.SqrtJetBounds
public import CriticalCollapse.Proofs.H4Glue.ExteriorJetWeights

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L237–239): the undifferentiated
square root has its source weight from r<=C U. -/
theorem h4Ext_sqrt_size {r U C : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr : 0 < r) (hbound : r ≤ C*U) :
    |Real.sqrt r| ≤ C*U^(1/2:ℝ) := by
  rw [abs_of_pos (Real.sqrt_pos.mpr hr),← Real.sqrt_eq_rpow]
  apply (Real.sqrt_le_iff).mpr
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  refine ⟨by positivity,?_⟩
  have hc2 : C ≤ C^2 := by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC)]
  have hh := mul_le_mul_of_nonneg_right hc2 hU.le
  rw [mul_pow,Real.sq_sqrt hU.le]
  exact hbound.trans hh

/-- Graph node H4-EXT (H4-CHECK L237–239): the actual second
transport jet is bounded by U^(3w+1/2), derived from the scalar/radius
rows at k=3. In particular the vanishing trace is not an input. -/
theorem h4Ext_second_transport_bound_of_inputs {Q : Rectangle} {Λ a b U w C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hJ : Q.J = Icc a b)
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain)
    (hU : 0 < U) (hC : 2 ≤ C)
    (hB0IN51_lower : U/4 ≤ r p) (hB0IN51_upper : r p ≤ C*U)
    (hr1 : |v Q 1 r p| ≤ C*U^(w+1))
    (hr2 : |v Q 2 r p| ≤ C*U^(2*w+1))
    (hr3 : |v Q 3 r p| ≤ C*U^(3*w+1))
    (hp1 : |v Q 1 φ p| ≤ C*U^w)
    (hp2 : |v Q 2 φ p| ≤ C*U^(2*w))
    (hp3 : |v Q 3 φ p| ≤ C*U^(3*w)) :
    |v Q 2 (fun q => Real.sqrt (r q)*partialV Q.domain φ q) p| ≤
      4*(2*C^8)^2*U^(3*w+1/2) := by
  let R := fun v => r (p.1,v)
  let f := fun v => φ (p.1,v)
  let s := fun v => Real.sqrt (R v)
  have hp' : p.2 ∈ Icc a b := hJ ▸ hp.2
  have hmap : MapsTo (fun v => (p.1,v)) (Icc a b) Q.domain := by
    intro v hv
    exact ⟨hp.1,hJ.symm ▸ hv⟩
  have hR : ContDiffOn ℝ 3 R (Icc a b) :=
    (hsol.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hf : ContDiffOn ℝ 3 f (Icc a b) :=
    hsol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hRpos : ∀ v ∈ Icc a b, 0 < R v := fun v hv => hr _ (hmap hv)
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC
  have hc8 : C ≤ C^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 (by norm_num : (1:ℕ) ≤ 8)
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hC8 : C ≤ 2*C^8 := hc8.trans (by nlinarith only [pow_nonneg hC0 8])
  have hbig : 1 ≤ 2*C^8 := hC1.trans hC8
  have hrj (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j R (Icc a b) p.2 = v Q j r p := by
    simpa only [R,hJ,Prod.mk.eta] using
      h4Glue_slice_jets (k := 3) (hsol.2.2.2.1.of_le (by norm_num)) hp.1 j hj hp.2
  have hpj (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j f (Icc a b) p.2 = v Q j φ p := by
    simpa only [f,hJ,Prod.mk.eta] using
      h4Glue_slice_jets (k := 3) hsol.2.2.2.2.1 hp.1 j hj hp.2
  have hsjet := h4Ext_sqrt_jet_bounds hab hR hRpos hp' hU hC hB0IN51_lower
    (by rw [← iteratedDerivWithin_one,hrj 1 (by omega)]; exact hr1)
    ((hrj 2 (by omega)) ▸ hr2) ((hrj 3 le_rfl) ▸ hr3)
  have hssize : |s p.2| ≤ (2*C^8)*U^(1/2:ℝ) :=
    (h4Ext_sqrt_size hU hC1 (hr p hp) hB0IN51_upper).trans
      (mul_le_mul_of_nonneg_right hC8 (by positivity))
  have hsf : ContDiffOn ℝ 2 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hs : ContDiffOn ℝ 3 s (Icc a b) := hR.sqrt (fun v hv => (hRpos v hv).ne')
  have hid := iteratedDerivWithin_mul (n := 2) hp' (uniqueDiffOn_Icc hab)
    ((hs.of_le (by norm_num)) p.2 hp') (hsf p.2 hp')
  norm_num [Finset.sum_range_succ,← iteratedDerivWithin_succ',iteratedDerivWithin_one] at hid
  have ht := h4Ext_second_transport_trace hsol hr hp.1 hp.2
  simp only [hJ] at ht
  rw [ht]
  change |iteratedDerivWithin 2 (s*derivWithin f (Icc a b)) (Icc a b) p.2| ≤ _
  rw [hid]
  have hh := h4Ext_second_jet_weight hU hbig hssize hsjet.1 hsjet.2.1
    (((hpj 1 (by omega)) ▸ hp1).trans (mul_le_mul_of_nonneg_right hC8 (by positivity)))
    (((hpj 2 (by omega)) ▸ hp2).trans (mul_le_mul_of_nonneg_right hC8 (by positivity)))
    (((hpj 3 le_rfl) ▸ hp3).trans (mul_le_mul_of_nonneg_right hC8 (by positivity)))
  simpa only [one_mul,iteratedDerivWithin_one] using hh

end CriticalCollapse.H4Glue
