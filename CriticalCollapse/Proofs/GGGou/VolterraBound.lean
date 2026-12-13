module

public import Mathlib
public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.Goursat.GT17Bridge

@[expose] public section

/-!
# GG-GOU, Step C tools: the linear Grönwall lemma on an oriented interval

 §2.1, Step C (C2)-(C3), L.130-150: "The linear Grönwall lemma
(EXT:gronwall, in the variable `|v - v₀|`, either orientation)". The interval is
`uIcc v₀ v₁` (any orientation of the data corner `v₀`), the integrals are oriented.

* `gronwall_uIcc`: `φ ≥ 0` continuous, `φ v ≤ A + K |∫_{v₀}^v φ|` gives `φ ≤ A e^{K |v₁ - v₀|}`;
* `volterra_norm_bound`: if `D v = a + ∫_{v₀}^v G` with `‖G‖ ≤ K ‖D‖ + B`, then
  `‖D‖ ≤ (‖a‖ + |v₁ - v₀| B) e^{K |v₁ - v₀|}` (the form used twice in Step C).
-/

namespace CriticalCollapse
namespace GGGou

open Set MeasureTheory intervalIntegral

/-- EXT:gronwall in the form of (C2), L.140: the linear Grönwall lemma in
the variable `|v - v₀|`, for either orientation of `uIcc v₀ v₁`. -/
theorem gronwall_uIcc {φ : ℝ → ℝ} {v₀ v₁ A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hφ : ContinuousOn φ (uIcc v₀ v₁)) (h0 : ∀ v ∈ uIcc v₀ v₁, 0 ≤ φ v)
    (h : ∀ v ∈ uIcc v₀ v₁, φ v ≤ A + K * |∫ y in v₀..v, φ y|) :
    ∀ v ∈ uIcc v₀ v₁, φ v ≤ A * Real.exp (K * |v₁ - v₀|) := by
  rcases le_total v₀ v₁ with hle | hle
  · have hI : uIcc v₀ v₁ = Icc v₀ v₁ := uIcc_of_le hle
    rw [hI] at hφ h0 h
    have key := Ext.gronwall_integral_const (f := φ) (t₀ := v₀) (t₁ := v₁) (A := A) (κ := K)
      hφ hK (by
        intro t ht
        have h1 := h t ht
        have hsub : Icc v₀ t ⊆ Icc v₀ v₁ := Icc_subset_Icc_right ht.2
        have hnn : 0 ≤ ∫ y in v₀..t, φ y :=
          intervalIntegral.integral_nonneg ht.1 (fun y hy => h0 y (hsub hy))
        rw [abs_of_nonneg hnn] at h1
        rw [intervalIntegral.integral_const_mul]
        exact h1)
    intro v hv
    rw [hI] at hv
    refine (key v hv).trans ?_
    gcongr
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    linarith [hv.2]
  · have hI : uIcc v₀ v₁ = Icc v₁ v₀ := uIcc_of_ge hle
    rw [hI] at hφ h0 h
    have hmaps : MapsTo (fun x : ℝ => -x) (Icc (-v₀) (-v₁)) (Icc v₁ v₀) :=
      fun x hx => ⟨le_neg.mp hx.2, neg_le.mp hx.1⟩
    have key := Ext.gronwall_integral_const (f := fun t => φ (-t)) (t₀ := -v₀) (t₁ := -v₁)
      (A := A) (κ := K) (hφ.comp continuousOn_neg hmaps) hK (by
        intro t ht
        have ht' := hmaps ht
        have h1 := h (-t) ht'
        have hsub : Icc (-t) v₀ ⊆ Icc v₁ v₀ := Icc_subset_Icc_left ht'.1
        have hnn : 0 ≤ ∫ y in -t..v₀, φ y :=
          intervalIntegral.integral_nonneg ht'.2 (fun y hy => h0 y (hsub hy))
        have e1 : ∫ y in v₀..-t, φ y = -∫ y in -t..v₀, φ y := intervalIntegral.integral_symm _ _
        rw [e1, abs_neg, abs_of_nonneg hnn] at h1
        have e2 : ∫ s in -v₀..t, K * φ (-s) = K * ∫ y in -t..v₀, φ y := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_neg (fun s => φ s), neg_neg]
        rw [e2]
        exact h1)
    intro v hv
    rw [hI] at hv
    have hv' : -v ∈ Icc (-v₀) (-v₁) := ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩
    have h2 := key (-v) hv'
    simp only [neg_neg] at h2
    refine h2.trans ?_
    gcongr
    rw [abs_of_nonpos (sub_nonpos.2 hle)]
    linarith [hv.1]

/-- Linear Volterra bound ((C2) "Uniform bound" and (C3)): if
`D v = a + ∫_{v₀}^v G` on `uIcc v₀ v₁` with `‖G y‖ ≤ K ‖D y‖ + B`, then
`‖D v‖ ≤ (A + |v₁ - v₀| B) e^{K |v₁ - v₀|}` whenever `‖a‖ ≤ A`. -/
theorem volterra_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D G : ℝ → E} {a : E} {v₀ v₁ A B K : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : ‖a‖ ≤ A)
    (hD : ContinuousOn D (uIcc v₀ v₁)) (hG : ContinuousOn G (uIcc v₀ v₁))
    (hid : ∀ v ∈ uIcc v₀ v₁, D v = a + ∫ y in v₀..v, G y)
    (hGb : ∀ y ∈ uIcc v₀ v₁, ‖G y‖ ≤ K * ‖D y‖ + B) :
    ∀ v ∈ uIcc v₀ v₁, ‖D v‖ ≤ (A + |v₁ - v₀| * B) * Real.exp (K * |v₁ - v₀|) := by
  have hA0 : 0 ≤ A := (norm_nonneg a).trans hA
  apply gronwall_uIcc (by positivity) hK hD.norm (fun v _ => norm_nonneg _)
  intro v hv
  have hsub : uIcc v₀ v ⊆ uIcc v₀ v₁ := uIcc_subset_uIcc left_mem_uIcc hv
  have hDn : ContinuousOn (fun y => ‖D y‖) (uIcc v₀ v) := hD.norm.mono hsub
  have hmaj : ContinuousOn (fun y => K * ‖D y‖ + B) (uIcc v₀ v) :=
    (hDn.const_smul K).add continuousOn_const
  have h1 : ‖∫ y in v₀..v, G y‖ ≤ |∫ y in v₀..v, ‖G y‖| :=
    intervalIntegral.norm_integral_le_abs_integral_norm
  have h2 : |∫ y in v₀..v, ‖G y‖| ≤ |∫ y in v₀..v, (K * ‖D y‖ + B)| :=
    Goursat.abs_integral_mono_of_le ((hG.mono hsub).norm) hmaj (fun _ _ => norm_nonneg _)
      (fun y hy => hGb y (hsub hy))
  have e : ∫ y in v₀..v, (K * ‖D y‖ + B) = K * (∫ y in v₀..v, ‖D y‖) + (v - v₀) * B := by
    rw [intervalIntegral.integral_add (hDn.intervalIntegrable.const_mul K)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have h3 : |∫ y in v₀..v, (K * ‖D y‖ + B)| ≤ K * |∫ y in v₀..v, ‖D y‖| + |v₁ - v₀| * B := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hK, abs_mul, abs_of_nonneg hB]
    have hvv : |v - v₀| ≤ |v₁ - v₀| := by
      have := abs_sub_left_of_mem_uIcc hv
      simpa [abs_sub_comm] using this
    gcongr
  calc ‖D v‖ = ‖a + ∫ y in v₀..v, G y‖ := by rw [hid v hv]
    _ ≤ ‖a‖ + ‖∫ y in v₀..v, G y‖ := norm_add_le _ _
    _ ≤ A + (K * |∫ y in v₀..v, ‖D y‖| + |v₁ - v₀| * B) := by
        gcongr; exact h1.trans (h2.trans h3)
    _ = A + |v₁ - v₀| * B + K * |∫ y in v₀..v, ‖D y‖| := by ring

end GGGou
end CriticalCollapse
