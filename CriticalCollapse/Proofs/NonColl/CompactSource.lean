module

public import CriticalCollapse.Proofs.NonColl.SourceConeRestriction

@[expose] public section
namespace CriticalCollapse.NonColl
open Set

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439): restriction and translation preserve the actual finite
cone derivatives, including the one-sided vertex derivative. -/
theorem nonCollapsingData_compactConeDerivatives
    {t b δ : ℝ} {j : ℕ} {f : ℝ → ℝ} (hδ : 0 < δ) (hδb : t+δ ≤ b)
    (hf : ContDiffOn ℝ j f (Icc t b)) :
    ∀ h ∈ Icc 0 δ,
      iteratedDerivWithin j (fun s => f (t+s)) (Icc 0 δ) h =
        iteratedDerivWithin j f (Icc t b) (t+h) := by
  intro h hh
  rw [nonCollapsingData_translateConeDerivatives,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Icc le_rfl hδb)
      (uniqueDiffOn_Icc (by linarith : t < t+δ))
      (uniqueDiffOn_Icc (by linarith : t < b)) hf
      (show t+h ∈ Icc t (t+δ) from ⟨by linarith [hh.1],by linarith [hh.2]⟩)]

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(Definition 6.1, Ray v): the source lapse ODE on a closed vertex
interval gives the identical constraint on every translated subinterval.
No regularity or positivity beyond the source interval is required. -/
theorem nonCollapsingData_compactConeRay
    {t b δ ε : ℝ} {r φ ω : ℝ → ℝ} (hδ : 0 < δ) (hδb : t+δ ≤ b)
    (hr : ContDiffOn ℝ 2 r (Icc t b))
    (hφ : ContDiffOn ℝ 1 φ (Icc t b))
    (hrv : ∀ v ∈ Icc t b, 0 < derivWithin r (Icc t b) v)
    (hODE : ∀ v ∈ Icc t b,
      HasDerivWithinAt (fun s => Real.log ((ω s)^2))
        ((derivWithin (derivWithin r (Icc t b)) (Icc t b) v +
          r v*((1-ε)*derivWithin φ (Icc t b) v)^2) /
            derivWithin r (Icc t b) v) (Icc t b) v) :
    ∀ h ∈ Icc 0 δ,
      derivWithin (derivWithin (fun s => r (t+s)) (Icc 0 δ)) (Icc 0 δ) h =
        derivWithin (fun s => Real.log ((ω (t+s))^2)) (Icc 0 δ) h *
          derivWithin (fun s => r (t+s)) (Icc 0 δ) h -
            r (t+h)*(derivWithin (fun s => (1-ε)*φ (t+s)) (Icc 0 δ) h)^2 := by
  have hm : MapsTo (fun h => t+h) (Icc 0 δ) (Icc t b) :=
    fun h hh => ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hdr := nonCollapsingData_compactConeDerivatives hδ hδb
    (hr.of_le (by norm_num) : ContDiffOn ℝ 1 r (Icc t b))
  have hdφ := nonCollapsingData_compactConeDerivatives hδ hδb hφ
  have hddr := nonCollapsingData_compactConeDerivatives hδ hδb hr
  intro h hh
  have H := (hODE (t+h) (hm hh)).comp h
    ((hasDerivWithinAt_id h (Icc 0 δ)).const_add t) hm
  have H' := H.derivWithin (uniqueDiffOn_Icc hδ h hh)
  simp only [mul_one] at H'
  have HE := (eq_div_iff (hrv (t+h) (hm hh)).ne').mp H'
  change derivWithin (fun s => Real.log ((ω (t+s))^2)) (Icc 0 δ) h *
    derivWithin r (Icc t b) (t+h) = _ at HE
  rw [derivWithin_const_mul_field]
  have hr1 := hdr h hh
  have hφ1 := hdφ h hh
  have hr2 := hddr h hh
  simp only [iteratedDerivWithin_one] at hr1 hφ1
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at hr2
  rw [hr1,hφ1,hr2]
  linarith

end CriticalCollapse.NonColl
