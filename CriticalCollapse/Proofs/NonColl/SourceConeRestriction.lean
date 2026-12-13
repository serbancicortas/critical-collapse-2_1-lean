module

public import CriticalCollapse.Proofs.NonColl.ConeAdmissibility
public import CriticalCollapse.Proofs.NonColl.PhysicalLapseJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set
open scoped Pointwise

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(Definition 6.1, L.2311--2317): translating a compact cone interval
preserves every within-interval derivative, at every point. -/
theorem nonCollapsingData_translateConeDerivatives
    (t δ h : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    iteratedDerivWithin j (fun s => f (t+s)) (Icc 0 δ) h =
      iteratedDerivWithin j f (Icc t (t+δ)) (t+h) := by
  have he : t +ᵥ Icc (0:ℝ) δ = Icc t (t+δ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change t ≤ t+y ∧ t+y ≤ t+δ
      constructor <;> linarith [hy.1,hy.2]
    · intro hx
      refine ⟨x-t,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      change t+(x-t)=x
      ring
  simpa only [he] using
    congrFun (iteratedDerivWithin_comp_const_add (n := j) (f := f) (s := Icc 0 δ) t) h

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(Definition 6.1, BN-06): finite outgoing derivatives on a compact vertex
segment are exactly those on the source half-open cone. -/
theorem nonCollapsingData_sourceConeDerivatives
    {t δ : ℝ} {j : ℕ} {f : ℝ → ℝ} (hδ : 0 < δ) (htδ : t+δ < 0)
    (hf : ContDiffOn ℝ j f (Ico t 0)) :
    ∀ h ∈ Icc 0 δ,
      iteratedDerivWithin j (fun s => f (t+s)) (Icc 0 δ) h =
        iteratedDerivWithin j f (Ico t 0) (t+h) := by
  intro h hh
  rw [nonCollapsingData_translateConeDerivatives,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (show Icc t (t+δ) ⊆ Ico t 0 from
      fun x hx => ⟨hx.1,hx.2.trans_lt htδ⟩)
      (uniqueDiffOn_Icc (by linarith : t < t+δ)) (uniqueDiffOn_Ico t 0) hf
      (show t+h ∈ Icc t (t+δ) from ⟨by linarith [hh.1],by linarith [hh.2]⟩)]

/-- Graph nodes P:non-collapsing-data-definition#jet-compatibility and
P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1, L.2311--2317): the physical lapse prescribed on the
entire half-open cone satisfies the identical Ray equation after
compact restriction and translation. In particular its square can be
used in the corner calculation without a separate identification
hypothesis. All derivatives remain within their source domains. -/
theorem nonCollapsingData_sourceConeRay
    {t δ ε : ℝ} {r φ ω : ℝ → ℝ} (hδ : 0 < δ) (htδ : t+δ < 0)
    (hr : ContDiffOn ℝ 2 r (Ico t 0))
    (hφ : ContDiffOn ℝ 1 φ (Ico t 0))
    (hrv : ∀ v ∈ Ico t 0, 0 < derivWithin r (Ico t 0) v)
    (hODE : ∀ v ∈ Ico t 0,
      HasDerivWithinAt (fun s => Real.log ((ω s)^2))
        ((derivWithin (derivWithin r (Ico t 0)) (Ico t 0) v +
          r v*((1-ε)*derivWithin φ (Ico t 0) v)^2) /
            derivWithin r (Ico t 0) v) (Ico t 0) v) :
    ∀ h ∈ Icc 0 δ,
      derivWithin (derivWithin (fun s => r (t+s)) (Icc 0 δ)) (Icc 0 δ) h =
        derivWithin (fun s => Real.log ((ω (t+s))^2)) (Icc 0 δ) h *
          derivWithin (fun s => r (t+s)) (Icc 0 δ) h -
            r (t+h)*(derivWithin (fun s => (1-ε)*φ (t+s)) (Icc 0 δ) h)^2 := by
  have hm : MapsTo (fun h => t+h) (Icc 0 δ) (Ico t 0) := by
    intro h hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hdr := nonCollapsingData_sourceConeDerivatives hδ htδ
    (hr.of_le (by norm_num) : ContDiffOn ℝ 1 r (Ico t 0))
  have hdφ := nonCollapsingData_sourceConeDerivatives hδ htδ hφ
  have hddr := nonCollapsingData_sourceConeDerivatives hδ htδ hr
  intro h hh
  have H := (hODE (t+h) (hm hh)).comp h
    ((hasDerivWithinAt_id h (Icc 0 δ)).const_add t) hm
  have H' := H.derivWithin (uniqueDiffOn_Icc hδ h hh)
  simp only [mul_one] at H'
  have HE := (eq_div_iff (hrv (t+h) (hm hh)).ne').mp H'
  change derivWithin (fun s => Real.log ((ω (t+s))^2)) (Icc 0 δ) h *
    derivWithin r (Ico t 0) (t+h) = _ at HE
  rw [derivWithin_const_mul_field]
  have hr1 := hdr h hh
  have hφ1 := hdφ h hh
  have hr2 := hddr h hh
  simp only [iteratedDerivWithin_one] at hr1 hφ1
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at hr2
  rw [hr1,hφ1,hr2]
  linarith

end CriticalCollapse.NonColl
