module

public import CriticalCollapse.Proofs.Eps290.RaychaudhuriChange
public import CriticalCollapse.Proofs.GtCore148.GoursatEdges

set_option autoImplicit false

@[expose] public section

namespace CriticalCollapse.NonColl
open Set Eps290
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1, L.2305, L.2313 and L.2326): pull the prescribed Ray equation
through a regular outgoing reparametrization. The lapse transformation
uses the derivative of the outgoing chart. -/
theorem nonCollapsingDataDefinition_pullbackConeRay
    {S T : Set ℝ} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {ε : ℝ} {r φ G k : ℝ → ℝ}
    (cr : ContDiffOn ℝ 2 r T) (cφ : ContDiffOn ℝ 1 φ T)
    (ck : ContDiffOn ℝ 2 k S) (hmap : MapsTo k S T)
    (hr : ∀ x ∈ T, 0 < derivWithin r T x)
    (hJ : ∀ v ∈ S, 0 < derivWithin k S v)
    (hp : ∀ x ∈ T, 0 < G x)
    (hRay : ∀ x ∈ T, HasDerivWithinAt (fun x => Real.log (G x))
      (raychaudhuriCoefficient T ε r φ x) T x) :
    ∀ v ∈ S, HasDerivWithinAt
      (fun v => Real.log (derivWithin k S v * G (k v)))
      (raychaudhuriCoefficient S ε (r ∘ k) (φ ∘ k) v) S v := by
  intro v hv
  let J := derivWithin k S
  have cJ : ContDiffOn ℝ 1 J S := ck.derivWithin hS (by norm_num)
  have hLogJ := ((cJ.differentiableOn (by norm_num) v hv).hasDerivWithinAt).log (hJ v hv).ne'
  have hLogG := (hRay (k v) (hmap hv)).comp v
    (ck.differentiableOn (by norm_num) v hv).hasDerivWithinAt hmap
  have hEq (x : ℝ) (hx : x ∈ S) :
      Real.log (J x * G (k x)) = Real.log (J x) + Real.log (G (k x)) :=
    Real.log_mul (hJ x hx).ne' (hp (k x) (hmap hx)).ne'
  have hsum := (hLogJ.add hLogG).congr_of_mem hEq hv
  rw [raychaudhuriCoefficient_change hS hT ε cr cφ ck hmap
    (fun x hx => (hr _ (hmap hx)).ne') (fun x hx => (hJ x hx).ne') v hv]
  simpa only [J, Function.comp_apply, mul_comm] using hsum

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1, L.2313): express the prescribed lapse equation as the
Ray constraint used by the Goursat and mixed-data continuations. -/
theorem nonCollapsingDataDefinition_edgeRay_of_logDerivative
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {ε : ℝ} {r φ G : ℝ → ℝ}
    (hr : ∀ v ∈ I, derivWithin r I v ≠ 0)
    (hRay : ∀ v ∈ I, HasDerivWithinAt (fun v => Real.log (G v))
      (raychaudhuriCoefficient I ε r φ v) I v) :
    ∀ v ∈ I, GtCore148.edgeRay I (fun v => (r v,Real.log (G v),(1-ε)*φ v)) v = 0 := by
  intro v hv
  unfold GtCore148.edgeRay
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,
    (hRay v hv).derivWithin (hI v hv),derivWithin_const_mul_field]
  unfold raychaudhuriCoefficient
  rw [div_mul_cancel₀ _ (hr v hv)]
  ring

end CriticalCollapse.NonColl
