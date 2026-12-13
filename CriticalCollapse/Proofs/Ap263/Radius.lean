module

public import CriticalCollapse.Proofs.Ap263.Calculus

@[expose] public section
namespace CriticalCollapse.Ap263
open Set DoubleNull Geom Geom2

/-- Graph node GT-CONT-AP: the radius FTC identities
imply precisely the first two-dimensional Gronwall inequality. -/
theorem radiusIntegral {k : ℕ} {Λ M CZ : ℝ} {D S Z : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hSD : S ⊆ D) (hacc : D ⊆ closure (interior D)) (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ S \ Z, Ω p ≤ M)
    (hCZ : ∀ p ∈ S ∩ closure Z, |r p| + |partialU D r p| + |partialV D r p| ≤ CZ)
    {q : ℝ × ℝ} (hu : q.1 ≤ uZ Z q) (hv : xiZ Z q ≤ q.2)
    (heu : (uZ Z q,q.2) ∈ S ∩ closure Z) (hev : (q.1,xiZ Z q) ∈ S ∩ closure Z)
    (hru : ∀ t ∈ Icc q.1 (uZ Z q), (t,q.2) ∈ S)
    (hrv : ∀ t ∈ Icc (xiZ Z q) q.2, (q.1,t) ∈ S)
    (hnu : ∀ t ∈ Ioo q.1 (uZ Z q), (t,q.2) ∉ Z)
    (hnv : ∀ t ∈ Ioo (xiZ Z q) q.2, (q.1,t) ∉ Z) :
    let w := fun p => |r p| + |partialU D r p| + |partialV D r p|
    w q ≤ 3 * CZ + (1 + |Λ| * M / 2) * (∫ t in q.1..uZ Z q, w (t,q.2)) +
      (1 + |Λ| * M / 2) * ∫ t in xiZ Z q..q.2, w (q.1,t) := by
  intro w
  have hk := hs.1
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (by omega : 2 ≤ k+1))
  have cr := hr.continuousOn.mono hSD
  have cu := (contDiffOn_partialU (n := 1) hr hs.2.1).continuousOn.mono hSD
  have cv := (contDiffOn_partialV (n := 1) hr hs.2.1).continuousOn.mono hSD
  have cw : ContinuousOn w S := (cr.abs.add cu.abs).add cv.abs
  let c := |Λ| * M / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨b0,b1,b2⟩ := rayBounds hSD hs.2.1 hacc hr (cr.abs.const_mul c) cv.abs
    (fun p hp => radiusMixed_le hs (hSD hp.1) (hM p hp))
    (fun _ _ => le_rfl) hCZ hu hv heu hev hru hrv hnu hnv
  have cv0 := cv.abs.comp (show ContinuousOn (fun t : ℝ => (q.1,t)) (Icc (xiZ Z q) q.2) by fun_prop) hrv
  have cr0 := cr.abs.comp (show ContinuousOn (fun t : ℝ => (q.1,t)) (Icc (xiZ Z q) q.2) by fun_prop) hrv
  have cr1 := cr.abs.comp (show ContinuousOn (fun t : ℝ => (t,q.2)) (Icc q.1 (uZ Z q)) by fun_prop) hru
  have cw0 := cw.comp (show ContinuousOn (fun t : ℝ => (q.1,t)) (Icc (xiZ Z q) q.2) by fun_prop) hrv
  have cw1 := cw.comp (show ContinuousOn (fun t : ℝ => (t,q.2)) (Icc q.1 (uZ Z q)) by fun_prop) hru
  have iv : (∫ t in xiZ Z q..q.2, |partialV D r (q.1,t)| + c * |r (q.1,t)|) ≤
      (1+c) * ∫ t in xiZ Z q..q.2, w (q.1,t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hv
      ((cv0.add (cr0.const_mul c)).intervalIntegrable_of_Icc hv)
      ((cw0.const_mul (1+c)).intervalIntegrable_of_Icc hv)
    intro t ht
    dsimp [w]
    nlinarith [abs_nonneg (r (q.1,t)),abs_nonneg (partialU D r (q.1,t)),
      abs_nonneg (partialV D r (q.1,t)),
      mul_nonneg hc (abs_nonneg (partialU D r (q.1,t))),
      mul_nonneg hc (abs_nonneg (partialV D r (q.1,t)))]
  have iu : (∫ t in q.1..uZ Z q, c * |r (t,q.2)|) ≤
      (1+c) * ∫ t in q.1..uZ Z q, w (t,q.2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hu
      ((cr1.const_mul c).intervalIntegrable_of_Icc hu)
      ((cw1.const_mul (1+c)).intervalIntegrable_of_Icc hu)
    intro t ht
    dsimp [w]
    nlinarith [abs_nonneg (r (t,q.2)),abs_nonneg (partialU D r (t,q.2)),
      abs_nonneg (partialV D r (t,q.2)),
      mul_nonneg hc (abs_nonneg (partialU D r (t,q.2))),
      mul_nonneg hc (abs_nonneg (partialV D r (t,q.2)))]
  have ia : IntervalIntegrable (fun t => |partialV D r (q.1,t)|) MeasureTheory.volume (xiZ Z q) q.2 :=
    cv0.intervalIntegrable_of_Icc hv
  have ib : IntervalIntegrable (fun t => c * |r (q.1,t)|) MeasureTheory.volume (xiZ Z q) q.2 :=
    (cr0.const_mul c).intervalIntegrable_of_Icc hv
  rw [intervalIntegral.integral_add ia ib] at iv
  change |r q| + |partialU D r q| + |partialV D r q| ≤ _
  change |partialU D r q| ≤ CZ + ∫ t in xiZ Z q..q.2, c * |r (q.1,t)| at b1
  change |partialV D r q| ≤ CZ + ∫ t in q.1..uZ Z q, c * |r (t,q.2)| at b2
  change _ ≤ 3 * CZ + (1+c) * _ + (1+c) * _
  linarith

end CriticalCollapse.Ap263
