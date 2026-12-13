module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set DoubleNull

/-- Graph node O2-D2 (RR-O2 §8.3(i)): restricting to a
closed matching-side domain with unique derivatives preserves the
second Bondi derivative at its edge. -/
theorem o2D2_secondRadial_restrict {E S : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hE : UniqueDiffOn ℝ E) (hS : UniqueDiffOn ℝ S) (hSE : S ⊆ E)
    (hr : ContDiffOn ℝ 2 r E) (hφ : ContDiffOn ℝ 2 φ E)
    (hrv : ∀ p ∈ E, partialV E r p ≠ 0) :
    EqOn (bondiRadial S r (bondiRadial S r φ)) (bondiRadial E r (bondiRadial E r φ)) S := by
  have hr₁ : ContDiffOn ℝ 1 r E := hr.of_le (by norm_num)
  have hRad : ContDiffOn ℝ 1 (bondiRadial E r φ) E :=
    (contDiffOn_partialV (n := 1) hφ hE).div (contDiffOn_partialV (n := 1) hr hE) hrv
  have restrict {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F E) :
      EqOn (bondiRadial S r F) (bondiRadial E r F) S := by
    intro q hq
    unfold bondiRadial
    rw [Model2.partialV_subset hSE hS hq (hF.differentiableOn one_ne_zero q (hSE hq)),
      Model2.partialV_subset hSE hS hq (hr₁.differentiableOn one_ne_zero q (hSE hq))]
  have hFagree := restrict (hφ.of_le (by norm_num))
  intro q hq
  calc
    _ = bondiRadial S r (bondiRadial E r φ) q := by
      change partialV S (bondiRadial S r φ) q / _ = partialV S (bondiRadial E r φ) q / _
      rw [partialV_congr hFagree hq]
    _ = _ := restrict hRad hq

/-- Graph node O2-D2 (RR-O2 §8.2–8.3(i)): the second Bondi
derivative agrees under a null reparametrisation, including on a
closed target subset such as the common-chart matching strip. -/
theorem o2D2_secondRadial_reparam {u ui v vi : ℝ → ℝ} {I I' J J' : Set ℝ}
    {D E S : Set (ℝ × ℝ)} {r φ R Φ : ℝ × ℝ → ℝ}
    (rep : IsNullReparam 2 u ui v vi I I' J J' D E)
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSE : S ⊆ E)
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hR : ContDiffOn ℝ 2 R E) (hΦ : ContDiffOn ℝ 2 Φ E)
    (hRe : ∀ p ∈ D, R (u p.1, v p.2) = r p)
    (hΦe : ∀ p ∈ D, Φ (u p.1, v p.2) = φ p)
    (hrv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpS : (u p.1, v p.2) ∈ S) :
    bondiRadial S R (bondiRadial S R Φ) (u p.1, v p.2) =
      bondiRadial D r (bondiRadial D r φ) p := by
  let jac := fun q : ℝ × ℝ => derivWithin vi J' (v q.2)
  have hJ (q : ℝ × ℝ) (hq : q ∈ D) : jac q ≠ 0 :=
    (rep.hg.symm.derivWithin_pos (by norm_num) (rep.hg.mapsTo (rep.sub hq).2)).ne'
  have hRv (q : ℝ × ℝ) (hq : q ∈ D) :
      partialV E R (u q.1, v q.2) = jac q * partialV D r q :=
    (partials_r_of_reparam rep le_rfl hD (hr.of_le (by norm_num)) hRe hq).2
  have hRE (w : ℝ × ℝ) (hw : w ∈ E) : partialV E R w ≠ 0 := by
    obtain ⟨hq, heq, _, _⟩ := rep.mem hw
    rw [← heq, hRv _ hq]
    exact mul_ne_zero (hJ _ hq) (hrv _ hq)
  have hRadial {f F : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D)
      (hEq : ∀ q ∈ D, F (u q.1, v q.2) = f q) (q : ℝ × ℝ) (hq : q ∈ D) :
      bondiRadial E R F (u q.1, v q.2) = bondiRadial D r f q := by
    have hFv := (partials_r_of_reparam rep le_rfl hD hf hEq hq).2
    unfold bondiRadial
    rw [hRv q hq, hFv, mul_div_mul_left _ _ (hJ q hq)]
  have hE := rep.uniqueDiffOn_image (by norm_num) hD
  have hRadD : ContDiffOn ℝ 1 (bondiRadial D r φ) D :=
    (contDiffOn_partialV (n := 1) hφ hD).div (contDiffOn_partialV (n := 1) hr hD) hrv
  have horig := hRadial hRadD (hRadial (hφ.of_le (by norm_num)) hΦe) p hp
  exact (o2D2_secondRadial_restrict hE hS hSE hR hΦ hRE hpS).trans horig

end CriticalCollapse.O2Chain
