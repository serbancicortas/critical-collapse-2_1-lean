module

public import CriticalCollapse.Proofs.MgEndB.Radial

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set

/-- Radial analytic part of MG-HOLDER: all five
source clauses follow from B1, B1-ξ, B3 and the radial Ψ derivative bound.
This helper uses one-dimensional slice functions; it does not claim that
the actual Bondi-to-slice derivative identifications have been discharged. -/
theorem holder_radial_all {w X gb gam : ℝ → ℝ} {R K σ Λ A δ : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 R)) (hX : ContDiffOn ℝ 1 X (Icc 0 R))
    (hgb : ContDiffOn ℝ 1 gb (Icc 0 R))
    (hgb0 : gb 0 = 1) (hxi0 : w 0 - gb 0 * X 0 = 0)
    (hgeometry : ∀ t ∈ Ioc 0 R, 1 ≤ gb t ∧ 0 ≤ gam t ∧ gam t ≤ 2 / δ)
    (hH1 : ∀ t ∈ Ioc 0 R, |t * X t| ≤ A)
    (hwr : ∀ t ∈ Ioc 0 R, |derivWithin w (Icc 0 R) t| ≤ K * t ^ (-1 + σ / 2))
    (hB1 : ∀ t ∈ Ioc 0 R,
      gb t * derivWithin X (Icc 0 R) t = 2 * derivWithin w (Icc 0 R) t +
        (w t - gb t * X t) / t - (|Λ| * t * gam t) * X t)
    (hBxi : ∀ t ∈ Ioc 0 R,
      derivWithin (fun s => s * (w s - gb s * X s)) (Icc 0 R) t =
        -t * derivWithin w (Icc 0 R) t) :
    ∀ x ∈ Icc 0 R,
      |w x - w 0| ≤ (2 * K / σ) * x ^ (σ / 2) ∧
      |w x - gb x * X x| ≤ K * x ^ (σ / 2) ∧
      (0 < x → |derivWithin X (Icc 0 R) x| ≤
        3 * K * x ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      |X x - X 0| ≤ (6 * K / σ) * x ^ (σ / 2) + (2 * |Λ| * A / δ) * x ∧
      X 0 = w 0 := by
  have hwD : DifferentiableOn ℝ w (Ioo 0 R) :=
    (hw.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
  have hXD : DifferentiableOn ℝ X (Ioo 0 R) :=
    (hX.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
  let ξ : ℝ → ℝ := fun t => w t - gb t * X t
  have hξC : ContinuousOn ξ (Icc 0 R) := hw.continuousOn.sub
    (hgb.continuousOn.mul hX.continuousOn)
  have htξ : DifferentiableOn ℝ (fun t => t * ξ t) (Ioo 0 R) :=
    differentiableOn_id.mul (hwD.sub
      (((hgb.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self).mul hXD))
  have hξBound : ∀ x ∈ Icc 0 R, |ξ x| ≤ K * x ^ (σ / 2) := by
    intro x hx
    apply radial_holder_xi (by linarith : 0 < σ / 2) hK hx hxi0 hξC htξ
    intro t ht
    rw [hBxi t (Ioo_subset_Ioc_self ht),abs_mul,abs_neg,abs_of_pos ht.1]
    have hh := mul_le_mul_of_nonneg_left (hwr t (Ioo_subset_Ioc_self ht)) ht.1.le
    have hp : t * t ^ (-1 + σ / 2) = t ^ (σ / 2) := by
      calc t * t ^ (-1 + σ / 2) = t ^ (1 : ℝ) * t ^ (-1 + σ / 2) := by rw [Real.rpow_one]
        _ = t ^ (σ / 2) := by
          rw [← Real.rpow_add ht.1]
          congr 1
          ring
    calc t * |derivWithin w (Icc 0 R) t| ≤ t * (K * t ^ (-1 + σ / 2)) := hh
      _ = K * t ^ (σ / 2) := by rw [mul_left_comm,hp]
  have hXBound : ∀ t ∈ Ioc 0 R, |derivWithin X (Icc 0 R) t| ≤
      3 * K * t ^ (-1 + σ / 2) + 2 * |Λ| * A / δ := by
    intro t ht
    exact radial_X_derivative_bound ht.1 hδ (hgeometry t ht).1
      (hgeometry t ht).2.1 (hgeometry t ht).2.2 (hwr t ht)
      (hξBound t ⟨ht.1.le,ht.2⟩) (hH1 t ht) (hB1 t ht)
  intro x hx
  refine ⟨radial_holder_w hσ hx hw.continuousOn hwD
      (fun t ht => hwr t (Ioo_subset_Ioc_self ht)),hξBound x hx,?_,
    radial_holder_X hσ hx hX.continuousOn hXD
      (fun t ht => hXBound t (Ioo_subset_Ioc_self ht)),?_⟩
  · intro hpos
    exact hXBound x ⟨hpos,hx.2⟩
  · rw [hgb0,one_mul] at hxi0
    linarith only [hxi0]

end CriticalCollapse.MgEndB
