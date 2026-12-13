module

public import CriticalCollapse.Proofs.Gt18p.UniformGeometry

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
the exact outgoing reconstruction of the time derivative of the radius difference.
The centre value vanishes by GT-04, and mixed partials commute on the closed triangle. -/
theorem gt18p_radiusTime_integral {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    {u v : ℝ} (hp : (u, v) ∈ CentreExt.centreTriangle 0 d) :
    partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v) =
      ∫ y in u..v,
        (partialV (CentreExt.centreTriangle 0 d)
          (partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) (u, y) +
        partialU (CentreExt.centreTriangle 0 d)
          (partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) (u, y)) := by
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have ht : ContDiffOn ℝ 1 (partialT D (delta r₁ r₂)) D :=
    (contDiffOn_partialU (n := 1) hr H.left.2.1).add
      (contDiffOn_partialV (n := 1) hr H.left.2.1)
  have hm : MapsTo (fun y => (u, y)) (Icc u v) D :=
    fun y hy => ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩
  have hz : partialT D (delta r₁ r₂) (u, u) = 0 := by
    have hdiag : (u, u) ∈ D := ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩
    have h1 := (BPIds2.gt04_centre_firstOrder H.regular_left hdiag).1
    have h2 := (BPIds2.gt04_centre_firstOrder H.regular_right hdiag).1
    have hU := partialU_sub (H.left.2.1 (u, u) hdiag)
      (H.regular_left.radiusRegular.differentiableOn (by norm_num) (u, u) hdiag)
      (H.regular_right.radiusRegular.differentiableOn (by norm_num) (u, u) hdiag)
    have hV := partialV_sub (H.left.2.1 (u, u) hdiag)
      (H.regular_left.radiusRegular.differentiableOn (by norm_num) (u, u) hdiag)
      (H.regular_right.radiusRegular.differentiableOn (by norm_num) (u, u) hdiag)
    change partialU D (fun q => r₁ q - r₂ q) (u, u) +
      partialV D (fun q => r₁ q - r₂ q) (u, u) = 0
    rw [hU, hV]
    linarith
  have hi := integral_partialV hp.2.1 H.left.2.1 ht hm
  rw [hz, sub_zero] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hp.2.1] at hy
  have hyD := hm hy
  change partialV D (partialT D (delta r₁ r₂)) (u, y) = _
  rw [partialT_def, partialV_add (H.left.2.1 (u, y) hyD)
    (differentiableWithinAt_partialU hr H.left.2.1 hyD)
    (differentiableWithinAt_partialV hr H.left.2.1 hyD),
    ← partialU_partialV_comm hr H.left.2.1 hyD
      (CentreExt.mem_closure_interior_centreTriangle hd hyD)]
  ring

/-- Graph node GT-18p#source-L2-gronwall-closure: the reconstructed radius forcing uses only the outgoing lapse
and scalar differences. Every coefficient is an actual solution coefficient. -/
theorem gt18p_radiusTime_forcing {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    {p : ℝ × ℝ} (hp : p ∈ CentreExt.centreTriangle 0 d) :
    partialV (CentreExt.centreTriangle 0 d)
      (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) p =
      partialV (CentreExt.centreTriangle 0 d) (fun q => Real.log (Ω₁ q)) p *
        partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p +
      partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p *
        partialV (CentreExt.centreTriangle 0 d) r₂ p -
      delta r₁ r₂ p * partialV (CentreExt.centreTriangle 0 d) φ₁ p ^ 2 -
      r₂ p * (partialV (CentreExt.centreTriangle 0 d) φ₁ p +
        partialV (CentreExt.centreTriangle 0 d) φ₂ p) *
        partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p +
      (Λ / 2) * (Ω₁ p * delta r₁ r₂ p + r₂ p * delta Ω₁ Ω₂ p) := by
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  rw [partialT_def, partialV_add (H.left.2.1 p hp)
    (differentiableWithinAt_partialU hr H.left.2.1 hp)
    (differentiableWithinAt_partialV hr H.left.2.1 hp),
    ← partialU_partialV_comm hr H.left.2.1 hp
      (CentreExt.mem_closure_interior_centreTriangle hd hp),
    gt18p_radius_difference H.left H.right hp, gt18p_ray_difference H.left H.right hp]
  ring

end CriticalCollapse.Gt18Fix.Analysis
