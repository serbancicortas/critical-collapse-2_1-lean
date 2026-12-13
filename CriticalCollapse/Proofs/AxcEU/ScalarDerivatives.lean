module

public import CriticalCollapse.Proofs.AxcEU.TransportFull

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Scalar cross-transport source for P_y=-Q_x, CTMAIN-ORDER §B.4
step 7 L.338. This is the source W-phi written in quadrant coordinates. -/
noncomputable def scalarCrossSource (η : ℝ) (r P Q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (radiusB η r z * Q z - radiusA η r z * P z) / (2 * r z)

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
vertical scalar transport kernels are absolutely integrable on every full
edge because the positive radius has a linear lower bound. -/
theorem vertical_kernel_integrable {η a b : ℝ} (R : Radius η a b (1 / 50))
    {Q : ℝ × ℝ → ℝ} (hQ : ContinuousOn Q (quadrant η))
    {x : ℝ} (hx : x ∈ Icc 0 η) :
    IntervalIntegrable (fun t => radiusB η R.r (x, t) * Q (x, t) /
      (2 * Real.sqrt (R.r (x, t)))) volume 0 η := by
  have hm : MapsTo (fun t : ℝ => (x, t)) (Icc 0 η) (quadrant η) := fun _ ht => ⟨hx, ht⟩
  have ha := R.a_pos
  apply AxcGeo2.sqrt_kernel_integrable R.eta_pos.le (by positivity : 0 < a / 2)
    (R.regular.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm)
    ((R.continuous_B.mul hQ).comp (continuous_const.prodMk continuous_id).continuousOn hm)
  intro t ht
  have hh := (R.linear_bounds hx ht).1
  have hb := mul_nonneg R.b_pos.le hx.1
  change a / 2 * t ≤ R.r (x, t)
  nlinarith [R.a_pos, ht.1]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
the symmetric horizontal scalar transport kernel is absolutely integrable. -/
theorem horizontal_kernel_integrable {η a b : ℝ} (R : Radius η a b (1 / 50))
    {P : ℝ × ℝ → ℝ} (hP : ContinuousOn P (quadrant η))
    {y : ℝ} (hy : y ∈ Icc 0 η) :
    IntervalIntegrable (fun t => radiusA η R.r (t, y) * P (t, y) /
      (2 * Real.sqrt (R.r (t, y)))) volume 0 η := by
  have hm : MapsTo (fun t : ℝ => (t, y)) (Icc 0 η) (quadrant η) := fun _ ht => ⟨ht, hy⟩
  have hb := R.b_pos
  apply AxcGeo2.sqrt_kernel_integrable R.eta_pos.le (by positivity : 0 < b / 2)
    (R.regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    ((R.continuous_A.mul hP).comp (continuous_id.prodMk continuous_const).continuousOn hm)
  intro t ht
  have hh := (R.linear_bounds ht hy).1
  have ha := mul_nonneg R.a_pos.le hy.1
  change b / 2 * t ≤ R.r (t, y)
  nlinarith [R.b_pos, ht.1]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
differentiating T-P gives P_y=(BQ-AP)/(2r) at every punctured point,
including the outer and characteristic edges. -/
theorem ifSystem_P_derivative {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) (z : Domain η) :
    let P := cornerExtension U.p (e.p₁ 0)
    let S := cornerExtension Q (e.q₂ 0)
    HasDerivWithinAt (fun y => P (z.1.1, y))
      (scalarCrossSource η (reconstructedR e U) P S z.1) (Icc 0 η) z.1.2 := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  let P := cornerExtension U.p (e.p₁ 0)
  let S := cornerExtension Q (e.q₂ 0)
  have hcts := gtAxcExistence_cornerContinuous he hη hηe U hU hgeo Q h hc
  have hm : MapsTo (fun t : ℝ => (z.1.1, t)) (Icc 0 η) (quadrant η) := fun _ ht => ⟨z.2.1.1, ht⟩
  exact sqrt_transport_hasDerivWithinAt (F := fun y => P (z.1.1, y))
    (r := fun y => R.r (z.1.1, y)) (N := fun y => radiusB η R.r (z.1.1, y) * S (z.1.1, y))
    (c := Real.sqrt (e.r₁ z.1.1) * e.p₁ z.1.1) hη.le z.2.1.2 (R.pos z.2.1 z.2.2)
    (R.hasDerivWithinAt_y z.2.1.1 z.2.1.2)
    (((R.continuous_B.mul hcts.2).comp (continuous_const.prodMk continuous_id).continuousOn hm) _ z.2.1.2)
    (vertical_kernel_integrable R hcts.2 z.2.1.1)
    (fun t ht => ifSystem_transportP_full he hη hηe U Q h (z := (z.1.1, t)) ⟨z.2.1.1, ht⟩)

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
differentiating T-Q gives Q_x=-P_y in the same closed-domain convention. -/
theorem ifSystem_Q_derivative {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) (z : Domain η) :
    let P := cornerExtension U.p (e.p₁ 0)
    let S := cornerExtension Q (e.q₂ 0)
    HasDerivWithinAt (fun x => S (x, z.1.2))
      (-scalarCrossSource η (reconstructedR e U) P S z.1) (Icc 0 η) z.1.1 := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  let P := cornerExtension U.p (e.p₁ 0)
  let S := cornerExtension Q (e.q₂ 0)
  have hcts := gtAxcExistence_cornerContinuous he hη hηe U hU hgeo Q h hc
  have hm : MapsTo (fun t : ℝ => (t, z.1.2)) (Icc 0 η) (quadrant η) := fun _ ht => ⟨ht, z.2.1.2⟩
  have hh := sqrt_transport_hasDerivWithinAt (F := fun x => S (x, z.1.2))
    (r := fun x => R.r (x, z.1.2)) (N := fun x => radiusA η R.r (x, z.1.2) * P (x, z.1.2))
    (c := Real.sqrt (e.r₂ z.1.2) * e.q₂ z.1.2) hη.le z.2.1.1 (R.pos z.2.1 z.2.2)
    (R.hasDerivWithinAt_x z.2.1.1 z.2.1.2)
    (((R.continuous_A.mul hcts.1).comp (continuous_id.prodMk continuous_const).continuousOn hm) _ z.2.1.1)
    (horizontal_kernel_integrable R hcts.1 z.2.1.2)
    (fun t ht => ifSystem_transportQ_full he hη hηe U Q h (z := (t, z.1.2)) ⟨ht, z.2.1.2⟩)
  exact hh.congr_deriv (by dsimp [scalarCrossSource, R, P, S, reconstructedRadius]; ring)

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338-L.339):
the scalar cross source is continuous everywhere off c after the
compatible corner extensions. -/
theorem ifSystem_crossSource_continuous {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    ContinuousOn (scalarCrossSource η (reconstructedR e U)
      (cornerExtension U.p (e.p₁ 0)) (cornerExtension Q (e.q₂ 0))) (quadrant η \ {(0, 0)}) := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  have hcts := gtAxcExistence_cornerContinuous he hη hηe U hU hgeo Q h hc
  exact (((R.continuous_B.mono sdiff_subset).mul (hcts.2.mono sdiff_subset)).sub
    ((R.continuous_A.mono sdiff_subset).mul (hcts.1.mono sdiff_subset))).div
      (continuousOn_const.mul (R.regular.continuousOn.mono sdiff_subset))
      (fun z hz => (mul_pos (by norm_num) (R.pos hz.1 hz.2)).ne')

end CriticalCollapse.AxcEU
