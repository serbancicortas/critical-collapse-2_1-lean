module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicPrimitive
public import CriticalCollapse.Proofs.O2Chain.J2Boundary

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- RR-O2 §2, L.76--80, source summand J1. This is the printed expression
after the exact substitution gamma_C xi = gamma; cE is the matching-curve
parameter for both solutions. -/
noncomputable def printedJ1 (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (cE Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  |Λ| / 2 * (Model2.renormLapse D Ω2 r p * (r p - |p.1| / 2) -
    Model2.renormLapse D Ω2 r (p.1, vCurve cE Λ p.1) *
      (r (p.1, vCurve cE Λ p.1) - |p.1| / 2))

/-- RR-O2 §2, L.80, J3 source density. The lapse-radius product
gamma d_v r equals Omega^2 whenever d_v r is nonzero. -/
noncomputable def printedSourceDensity (D : Set (ℝ × ℝ))
    (Ω2 φ : ℝ × ℝ → ℝ) (Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Λ / 2) * Ω2 p - partialU D φ p * partialV D φ p

/-- RR-O2 §2, L.80, source summand J3, integrated from the perturbed
matching curve at fixed u. -/
noncomputable def printedJ3 (D : Set (ℝ × ℝ)) (Ω2 φ : ℝ × ℝ → ℝ)
    (cE Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in (vCurve cE Λ p.1)..p.2, printedSourceDensity D Ω2 φ Λ (p.1, t)

/-- RR-O2 §2, L.76--80: the printed I-prime is precisely J1 + J2 + J3.
For the background cSharp=c; for the perturbed solution cSharp=cE. -/
noncomputable def printedIPrime (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (cSharp cE Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  printedJ1 D Ω2 r cE Λ p + boundaryJ2 D Ω2 r cSharp cE Λ p.1 +
    printedJ3 D Ω2 φ cE Λ p

/-- RR-O2 §2, L.83: J(u',v) is the integral of the printed I-prime
from u' to u_Ceps(v), for each of the two solutions. -/
noncomputable def printedJ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (cSharp cE Λ a v : ℝ) : ℝ :=
  ∫ s in a..uCurve cE Λ v, printedIPrime D Ω2 r φ cSharp cE Λ (s, v)

/-- Graph node O2-MJ (RR-O2 §2, J3): the source density is the printed
lapse-radius/scalar expression on a genuine solution with nonzero d_v r. -/
theorem o2Mj_printedDensity_eq {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {Λ : ℝ} {p : ℝ × ℝ}
    (hrv : partialV D r p ≠ 0) :
    printedSourceDensity D Ω2 φ Λ p =
      (Λ / 2) * Model2.renormLapse D Ω2 r p * partialV D r p -
        partialU D φ p * partialV D φ p := by
  unfold printedSourceDensity Model2.renormLapse
  rw [mul_assoc, div_mul_cancel₀ _ hrv]

/-- Graph node O2-MJ (RR-O2 §4.1): actual J1 is continuous along each
compact characteristic u interval, including its two matching endpoints. -/
theorem o2Mj_printedJ1_continuous
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {cE Λ a v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hcE : 0 < cE ^ 2) (hΛ : Λ < 0) (hv : v < 0)
    (hsub : characteristicRegion cE Λ a v ⊆ D)
    (hrv : ∀ p ∈ characteristicRegion cE Λ a v, partialV D r p ≠ 0) :
    ContinuousOn (fun s => printedJ1 D Ω2 r cE Λ (s, v)) (Icc a (uCurve cE Λ v)) := by
  let R := characteristicRegion cE Λ a v
  have hb : uCurve cE Λ v < 0 := by
    rw [Riid288.uCurve_eq hcE hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos cE hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hvc : ContinuousOn (vCurve cE Λ) (Icc a (uCurve cE Λ v)) := by
    unfold vCurve
    exact ((continuousOn_id.abs.rpow_const
      (fun s hs => Or.inl (abs_ne_zero.mpr (hs.2.trans_lt hb).ne))).const_mul _).neg
  have hmap (s : ℝ) (hs : s ∈ Icc a (uCurve cE Λ v)) :
      (s, v) ∈ R ∧ (s, vCurve cE Λ s) ∈ R := by
    have hcv := (o2Mj_curveOrder hcE hΛ (hs.2.trans_lt hb) hv).mpr hs.2
    exact ⟨⟨hs.1, hs.2, hcv, le_rfl⟩, ⟨hs.1, hs.2, le_rfl, hcv⟩⟩
  have hr : ContinuousOn r R := hSol.2.2.2.1.continuousOn.mono hsub
  have hg : ContinuousOn (Model2.renormLapse D Ω2 r) R :=
    (hSol.2.2.1.continuousOn.mono hsub).div
      ((contDiffOn_partialV (n := 1) (hSol.2.2.2.1.of_le (by norm_num))
        hSol.2.1).continuousOn.mono hsub) hrv
  have hline : ContinuousOn (fun s : ℝ => (s, v)) (Icc a (uCurve cE Λ v)) := by fun_prop
  have hcurve : ContinuousOn (fun s => (s, vCurve cE Λ s)) (Icc a (uCurve cE Λ v)) :=
    continuousOn_id.prodMk hvc
  have hgv := hg.comp hline (fun s hs => (hmap s hs).1)
  have hgc := hg.comp hcurve (fun s hs => (hmap s hs).2)
  have hrv' := hr.comp hline (fun s hs => (hmap s hs).1)
  have hrc := hr.comp hcurve (fun s hs => (hmap s hs).2)
  exact ((hgv.mul (hrv'.sub (continuousOn_id.abs.div_const 2))).sub
    (hgc.mul (hrc.sub (continuousOn_id.abs.div_const 2)))).const_mul _

/-- Graph node O2-MJ (RR-O2 §2 and §4.3): source density continuity
follows directly from C2 solution regularity with within-domain derivatives. -/
theorem o2Mj_printedDensity_continuous
    {D R : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hsub : R ⊆ D) :
    ContinuousOn (printedSourceDensity D Ω2 φ Λ) R :=
  ((hSol.2.2.1.continuousOn.mono hsub).const_mul _).sub
    (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub).mul
      ((contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub))

/-- Graph node O2-MJ (RR-O2 §2, J1--J3): all three actual summands
are integrable along the characteristic u interval. -/
theorem o2Mj_printedIntegrable
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {cSharp cE Λ a v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hcE : 0 < cE ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve cE Λ a ≤ v)
    (hsub : characteristicRegion cE Λ a v ⊆ D)
    (hrv : ∀ p ∈ characteristicRegion cE Λ a v, partialV D r p ≠ 0) :
    IntervalIntegrable (fun s => printedJ1 D Ω2 r cE Λ (s, v)) volume a (uCurve cE Λ v) ∧
    IntervalIntegrable (boundaryJ2 D Ω2 r cSharp cE Λ) volume a (uCurve cE Λ v) ∧
    IntervalIntegrable (fun s => printedJ3 D Ω2 φ cE Λ (s, v)) volume a (uCurve cE Λ v) := by
  have hab := (o2Mj_curveOrder hcE hΛ ha hv).mp hstart
  have hb : uCurve cE Λ v < 0 := by
    rw [Riid288.uCurve_eq hcE hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos cE hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hcurve (s : ℝ) (hs : s ∈ Icc a (uCurve cE Λ v)) :
      (s, vCurve cE Λ s) ∈ characteristicRegion cE Λ a v :=
    ⟨hs.1, hs.2, le_rfl, (o2Mj_curveOrder hcE hΛ (hs.2.trans_lt hb) hv).mpr hs.2⟩
  exact ⟨(o2Mj_printedJ1_continuous hSol hcE hΛ hv hsub hrv).intervalIntegrable_of_Icc hab,
    (o2J2_boundaryContinuous hSol hΛ hcE hb (fun s hs => hsub (hcurve s hs))
      (fun s hs => hrv _ (hcurve s hs))).intervalIntegrable_of_Icc hab,
    (o2Mj_characteristicPrimitive hcE hΛ ha hv hstart _
      (o2Mj_printedDensity_continuous hSol hsub)).1⟩

/-- Graph node O2-MJ (RR-O2 §2, L.76--83): exact decomposition of
the actual printed J integral. Integrability is derived from the solution. -/
theorem o2Mj_printedJ_decomposition
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {cSharp cE Λ a v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hcE : 0 < cE ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve cE Λ a ≤ v)
    (hsub : characteristicRegion cE Λ a v ⊆ D)
    (hrv : ∀ p ∈ characteristicRegion cE Λ a v, partialV D r p ≠ 0) :
    printedJ D Ω2 r φ cSharp cE Λ a v =
      (∫ s in a..uCurve cE Λ v, printedJ1 D Ω2 r cE Λ (s, v)) +
      (∫ s in a..uCurve cE Λ v, boundaryJ2 D Ω2 r cSharp cE Λ s) +
      (∫ s in a..uCurve cE Λ v, printedJ3 D Ω2 φ cE Λ (s, v)) := by
  obtain ⟨h1, h2, h3⟩ := o2Mj_printedIntegrable (cSharp := cSharp) hSol hcE hΛ ha hv hstart hsub hrv
  unfold printedJ printedIPrime
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]

/-- Graph node O2-MJ (RR-O2 §4.1--4.4): the actual printed J difference
is bounded by the two single-source absolute integrals and the double
absolute J3 source integral already controlled by the energy argument.
The two solutions may have different fixed derivative domains. -/
theorem o2Mj_printedJ_triangle
    {D De : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ} {c cE Λ a v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ω2e re φe)
    (hcE : 0 < cE ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve cE Λ a ≤ v)
    (hsub : characteristicRegion cE Λ a v ⊆ D)
    (hsube : characteristicRegion cE Λ a v ⊆ De)
    (hrv : ∀ p ∈ characteristicRegion cE Λ a v, partialV D r p ≠ 0)
    (hrve : ∀ p ∈ characteristicRegion cE Λ a v, partialV De re p ≠ 0) :
    |printedJ De Ω2e re φe cE cE Λ a v - printedJ D Ω2 r φ c cE Λ a v| ≤
      (∫ s in a..uCurve cE Λ v,
        |printedJ1 De Ω2e re cE Λ (s, v) - printedJ1 D Ω2 r cE Λ (s, v)|) +
      (∫ s in a..uCurve cE Λ v,
        |boundaryJ2 De Ω2e re cE cE Λ s - boundaryJ2 D Ω2 r c cE Λ s|) +
      (∫ s in Icc a (uCurve cE Λ v), ∫ t in Icc (vCurve cE Λ s) v,
        |printedSourceDensity De Ω2e φe Λ (s, t) - printedSourceDensity D Ω2 φ Λ (s, t)|) := by
  have hab := (o2Mj_curveOrder hcE hΛ ha hv).mp hstart
  have hb : uCurve cE Λ v < 0 := by
    rw [Riid288.uCurve_eq hcE hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos cE hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hdc := o2Mj_printedDensity_continuous hSol hsub
  have hdec := o2Mj_printedDensity_continuous hSole hsube
  obtain ⟨h1, h2, h3⟩ := o2Mj_printedIntegrable (cSharp := c) hSol hcE hΛ ha hv hstart hsub hrv
  obtain ⟨he1, he2, he3⟩ := o2Mj_printedIntegrable (cSharp := cE) hSole hcE hΛ ha hv hstart hsube hrve
  have h3eq : (∫ s in a..uCurve cE Λ v,
      printedJ3 De Ω2e φe cE Λ (s, v) - printedJ3 D Ω2 φ cE Λ (s, v)) =
      ∫ s in a..uCurve cE Λ v, ∫ t in (vCurve cE Λ s)..v,
        printedSourceDensity De Ω2e φe Λ (s, t) - printedSourceDensity D Ω2 φ Λ (s, t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hslice := (o2Mj_curveOrder hcE hΛ (hs.2.trans_lt hb) hv).mpr hs.2
    have hmap : MapsTo (fun t => (s, t)) (Icc (vCurve cE Λ s) v)
        (characteristicRegion cE Λ a v) := fun t ht => ⟨hs.1, hs.2, ht.1, ht.2⟩
    have hi := (hdc.comp (by fun_prop) hmap).intervalIntegrable_of_Icc (μ := volume) hslice
    have hie := (hdec.comp (by fun_prop) hmap).intervalIntegrable_of_Icc (μ := volume) hslice
    exact (intervalIntegral.integral_sub hie hi).symm
  have h3bound : |∫ s in a..uCurve cE Λ v,
      printedJ3 De Ω2e φe cE Λ (s, v) - printedJ3 D Ω2 φ cE Λ (s, v)| ≤
      ∫ s in Icc a (uCurve cE Λ v), ∫ t in Icc (vCurve cE Λ s) v,
        |printedSourceDensity De Ω2e φe Λ (s, t) - printedSourceDensity D Ω2 φ Λ (s, t)| := by
    rw [h3eq]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (o2Mj_characteristicPrimitive hcE hΛ ha hv hstart _ (hdec.sub hdc)).2
  rw [o2Mj_printedJ_decomposition hSole hcE hΛ ha hv hstart hsube hrve,
    o2Mj_printedJ_decomposition hSol hcE hΛ ha hv hstart hsub hrv]
  have heq :
      ((∫ s in a..uCurve cE Λ v, printedJ1 De Ω2e re cE Λ (s, v)) +
        (∫ s in a..uCurve cE Λ v, boundaryJ2 De Ω2e re cE cE Λ s) +
        (∫ s in a..uCurve cE Λ v, printedJ3 De Ω2e φe cE Λ (s, v))) -
      ((∫ s in a..uCurve cE Λ v, printedJ1 D Ω2 r cE Λ (s, v)) +
        (∫ s in a..uCurve cE Λ v, boundaryJ2 D Ω2 r c cE Λ s) +
        (∫ s in a..uCurve cE Λ v, printedJ3 D Ω2 φ cE Λ (s, v))) =
      (∫ s in a..uCurve cE Λ v, printedJ1 De Ω2e re cE Λ (s, v) - printedJ1 D Ω2 r cE Λ (s, v)) +
      (∫ s in a..uCurve cE Λ v, boundaryJ2 De Ω2e re cE cE Λ s - boundaryJ2 D Ω2 r c cE Λ s) +
      (∫ s in a..uCurve cE Λ v, printedJ3 De Ω2e φe cE Λ (s, v) - printedJ3 D Ω2 φ cE Λ (s, v)) := by
    rw [intervalIntegral.integral_sub he1 h1, intervalIntegral.integral_sub he2 h2,
      intervalIntegral.integral_sub he3 h3]
    ring
  rw [heq]
  have tri (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
    (abs_add_le (x + y) z).trans (add_le_add (abs_add_le x y) le_rfl)
  exact (tri _ _ _).trans
    (add_le_add (add_le_add (intervalIntegral.abs_integral_le_integral_abs hab)
      (intervalIntegral.abs_integral_le_integral_abs hab)) h3bound)

end CriticalCollapse.O2Chain
