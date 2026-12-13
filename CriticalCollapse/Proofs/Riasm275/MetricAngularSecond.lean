module

public import CriticalCollapse.Proofs.Riasm275.MetricBoundedLimit
public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivideJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Paper L751 in Cartesian coordinates: rho times the differential
of the first angular coefficient, evaluated on W. -/
noncomputable def angularSecondCoefficient (p X Y Z W : Fin 3 → ℝ) : ℝ :=
  (Z 1*X 1+Z 2*X 2)*(W 1*Y 1+W 2*Y 2-radialProjection p W*radialProjection p Y)+
  (Z 1*Y 1+Z 2*Y 2)*(W 1*X 1+W 2*X 2-radialProjection p W*radialProjection p X)-
  2*(W 1*Z 1+W 2*Z 2-radialProjection p W*radialProjection p Z)*radialProjection p X*radialProjection p Y-
  2*radialProjection p Z*(W 1*X 1+W 2*X 2-radialProjection p W*radialProjection p X)*radialProjection p Y-
  2*radialProjection p Z*radialProjection p X*(W 1*Y 1+W 2*Y 2-radialProjection p W*radialProjection p Y)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
differential of the angular coefficient has its explicit radial scaling. -/
theorem angularCoefficient_hasFDeriv_off {p : Fin 3 → ℝ} (h0 : cartesianRadius p ≠ 0)
    (X Y Z : Fin 3 → ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun q => angularCoefficient q X Y Z) L p ∧
      ∀ W, L W = angularSecondCoefficient p X Y Z W/cartesianRadius p := by
  have hX := radialProjection_hasFDeriv h0 X
  have hY := radialProjection_hasFDeriv h0 Y
  have hZ := radialProjection_hasFDeriv h0 Z
  have H := ((hY.const_mul (Z 1*X 1+Z 2*X 2)).add
    (hX.const_mul (Z 1*Y 1+Z 2*Y 2))).sub (((hZ.mul hX).mul hY).const_mul 2)
  have H' := H.congr_of_eventuallyEq (f₁ := fun q => angularCoefficient q X Y Z)
    (Filter.Eventually.of_forall (fun q => by
      simp only [angularCoefficient,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
      ring))
  refine ⟨_,H',?_⟩
  intro W
  simp [angularSecondCoefficient,cartesianRadialCovector,radialProjection,div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
second angular coefficient is uniformly bounded for coordinate vectors. -/
theorem angularSecondCoefficient_basis_bound (p : Fin 3 → ℝ) (i j l k : Fin 3) :
    |angularSecondCoefficient p (Pi.single i 1) (Pi.single j 1)
      (Pi.single l 1) (Pi.single k 1)| ≤ 16 := by
  let n := fun a : Fin 3 => radialProjection p (Pi.single a 1)
  let d := fun a b : Fin 3 => (Pi.single a 1 : Fin 3 → ℝ) 1*(Pi.single b 1 : Fin 3 → ℝ) 1+
    (Pi.single a 1 : Fin 3 → ℝ) 2*(Pi.single b 1 : Fin 3 → ℝ) 2
  have hn (a : Fin 3) : |n a| ≤ 1 := radialProjection_basis_bound p a
  have hd (a b : Fin 3) : |d a b| ≤ 1 := spatialDot_basis_bound a b
  have he (a b : Fin 3) : |d a b-n a*n b| ≤ 2 := by
    have H : |n a*n b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hn a) (hn b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_sub _ _).trans (by linarith [hd a b])
  have h1 : |d l i*(d k j-n k*n j)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (hd l i) (he k j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : |d l j*(d k i-n k*n i)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (hd l j) (he k i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : |2*(d k l-n k*n l)*n i*n j| ≤ 4 := by
    calc
      _ = 2*|d k l-n k*n l| * |n i| * |n j| := by simp only [abs_mul]; norm_num
      _ ≤ 2*2*1*1 := by gcongr <;> first | exact he _ _ | exact hn _
      _ = _ := by norm_num
  have h4 : |2*n l*(d k i-n k*n i)*n j| ≤ 4 := by
    calc
      _ = 2*|n l| * |d k i-n k*n i| * |n j| := by simp only [abs_mul]; norm_num
      _ ≤ 2*1*2*1 := by gcongr <;> first | exact he _ _ | exact hn _
      _ = _ := by norm_num
  have h5 : |2*n l*n i*(d k j-n k*n j)| ≤ 4 := by
    calc
      _ = 2*|n l| * |n i| * |d k j-n k*n j| := by simp only [abs_mul]; norm_num
      _ ≤ 2*1*1*2 := by gcongr <;> first | exact he _ _ | exact hn _
      _ = _ := by norm_num
  change |d l i*(d k j-n k*n j)+d l j*(d k i-n k*n i)-
    2*(d k l-n k*n l)*n i*n j-2*n l*(d k i-n k*n i)*n j-
    2*n l*n i*(d k j-n k*n j)| ≤ 16
  have H := abs_sub
    (d l i*(d k j-n k*n j)+d l j*(d k i-n k*n i)-
      2*(d k l-n k*n l)*n i*n j-2*n l*(d k i-n k*n i)*n j)
    (2*n l*n i*(d k j-n k*n j))
  have H' := abs_sub
    (d l i*(d k j-n k*n j)+d l j*(d k i-n k*n i)-2*(d k l-n k*n l)*n i*n j)
    (2*n l*(d k i-n k*n i)*n j)
  have H'' := abs_sub (d l i*(d k j-n k*n j)+d l j*(d k i-n k*n i))
    (2*(d k l-n k*n l)*n i*n j)
  linarith [abs_add_le (d l i*(d k j-n k*n j)) (d l j*(d k i-n k*n i))]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756): the
actual second partial of the angular metric remainder has four terms,
each a divided radial remainder times a bounded angular coefficient. -/
theorem angularProduct_second_off {E : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    (hE : UniqueDiffOn ℝ E) (hH : DifferentiableOn ℝ H E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (h0 : cartesianRadius p ≠ 0)
    (X Y Z W : Fin 3 → ℝ)
    (hHZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ H E q Z) E p) :
    fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => H z*radialProjection z X*radialProjection z Y) E q Z) E p W =
      fderivWithin ℝ (fun q => fderivWithin ℝ H E q Z) E p W*radialProjection p X*radialProjection p Y+
      fderivWithin ℝ H E p Z/cartesianRadius p*angularCoefficient p X Y W+
      (fderivWithin ℝ H E p W/cartesianRadius p-H p/cartesianRadius p^2*radialProjection p W)*
        angularCoefficient p X Y Z+
      H p/cartesianRadius p^2*angularSecondCoefficient p X Y Z W := by
  obtain ⟨L,hL,hLW⟩ := angularCoefficient_hasFDeriv_off h0 X Y Z
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt p (cartesianRadius_hasFDeriv h0)
  have hnX := radialProjection_hasFDeriv h0 X
  have hnY := radialProjection_hasFDeriv h0 Y
  have hQ : DifferentiableWithinAt ℝ (fun q => H q/cartesianRadius q) E p := by
    convert (hH p hp).mul hi.differentiableAt.differentiableWithinAt using 1
    funext q; exact div_eq_mul_inv _ _
  have hd1 := (hHZ.hasFDerivWithinAt.mul hnX.hasFDerivWithinAt).mul hnY.hasFDerivWithinAt
  have hd2 := hQ.hasFDerivWithinAt.mul hL.hasFDerivWithinAt
  have he : (fun q => fderivWithin ℝ
      (fun z => H z*radialProjection z X*radialProjection z Y) E q Z) =ᶠ[𝓝[E] p]
      (fun q => fderivWithin ℝ H E q Z*radialProjection q X*radialProjection q Y+
        (H q/cartesianRadius q)*angularCoefficient q X Y Z) := by
    have hρc : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
    have hn0 : ∀ᶠ q in 𝓝[E] p, cartesianRadius q ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hρc continuous_const).mem_nhds h0)
    filter_upwards [self_mem_nhdsWithin,hn0] with q hq hq0
    exact angularProduct_partial_off (hE _ hq) (hH _ hq) hq0 X Y Z
  rw [he.fderivWithin_eq_of_mem hp]
  have hadd := fderivWithin_fun_add (hE _ hp) hd1.differentiableWithinAt hd2.differentiableWithinAt
  change fderivWithin ℝ (fun q => fderivWithin ℝ H E q Z*radialProjection q X*radialProjection q Y+
    (H q/cartesianRadius q)*angularCoefficient q X Y Z) E p = _ at hadd
  rw [hadd]
  simp only [add_apply]
  change fderivWithin ℝ (fun q => fderivWithin ℝ H E q Z*radialProjection q X*radialProjection q Y) E p W+
    fderivWithin ℝ (fun q => (H q/cartesianRadius q)*angularCoefficient q X Y Z) E p W = _
  have hd2eq := hd2.fderivWithin (hE _ hp)
  change fderivWithin ℝ (fun q => (H q/cartesianRadius q)*angularCoefficient q X Y Z) E p = _ at hd2eq
  rw [angularProduct_partial_off (hE _ hp) hHZ h0 X Y W,hd2eq]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hLW W,radialDivide_first_off (hE _ hp) (hH _ hp) h0 W]
  ring

end CriticalCollapse.Riasm275.MetricBridge
