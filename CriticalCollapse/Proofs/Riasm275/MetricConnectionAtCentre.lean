module

public import CriticalCollapse.Proofs.Riasm275.MetricActualScalar

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Asymptotics Ri211 Riabc272

/-- Paper L756: the actual Levi-Civita connection of the Cartesian
metric, computed using its inverse matrix and actual within-domain jets. -/
noncomputable def cartesianChristoffel (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) (a i j : Fin 3) : ℝ :=
  christoffelJet (fun i j => cartesianInverseMatrix Ω r p i j) (cartesianFirstJet D Ω r p) a i j

/-- Paper L756-L762: Ricci computed by differentiating the actual
Cartesian Levi-Civita connection and adding its quadratic terms. -/
noncomputable def cartesianRicci (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ a : Fin 3,
    (fderivWithin ℝ (fun q => cartesianChristoffel D Ω r q a i j) (cartesianDomain D) p (Pi.single a 1)-
      fderivWithin ℝ (fun q => cartesianChristoffel D Ω r q a i a) (cartesianDomain D) p (Pi.single j 1)+
      ∑ b : Fin 3, (cartesianChristoffel D Ω r p a a b*cartesianChristoffel D Ω r p b i j-
        cartesianChristoffel D Ω r p a j b*cartesianChristoffel D Ω r p b i a))

/-- Paper L131,L751,L756-L762: scalar curvature obtained by contracting
the Ricci tensor computed from the actual Cartesian connection. -/
noncomputable def cartesianLeviCivitaScalar (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, cartesianInverseMatrix Ω r p i j*cartesianRicci D Ω r p i j

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815): a vanishing
differentiable factor times a merely continuous coefficient has derivative
equal to that coefficient's value times the factor's derivative. -/
theorem derivative_mul_continuous_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} {p : E} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivWithinAt (𝕜 := ℝ) f L S p) (hval : f p = 0)
    (hg : ContinuousWithinAt g S p) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun q => f q*g q) (g p • L) S p := by
  have hb := hf.isBigO_sub.norm_right
  simp only [hval,sub_zero] at hb
  have hsmall : (fun q => g q-g p) =o[𝓝[S] p] (fun _ => (1 : ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    simpa using hg.tendsto.sub_const (g p)
  have hprod := hsmall.mul_isBigO hb
  have hrem : HasFDerivWithinAt (𝕜 := ℝ) (fun q => f q*(g q-g p)) 0 S p := by
    apply hasFDerivWithinAt_iff_isLittleO.mpr
    simp only [hval,sub_self,mul_zero,zero_apply,sub_zero]
    apply isLittleO_norm_right.mp
    convert hprod using 1 <;> simp [mul_comm]
  have H := (hf.mul_const (g p)).add hrem
  convert H using 1
  · funext q
    simp only [Pi.add_apply]
    ring
  · simp

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815-821): at a
point where the actual metric first jet vanishes, differentiating the
actual connection agrees with the standard metric second-jet formula. -/
theorem cartesianChristoffel_derivative_of_first_zero {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {p : Fin 3 → ℝ} (hE : UniqueDiffWithinAt ℝ (cartesianDomain D) p)
    (hzero : cartesianFirstJet D Ω r p = fun _ _ _ => 0)
    (hI : ∀ a b, ContinuousWithinAt (fun q => cartesianInverseMatrix Ω r q a b) (cartesianDomain D) p)
    (hG : ∀ l i j, DifferentiableWithinAt ℝ (fun q => cartesianFirstJet D Ω r q l i j)
      (cartesianDomain D) p) (k a i j : Fin 3) :
    fderivWithin ℝ (fun q => cartesianChristoffel D Ω r q a i j) (cartesianDomain D) p (Pi.single k 1) =
      christoffelJetDerivative (fun i j => cartesianInverseMatrix Ω r p i j)
        (cartesianFirstJet D Ω r p) (cartesianSecondJet D Ω r p) k a i j := by
  have hterm (b : Fin 3) := derivative_mul_continuous_of_zero
    ((((hG i b j).hasFDerivWithinAt.fun_add (hG j b i).hasFDerivWithinAt).fun_sub
      (hG b i j).hasFDerivWithinAt))
    (by simp [hzero]) (hI a b)
  have H := (HasFDerivWithinAt.fun_sum (u := Finset.univ) (fun b _ => hterm b)).const_mul (1/2 : ℝ)
  have he : (fun q => cartesianChristoffel D Ω r q a i j) =
      (fun q => (1/2 : ℝ)*∑ b : Fin 3,
        (cartesianFirstJet D Ω r q i b j+cartesianFirstJet D Ω r q j b i-
          cartesianFirstJet D Ω r q b i j)*cartesianInverseMatrix Ω r q a b) := by
    funext q
    unfold cartesianChristoffel christoffelJet
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,H.fderivWithin hE,hzero]
  simp [christoffelJetDerivative,inverseJetDerivative,cartesianSecondJet,
    Finset.mul_sum]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815-821): the
Ricci scalar formed from the actual connection equals the metric-jet
scalar wherever the actual metric first jet vanishes. -/
theorem cartesianLeviCivitaScalar_eq_jet_of_first_zero {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {p : Fin 3 → ℝ} (hE : UniqueDiffWithinAt ℝ (cartesianDomain D) p)
    (hzero : cartesianFirstJet D Ω r p = fun _ _ _ => 0)
    (hI : ∀ a b, ContinuousWithinAt (fun q => cartesianInverseMatrix Ω r q a b) (cartesianDomain D) p)
    (hG : ∀ l i j, DifferentiableWithinAt ℝ (fun q => cartesianFirstJet D Ω r q l i j)
      (cartesianDomain D) p) :
    cartesianLeviCivitaScalar D Ω r p = cartesianScalarCurvature D Ω r p := by
  unfold cartesianLeviCivitaScalar cartesianRicci cartesianScalarCurvature metricJetScalar
  simp_rw [cartesianChristoffel_derivative_of_first_zero hE hzero hI hG]
  rfl

/-- Graph node RIA-SG, actual metric-curvature bridge (arXiv v1 L.137,
L751-L769,L807-L823): the scalar formed by differentiating the actual
Cartesian Levi-Civita connection at the centre equals the Einstein trace.
The metric-jet scalar is identified with this connection computation. -/
theorem cartesianLeviCivitaScalar_centre_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    cartesianLeviCivitaScalar D Ω r ![t,0,0] = doubleNullScalarCurvature Λ D Ω φ (t,t) := by
  let D := regionK (c^2) K uIn
  let p : Fin 3 → ℝ := ![t,0,0]
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hpE : p ∈ cartesianDomain D := by
    simpa [p,cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  have hzero := cartesianFirstJet_centre hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have hG (l i j : Fin 3) : DifferentiableWithinAt ℝ
      (fun q => cartesianFirstJet D Ω r q l i j) (cartesianDomain D) p := by
    exact (cartesianMetric_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
      (Pi.single i 1) (Pi.single j 1) l).differentiableWithinAt
  have hM : ContinuousWithinAt (cartesianMatrix Ω r) (cartesianDomain D) p := by
    apply continuousWithinAt_pi.mpr
    intro i
    apply continuousWithinAt_pi.mpr
    intro j
    exact cartesianMetric_continuous_centre hΛ hc hc1 hK huIn hcut hs hcentre ht
      (Pi.single i 1) (Pi.single j 1)
  have hdet := cartesianMatrix_det_ne_zero hs hpos hpE
  have hInv : ContinuousAt (@Inv.inv (Matrix (Fin 3) (Fin 3) ℝ) Matrix.inv) (cartesianMatrix Ω r p) :=
    continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  have hIM : ContinuousWithinAt (cartesianInverseMatrix Ω r) (cartesianDomain D) p :=
    hInv.comp_continuousWithinAt hM
  have hI (a b : Fin 3) : ContinuousWithinAt
      (fun q => cartesianInverseMatrix Ω r q a b) (cartesianDomain D) p :=
    continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hIM a) b
  calc
    cartesianLeviCivitaScalar D Ω r p = cartesianScalarCurvature D Ω r p :=
      cartesianLeviCivitaScalar_eq_jet_of_first_zero (hE _ hpE) hzero hI hG
    _ = spacetimeScalarCurvature D Ω r (t,t) := by simp [p,spacetimeScalarCurvature]
    _ = doubleNullScalarCurvature Λ D Ω φ (t,t) :=
      spacetimeScalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hcentre hp

end CriticalCollapse.Riasm275.MetricBridge
