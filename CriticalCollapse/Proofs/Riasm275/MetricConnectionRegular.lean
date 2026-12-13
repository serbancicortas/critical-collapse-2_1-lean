module

public import CriticalCollapse.Proofs.Riasm275.MetricConnectionAtCentre
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianDifferentiable

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272
open scoped ContDiff

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815): inversion
of a nondegenerate 3-by-3 matrix preserves within-domain C^k regularity.
This uses the actual matrix inverse, through determinant and adjugate. -/
theorem matrixInverse_contDiffOn_fin_three {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {n : ℕ∞ω}
    {M : E → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) S)
    (hdet : ∀ x ∈ S, (M x).det ≠ 0) (i j : Fin 3) :
    ContDiffOn ℝ n (fun x => (M x)⁻¹ i j) S := by
  have hd : ContDiffOn ℝ n (fun x => (M x).det) S := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have hi := hd.inv hdet
  have ha : ContDiffOn ℝ n (fun x => (M x).adjugate i j) S := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  convert hi.mul ha using 1
  funext x
  simp [Matrix.inv_def,Ring.inverse_eq_inv']

/-- Graph node RIA-SG, actual metric-curvature bridge (arXiv v1 L.810,
L756-L762): every actual Cartesian Levi-Civita connection coefficient is
differentiable on the full source chart, including the centre. Thus the
connection derivatives used in the centre curvature are actual derivatives. -/
theorem cartesianChristoffel_differentiable_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (a i j : Fin 3) :
    let D := regionK (c^2) K uIn
    DifferentiableOn ℝ (fun p => cartesianChristoffel D Ω r p a i j) (cartesianDomain D) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  have hM (b d : Fin 3) : ContDiffOn ℝ 1 (fun p => cartesianMatrix Ω r p b d) E :=
    cartesianMetric_contDiff_one_region hΛ hc hc1 hK huIn hcut hs hpos hcentre
      (Pi.single b 1) (Pi.single d 1)
  have hI (b d : Fin 3) : DifferentiableOn ℝ (fun p => cartesianInverseMatrix Ω r p b d) E :=
    (matrixInverse_contDiffOn_fin_three hM (fun p hp => cartesianMatrix_det_ne_zero hs hpos hp) b d).differentiableOn
      (by norm_num)
  have hG (l b d : Fin 3) : DifferentiableOn ℝ (fun p => cartesianFirstJet D Ω r p l b d) E := by
    intro p hp
    exact (cartesianMetric_twiceDifferentiable_region hΛ hc hc1 hK huIn hcut hs hpos hcentre
      (Pi.single b 1) (Pi.single d 1) p hp).clm_apply (differentiableWithinAt_const _)
  change DifferentiableOn ℝ (fun p => (1/2 : ℝ)*∑ b : Fin 3,
    cartesianInverseMatrix Ω r p a b*(cartesianFirstJet D Ω r p i b j+
      cartesianFirstJet D Ω r p j b i-cartesianFirstJet D Ω r p b i j)) E
  refine (DifferentiableOn.fun_sum (u := Finset.univ) (fun b _ => ?_)).const_mul (1/2 : ℝ)
  exact (hI a b).mul (((hG i b j).add (hG j b i)).sub (hG b i j))

/-- Graph node RIA-SG, actual metric-curvature bridge (arXiv v1 L.137,
L751-L769,L807-L823): on the full solution domain, the spacetime scalar
is computed by the actual regular Cartesian connection at the centre
and by the actual polar connection off the centre. -/
theorem spacetimeScalar_eq_connection_charts_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    EqOn (spacetimeScalarCurvature D Ω r)
      (fun q => if q.1 = q.2 then cartesianLeviCivitaScalar D Ω r ![q.1,0,0]
        else scalarCurvature D Ω r q) D := by
  dsimp only
  intro q hq
  by_cases he : q.1 = q.2
  · have ht : q.1 ∈ Ico uIn 0 := ⟨hq.1,hq.2.1⟩
    have hqeq : q = (q.1,q.1) := Prod.ext rfl he.symm
    have h1 := spacetimeScalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hcentre hq
    have h2 := cartesianLeviCivitaScalar_centre_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
    rw [hqeq] at h1
    rw [hqeq]
    simpa only [↓reduceIte] using h1.trans h2.symm
  · simp only [spacetimeScalarCurvature,he,↓reduceIte]

end CriticalCollapse.Riasm275.MetricBridge
