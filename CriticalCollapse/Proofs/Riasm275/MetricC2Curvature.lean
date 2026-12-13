module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianC2
public import CriticalCollapse.Proofs.Riasm275.MetricConnectionRegular

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.137,L756-L762):
the scalar-curvature contraction is a continuous polynomial of inverse
metric components and actual first and second metric jets. -/
theorem metricJetScalar_continuousOn {T : Type*} [TopologicalSpace T] {S : Set T}
    {I : T → Fin 3 → Fin 3 → ℝ} {G : T → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {H : T → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hI : ∀ i j, ContinuousOn (fun p => I p i j) S)
    (hG : ∀ k i j, ContinuousOn (fun p => G p k i j) S)
    (hH : ∀ k l i j, ContinuousOn (fun p => H p k l i j) S) :
    ContinuousOn (fun p => metricJetScalar (I p) (G p) (H p)) S := by
  unfold metricJetScalar christoffelJetDerivative inverseJetDerivative christoffelJet
  fun_prop

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.137,L751,
L756-L762): the actual regular Cartesian metric-jet scalar curvature is
continuous on the full chart, by the proved C² metric regularity. -/
theorem cartesianScalarCurvature_continuousOn_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    ContinuousOn (cartesianScalarCurvature D Ω r) (cartesianDomain D) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hM (i j : Fin 3) : ContDiffOn ℝ 2 (fun p => cartesianMatrix Ω r p i j) E :=
    cartesianMatrix_contDiff_two_region hΛ hc hc1 hK huIn hcut hs hpos hcentre i j
  have hI (i j : Fin 3) : ContinuousOn (fun p => cartesianInverseMatrix Ω r p i j) E :=
    (matrixInverse_contDiffOn_fin_three hM (fun p hp => cartesianMatrix_det_ne_zero hs hpos hp) i j).continuousOn
  have hG (k i j : Fin 3) : ContinuousOn (fun p => cartesianFirstJet D Ω r p k i j) E :=
    ((hM i j).continuousOn_fderivWithin hE (by norm_num)).clm_apply continuousOn_const
  have hH (k l i j : Fin 3) : ContinuousOn (fun p => cartesianSecondJet D Ω r p k l i j) E :=
    cartesianSecondJet_continuousOn_region hΛ hc hc1 hK huIn hcut hs hpos hcentre k l i j
  exact metricJetScalar_continuousOn hI hG hH

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815): the actual
Cartesian Levi-Civita connection is C¹ on the full regular chart, using
the proved C² metric and its nondegenerate actual matrix inverse. -/
theorem cartesianChristoffel_contDiff_one_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (a i j : Fin 3) :
    let D := regionK (c^2) K uIn
    ContDiffOn ℝ 1 (fun p => cartesianChristoffel D Ω r p a i j) (cartesianDomain D) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hM (i j : Fin 3) : ContDiffOn ℝ 2 (fun p => cartesianMatrix Ω r p i j) E :=
    cartesianMatrix_contDiff_two_region hΛ hc hc1 hK huIn hcut hs hpos hcentre i j
  have hI (b d : Fin 3) : ContDiffOn ℝ 1 (fun p => cartesianInverseMatrix Ω r p b d) E :=
    (matrixInverse_contDiffOn_fin_three hM (fun p hp => cartesianMatrix_det_ne_zero hs hpos hp) b d).of_le (by norm_num)
  have hG (l b d : Fin 3) : ContDiffOn ℝ 1 (fun p => cartesianFirstJet D Ω r p l b d) E :=
    ((hM b d).fderivWithin hE (by norm_num)).clm_apply contDiffOn_const
  change ContDiffOn ℝ 1 (fun p => (1/2 : ℝ)*∑ b : Fin 3,
    cartesianInverseMatrix Ω r p a b*(cartesianFirstJet D Ω r p i b j+
      cartesianFirstJet D Ω r p j b i-cartesianFirstJet D Ω r p b i j)) E
  exact (contDiffOn_const (c := (1/2 : ℝ))).mul
    (ContDiffOn.sum (fun b _ => (hI a b).mul (((hG i b j).add (hG j b i)).sub (hG b i j))))

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.137,L756-L762):
the scalar curvature obtained by differentiating the actual Cartesian
Levi-Civita connection is continuous throughout the regular chart. -/
theorem cartesianLeviCivitaScalar_continuousOn_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    ContinuousOn (cartesianLeviCivitaScalar D Ω r) (cartesianDomain D) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hM (i j : Fin 3) : ContDiffOn ℝ 2 (fun p => cartesianMatrix Ω r p i j) E :=
    cartesianMatrix_contDiff_two_region hΛ hc hc1 hK huIn hcut hs hpos hcentre i j
  have hI (i j : Fin 3) : ContinuousOn (fun p => cartesianInverseMatrix Ω r p i j) E :=
    (matrixInverse_contDiffOn_fin_three hM (fun p hp => cartesianMatrix_det_ne_zero hs hpos hp) i j).continuousOn
  have hΓ (a i j : Fin 3) : ContDiffOn ℝ 1 (fun p => cartesianChristoffel D Ω r p a i j) E :=
    cartesianChristoffel_contDiff_one_region hΛ hc hc1 hK huIn hcut hs hpos hcentre a i j
  have hΓc := fun a i j => (hΓ a i j).continuousOn
  have hΓd (k a i j : Fin 3) : ContinuousOn (fun p => fderivWithin ℝ
      (fun q => cartesianChristoffel D Ω r q a i j) E p (Pi.single k 1)) E :=
    ((hΓ a i j).continuousOn_fderivWithin hE le_rfl).clm_apply continuousOn_const
  unfold cartesianLeviCivitaScalar cartesianRicci
  fun_prop

end CriticalCollapse.Riasm275.MetricBridge
