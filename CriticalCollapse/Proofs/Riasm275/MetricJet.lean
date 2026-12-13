module

public import CriticalCollapse.Proofs.Riasm275.MetricCurvature

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Paper L756: the Christoffel formula evaluated on a metric first jet.
The inverse metric is I; G k i j is the k derivative of metric component ij. -/
noncomputable def christoffelJet (I : Fin 3 → Fin 3 → ℝ)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (a i j : Fin 3) : ℝ :=
  (1/2 : ℝ)*∑ b : Fin 3, I a b*(G i b j+G j b i-G b i j)

/-- Paper L756-L762, differentiating the inverse-metric identity:
the coordinate derivative of the inverse metric on a metric first jet. -/
noncomputable def inverseJetDerivative (I : Fin 3 → Fin 3 → ℝ)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (k a b : Fin 3) : ℝ :=
  -∑ c : Fin 3, ∑ d : Fin 3, I a c*G k c d*I d b

/-- Paper L756-L762: the differentiated Christoffel formula on a metric
second jet. H k l i j is the kl derivative of metric component ij. -/
noncomputable def christoffelJetDerivative (I : Fin 3 → Fin 3 → ℝ)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (k a i j : Fin 3) : ℝ :=
  (1/2 : ℝ)*∑ b : Fin 3,
    (inverseJetDerivative I G k a b*(G i b j+G j b i-G b i j) +
      I a b*(H k i b j+H k j b i-H k b i j))

/-- Paper L131,L756-L762: scalar curvature evaluated on a metric second
jet, by differentiating the Christoffel formula and contracting Ricci.
This contains no source Einstein equation or scalar-field expression. -/
noncomputable def metricJetScalar (I : Fin 3 → Fin 3 → ℝ)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, I i j * ∑ a : Fin 3,
    (christoffelJetDerivative I G H a a i j - christoffelJetDerivative I G H j a i a +
      ∑ b : Fin 3, (christoffelJet I G a a b*christoffelJet I G b i j-
        christoffelJet I G a j b*christoffelJet I G b i a))

/-- Paper L751,L807-L823: inverse metric in regular centre coordinates
(t,x,y), where the centre-normalized metric is Minkowski. -/
noncomputable def centreInverseMetric : Fin 3 → Fin 3 → ℝ :=
  !![-1,0,0;0,1,0;0,0,1]

/-- Paper L751 transformed to Cartesian coordinates: the quadratic
metric jet when Omega squared=1+a rho²+O(rho³) and r=rho+b rho³+O(rho⁴).
This is the explicit quadratic model, not an assumption that the source
Cartesian metric has these derivatives. -/
noncomputable def centreQuadraticJet (a b : ℝ) (k l : Fin 3) : Fin 3 → Fin 3 → ℝ :=
  if k = 1 ∧ l = 1 then !![-2*a,0,0;0,2*a,0;0,0,4*b]
  else if k = 2 ∧ l = 2 then !![-2*a,0,0;0,4*b,0;0,0,2*a]
  else if (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) then
    !![0,0,0;0,0,a-2*b;0,a-2*b,0]
  else !![0,0,0;0,0,0;0,0,0]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L756-L762):
the curvature of the regular quadratic metric jet is -2a-12b. This discharges
the centre curvature contraction algebra once the source Cartesian two-jet
has been identified. -/
theorem centre_quadratic_scalar (a b : ℝ) :
    metricJetScalar centreInverseMetric (fun _ _ _ => 0) (centreQuadraticJet a b) =
      -2*a-12*b := by
  simp [metricJetScalar,christoffelJetDerivative,inverseJetDerivative,
    christoffelJet,centreInverseMetric,centreQuadraticJet,Fin.sum_univ_succ]
  ring

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L329,L135-L136):
the coefficients dictated by the lapse second and radius third jets give
the traced Einstein scalar at the centre. This remains a quadratic-jet
calculation; it does not posit equality with the actual Cartesian two-jet. -/
theorem centre_quadratic_einstein (Λ pu pv : ℝ) :
    metricJetScalar centreInverseMetric (fun _ _ _ => 0)
      (centreQuadraticJet (2*pu*pv-Λ) (-Λ/3)) = 6*Λ-4*pu*pv := by
  rw [centre_quadratic_scalar]
  ring

end CriticalCollapse.Riasm275.MetricBridge
