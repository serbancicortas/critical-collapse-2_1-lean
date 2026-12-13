module

public import CriticalCollapse.Proofs.Riasm275.MetricBridge

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge

/-- Paper L751: the radius of a point in regular spatial Cartesian
coordinates (t,x,y). -/
noncomputable def cartesianRadius (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (p 1 ^ 2 + p 2 ^ 2)

/-- Paper L751, with t=(u+v)/2 and rho=(v-u)/2: the orbit-space point
associated to regular spatial Cartesian coordinates. -/
noncomputable def cartesianOrbitPoint (p : Fin 3 → ℝ) : ℝ × ℝ :=
  (p 0 - cartesianRadius p, p 0 + cartesianRadius p)

/-- Paper L751 transformed by x=rho cos(theta), y=rho sin(theta):
the metric bilinear form off the centre. A is the squared lapse and R the
area radius. This form uses the geometric radial coordinate rho, not R. -/
noncomputable def cartesianForm (A R ρ x y : ℝ) (X Y : Fin 3 → ℝ) : ℝ :=
  -A * X 0 * Y 0 + (R / ρ)^2 * (X 1 * Y 1 + X 2 * Y 2) +
    (A - (R / ρ)^2) / ρ^2 * (x * X 1 + y * X 2) * (x * Y 1 + y * Y 2)

/-- Paper L751,L807-L823: the source metric in spatial Cartesian
coordinates. At a collapsed orbit the spatial metric is Euclidean in the
centre-normalized gauge. Regularity at the centre is a separate assertion. -/
noncomputable def cartesianMetric (Ω r : ℝ × ℝ → ℝ) (p : Fin 3 → ℝ)
    (X Y : Fin 3 → ℝ) : ℝ :=
  if cartesianRadius p = 0 then
    -Ω (cartesianOrbitPoint p) * X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2
  else
    cartesianForm (Ω (cartesianOrbitPoint p)) (r (cartesianOrbitPoint p))
      (cartesianRadius p) (p 1) (p 2) X Y

/-- Paper L751: polar points with unit-circle coordinates (c,s). -/
def polarPoint (t ρ c s : ℝ) : Fin 3 → ℝ := ![t, ρ*c, ρ*s]

/-- Paper L751: differential of the map (u,v,theta) to (t,x,y),
where c=cos(theta), s=sin(theta), t=(u+v)/2 and rho=(v-u)/2. -/
noncomputable def polarTangent (ρ c s : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(X 0 + X 1)/2, c*(X 1-X 0)/2 - ρ*s*X 2,
    s*(X 1-X 0)/2 + ρ*c*X 2]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810): the Cartesian radial
coordinate of a noncentral polar point is its positive rho coordinate. -/
theorem cartesianRadius_polarPoint {t ρ c s : ℝ} (hρ : 0 ≤ ρ)
    (hcs : c^2+s^2=1) : cartesianRadius (polarPoint t ρ c s) = ρ := by
  change Real.sqrt ((ρ*c)^2+(ρ*s)^2) = ρ
  have he : (ρ*c)^2+(ρ*s)^2 = ρ^2 := by nlinarith [congrArg (fun z => ρ^2*z) hcs]
  rw [he, Real.sqrt_sq hρ]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810): pulling the Cartesian
bilinear form back by the polar coordinate differential yields the exact
double-null metric, with its factor 1/2 in the cross components. -/
theorem cartesianForm_pullback {A R ρ c s : ℝ} (hρ : ρ ≠ 0)
    (hcs : c^2+s^2=1) (X Y : Fin 3 → ℝ) :
    cartesianForm A R ρ (ρ*c) (ρ*s) (polarTangent ρ c s X) (polarTangent ρ c s Y) =
      -(A/2) * (X 0 * Y 1 + X 1 * Y 0) + R^2 * X 2 * Y 2 := by
  have hdot : (polarTangent ρ c s X) 1 * (polarTangent ρ c s Y) 1 +
      (polarTangent ρ c s X) 2 * (polarTangent ρ c s Y) 2 =
      (X 1-X 0)/2*((Y 1-Y 0)/2)+ρ^2*X 2*Y 2 := by
    calc
      _ = (c^2+s^2) * ((X 1-X 0)/2*((Y 1-Y 0)/2)+ρ^2*X 2*Y 2) := by
        simp [polarTangent]
        ring
      _ = _ := by rw [hcs]; ring
  have hrad (Z : Fin 3 → ℝ) :
      (ρ*c)*(polarTangent ρ c s Z) 1 + (ρ*s)*(polarTangent ρ c s Z) 2 =
        ρ*(Z 1-Z 0)/2 := by
    calc
      _ = ρ*(c^2+s^2)*(Z 1-Z 0)/2 := by simp [polarTangent]; ring
      _ = _ := by rw [hcs]; ring
  unfold cartesianForm
  rw [hdot, hrad, hrad]
  simp only [polarTangent, Matrix.cons_val_zero]
  field_simp
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810): the concrete
Cartesian metric agrees with the source metric on every noncentral polar
chart. This proves the metric-coordinate identification, independently of
the field equations. -/
theorem cartesianMetric_pullback {Ω r : ℝ × ℝ → ℝ} {t ρ c s : ℝ}
    (hρ : 0 < ρ) (hcs : c^2+s^2=1) (X Y : Fin 3 → ℝ) :
    cartesianMetric Ω r (polarPoint t ρ c s)
      (polarTangent ρ c s X) (polarTangent ρ c s Y) =
      -(Ω (t-ρ,t+ρ)/2) * (X 0*Y 1+X 1*Y 0) + r (t-ρ,t+ρ)^2*X 2*Y 2 := by
  have hrad := cartesianRadius_polarPoint (t := t) hρ.le hcs
  have horbit : cartesianOrbitPoint (polarPoint t ρ c s) = (t-ρ,t+ρ) := by
    unfold cartesianOrbitPoint
    rw [hrad]
    rfl
  simp only [cartesianMetric, hrad, hρ.ne', ↓reduceIte, horbit]
  exact cartesianForm_pullback hρ.ne' hcs X Y

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.866-882): at each centre
point the Cartesian metric is the nondegenerate Minkowski bilinear form. -/
theorem cartesianMetric_centre {Ω r : ℝ × ℝ → ℝ} {t : ℝ}
    (hΩ : Ω (t,t) = 1) (X Y : Fin 3 → ℝ) :
    cartesianMetric Ω r ![t,0,0] X Y = -X 0*Y 0+X 1*Y 1+X 2*Y 2 := by
  simp [cartesianMetric, cartesianRadius, cartesianOrbitPoint, hΩ]

end CriticalCollapse.Riasm275.MetricBridge
