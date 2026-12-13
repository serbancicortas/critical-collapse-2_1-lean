module

public import CriticalCollapse.Proofs.Riasm275.MetricAngularJet
public import CriticalCollapse.Proofs.Riasm275.MetricJetCalc
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianScalar
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianFactor

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): multiplying
two radial unit projections by rho² removes their coordinate denominator
everywhere, including the axis. -/
theorem radialProjection_product (p X Y : Fin 3 → ℝ) :
    cartesianRadius p^2*radialProjection p X*radialProjection p Y =
      spatialCovector X p*spatialCovector Y p := by
  by_cases h0 : cartesianRadius p = 0
  · obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
    rw [h0] at hx hy
    have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
    have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
    simp [h0,spatialCovector,hx0,hy0]
  · simp [radialProjection,spatialCovector]
    field_simp

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the actual Cartesian metric second jet follows from the actual lapse
and radius-coefficient second jets and the proved divided-remainder
first jets. This is a geometric assembly helper; its explicit jet inputs
must be discharged by source-field theorems. -/
theorem cartesianMetric_second_of_coefficients {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {t a b : ℝ} (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hp : ![t,0,0] ∈ cartesianDomain D)
    (hA : DifferentiableOn ℝ (fun p => Ω (cartesianOrbitPoint p)) (cartesianDomain D))
    (hB : DifferentiableOn ℝ (fun p => cartesianRadiusRatio r p^2) (cartesianDomain D))
    (haxis : ∀ s, ![s,0,0] ∈ cartesianDomain D → Ω (s,s) = 1 ∧
      HasFDerivWithinAt (𝕜 := ℝ) (fun p => Ω (cartesianOrbitPoint p)) 0
        (cartesianDomain D) ![s,0,0] ∧
      HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianRadiusRatio r p^2) 0
        (cartesianDomain D) ![s,0,0])
    (hAl : ∀ l : Fin 3, HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1)) ((2*a) • spatialCovector (Pi.single l 1))
      (cartesianDomain D) ![t,0,0])
    (hBl : ∀ l : Fin 3, HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => cartesianRadiusRatio r q^2)
        (cartesianDomain D) p (Pi.single l 1)) ((4*b) • spatialCovector (Pi.single l 1))
      (cartesianDomain D) ![t,0,0])
    (hdivA : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (Ω (cartesianOrbitPoint p)-(1+a*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0])
    (hdivB : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (cartesianRadiusRatio r p^2-(1+(2*b)*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0]) (X Y : Fin 3 → ℝ) (l : Fin 3) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => cartesianMetric Ω r q X Y) (cartesianDomain D) p (Pi.single l 1))
      (Y 0 • X 0 • -((2*a) • spatialCovector (Pi.single l 1))+
        (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector (Pi.single l 1))+
        (a-2*b) • (spatialCovector Y (Pi.single l 1) • spatialCovector X+
          spatialCovector X (Pi.single l 1) • spatialCovector Y))
      (cartesianDomain D) ![t,0,0] := by
  let E := cartesianDomain D
  let A := fun p => Ω (cartesianOrbitPoint p)
  let B := fun p => cartesianRadiusRatio r p^2
  let RA := fun p => A p-(1+a*(p 1^2+p 2^2))
  let RB := fun p => B p-(1+(2*b)*(p 1^2+p 2^2))
  let H := fun p => RA p-RB p
  have hPa : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => 1+a*(p 1^2+p 2^2)) E :=
    fun p _ => (quadraticCartesian_hasFDeriv a p).differentiableAt.differentiableWithinAt
  have hPb : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => 1+(2*b)*(p 1^2+p 2^2)) E :=
    fun p _ => (quadraticCartesian_hasFDeriv (2*b) p).differentiableAt.differentiableWithinAt
  have hRA : DifferentiableOn ℝ RA E := hA.fun_sub hPa
  have hRB : DifferentiableOn ℝ RB E := hB.fun_sub hPb
  have hHd : DifferentiableOn ℝ H E := hRA.fun_sub hRB
  have hHa (s : ℝ) (hs : ![s,0,0] ∈ E) : H ![s,0,0] = 0 ∧
      HasFDerivWithinAt (𝕜 := ℝ) H 0 E ![s,0,0] := by
    obtain ⟨hΩ,hAf,hBf⟩ := haxis s hs
    have hpa0 : HasFDerivWithinAt (𝕜 := ℝ)
        (fun p : Fin 3 → ℝ => 1+a*(p 1^2+p 2^2)) 0 E ![s,0,0] := by
      simpa using (quadraticCartesian_hasFDeriv a ![s,0,0]).hasFDerivWithinAt (s := E)
    have hpb0 : HasFDerivWithinAt (𝕜 := ℝ)
        (fun p : Fin 3 → ℝ => 1+(2*b)*(p 1^2+p 2^2)) 0 E ![s,0,0] := by
      simpa using (quadraticCartesian_hasFDeriv (2*b) ![s,0,0]).hasFDerivWithinAt (s := E)
    refine ⟨?_,?_⟩
    · simp [H,RA,RB,A,B,cartesianOrbitPoint,cartesianRadius,cartesianRadiusRatio,hΩ]
    · convert (hAf.fun_sub hpa0).fun_sub (hBf.fun_sub hpb0) using 1; simp
  have hHl (l : Fin 3) : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ H E p (Pi.single l 1)) 0 E ![t,0,0] := by
    have hral := quadraticUnshift_second_partial hE hA hp
      (show EqOn RA (fun p => A p-(1+a*(p 1^2+p 2^2))) E from fun _ _ => rfl) l
      (by simpa only [spatialCovector] using hAl l)
    have hrbl := quadraticUnshift_second_partial hE hB hp
      (show EqOn RB (fun p => B p-(1+(2*b)*(p 1^2+p 2^2))) E from fun _ _ => rfl) l
      (by simpa only [spatialCovector,show 2*(2*b) = 4*b by ring] using hBl l)
    have he : EqOn (fun p => fderivWithin ℝ H E p (Pi.single l 1))
        (fun p => fderivWithin ℝ RA E p (Pi.single l 1)-fderivWithin ℝ RB E p (Pi.single l 1)) E := by
      intro p hpd
      dsimp only [H]
      rw [fderivWithin_fun_sub (hE p hpd) (hRA p hpd) (hRB p hpd)]
      rfl
    have HH : HasFDerivWithinAt (𝕜 := ℝ)
        (fun p => fderivWithin ℝ RA E p (Pi.single l 1)-fderivWithin ℝ RB E p (Pi.single l 1))
        0 E ![t,0,0] := by convert hral.fun_sub hrbl using 1; simp
    exact HH.congr he (he hp)
  have hHdiv : HasFDerivWithinAt (𝕜 := ℝ) (fun p => H p/cartesianRadius p) 0 E ![t,0,0] := by
    convert hdivA.fun_sub hdivB using 1
    · funext p
      dsimp [H,RA,RB,A,B]
      ring
    · simp
  let Z : Fin 3 → ℝ := Pi.single l 1
  let C := fun p => H p*radialProjection p X*radialProjection p Y
  let P := fun p => spatialCovector X p*spatialCovector Y p
  have hCd : DifferentiableOn ℝ C E := angularProduct_differentiable hHd hHa X Y
  have hPd : DifferentiableOn ℝ P E := fun _ _ =>
    ((spatialCovector X).hasFDerivWithinAt.mul (spatialCovector Y).hasFDerivWithinAt).differentiableWithinAt
  have hC2 := angularProduct_second_zero hE hHd hHa hp X Y Z (hHl l) hHdiv
  have hP2 := spatialProduct_second_partial hE hp X Y Z
  have heM : EqOn (fun p => cartesianMetric Ω r p X Y)
      (fun p => -A p*X 0*Y 0+B p*(X 1*Y 1+X 2*Y 2)+C p+(a-2*b)*P p) E := by
    intro p _
    dsimp only
    rw [cartesianMetric_split]
    dsimp [A,B,C,H,RA,RB,P]
    rw [← cartesianRadius_sq p]
    linear_combination (a-2*b)*radialProjection_product p X Y
  have hefirst : EqOn
      (fun p => fderivWithin ℝ (fun q => cartesianMetric Ω r q X Y) E p Z)
      (fun p => -fderivWithin ℝ A E p Z*X 0*Y 0+
        fderivWithin ℝ B E p Z*(X 1*Y 1+X 2*Y 2)+
        fderivWithin ℝ C E p Z+(a-2*b)*fderivWithin ℝ P E p Z) E := by
    intro p hpd
    dsimp only
    have Hf := (((((hA p hpd).hasFDerivWithinAt.neg.mul_const (X 0)).mul_const (Y 0)).add
      ((hB p hpd).hasFDerivWithinAt.mul_const (X 1*Y 1+X 2*Y 2))).add
      (hCd p hpd).hasFDerivWithinAt).add ((hPd p hpd).hasFDerivWithinAt.const_mul (a-2*b))
    have Hf' := Hf.congr heM (heM hpd)
    rw [Hf'.fderivWithin (hE p hpd)]
    simp
    dsimp only [A,B,E]
    ring
  have H2 := (((((hAl l).neg.mul_const (X 0)).mul_const (Y 0)).add
    ((hBl l).mul_const (X 1*Y 1+X 2*Y 2))).add hC2).add (hP2.const_mul (a-2*b))
  have H2' := H2.congr hefirst (hefirst hp)
  convert H2' using 1; simp [Z]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
quadratic metric jet has no time differentiation slot. -/
theorem quadraticMetric_covector_eval_zero (a b : ℝ) (k l i j : Fin 3)
    (hzero : k = 0 ∨ l = 0) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let Z : Fin 3 → ℝ := Pi.single l 1
    (Y 0 • X 0 • -((2*a) • spatialCovector Z)+
      (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector Z)+
      (a-2*b) • (spatialCovector Y Z • spatialCovector X+
        spatialCovector X Z • spatialCovector Y)) (Pi.single k 1) =
      centreQuadraticJet a b k l i j := by
  rcases hzero with rfl | rfl <;>
    simp [centreQuadraticJet,spatialCovector] <;>
    fin_cases i <;> fin_cases j <;> rfl

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
quadratic spatial metric jet in differentiation slots 1,1. -/
theorem quadraticMetric_covector_eval_11 (a b : ℝ) (i j : Fin 3) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let Z : Fin 3 → ℝ := Pi.single (1 : Fin 3) 1
    (Y 0 • X 0 • -((2*a) • spatialCovector Z)+
      (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector Z)+
      (a-2*b) • (spatialCovector Y Z • spatialCovector X+
        spatialCovector X Z • spatialCovector Y)) (Pi.single (1 : Fin 3) 1) =
      centreQuadraticJet a b 1 1 i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet,spatialCovector]
  all_goals ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
quadratic spatial metric jet in differentiation slots 1,2. -/
theorem quadraticMetric_covector_eval_12 (a b : ℝ) (i j : Fin 3) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let Z : Fin 3 → ℝ := Pi.single (2 : Fin 3) 1
    (Y 0 • X 0 • -((2*a) • spatialCovector Z)+
      (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector Z)+
      (a-2*b) • (spatialCovector Y Z • spatialCovector X+
        spatialCovector X Z • spatialCovector Y)) (Pi.single (1 : Fin 3) 1) =
      centreQuadraticJet a b 1 2 i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet,spatialCovector]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
quadratic spatial metric jet in differentiation slots 2,1. -/
theorem quadraticMetric_covector_eval_21 (a b : ℝ) (i j : Fin 3) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let Z : Fin 3 → ℝ := Pi.single (1 : Fin 3) 1
    (Y 0 • X 0 • -((2*a) • spatialCovector Z)+
      (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector Z)+
      (a-2*b) • (spatialCovector Y Z • spatialCovector X+
        spatialCovector X Z • spatialCovector Y)) (Pi.single (2 : Fin 3) 1) =
      centreQuadraticJet a b 2 1 i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet,spatialCovector]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
quadratic spatial metric jet in differentiation slots 2,2. -/
theorem quadraticMetric_covector_eval_22 (a b : ℝ) (i j : Fin 3) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let Z : Fin 3 → ℝ := Pi.single (2 : Fin 3) 1
    (Y 0 • X 0 • -((2*a) • spatialCovector Z)+
      (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector Z)+
      (a-2*b) • (spatialCovector Y Z • spatialCovector X+
        spatialCovector X Z • spatialCovector Y)) (Pi.single (2 : Fin 3) 1) =
      centreQuadraticJet a b 2 2 i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet,spatialCovector]
  all_goals ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the component contraction of the quadratic coefficient differentials is
exactly the regular quadratic metric jet. -/
theorem quadraticMetric_covector_eval (a b : ℝ) (k l i j : Fin 3) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let Z : Fin 3 → ℝ := Pi.single l 1
    (Y 0 • X 0 • -((2*a) • spatialCovector Z)+
      (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector Z)+
      (a-2*b) • (spatialCovector Y Z • spatialCovector X+
        spatialCovector X Z • spatialCovector Y)) (Pi.single k 1) =
      centreQuadraticJet a b k l i j := by
  dsimp only
  fin_cases k <;> fin_cases l
  · exact quadraticMetric_covector_eval_zero a b 0 0 i j (Or.inl rfl)
  · exact quadraticMetric_covector_eval_zero a b 0 1 i j (Or.inl rfl)
  · exact quadraticMetric_covector_eval_zero a b 0 2 i j (Or.inl rfl)
  · exact quadraticMetric_covector_eval_zero a b 1 0 i j (Or.inr rfl)
  · exact quadraticMetric_covector_eval_11 a b i j
  · exact quadraticMetric_covector_eval_12 a b i j
  · exact quadraticMetric_covector_eval_zero a b 2 0 i j (Or.inr rfl)
  · exact quadraticMetric_covector_eval_21 a b i j
  · exact quadraticMetric_covector_eval_22 a b i j

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the coefficient differential calculation assembles into the full actual
Cartesian second jet. All coefficient inputs are explicit helper inputs. -/
theorem cartesianSecondJet_of_coefficients {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {t a b : ℝ} (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hp : ![t,0,0] ∈ cartesianDomain D)
    (hA : DifferentiableOn ℝ (fun p => Ω (cartesianOrbitPoint p)) (cartesianDomain D))
    (hB : DifferentiableOn ℝ (fun p => cartesianRadiusRatio r p^2) (cartesianDomain D))
    (haxis : ∀ s, ![s,0,0] ∈ cartesianDomain D → Ω (s,s) = 1 ∧
      HasFDerivWithinAt (𝕜 := ℝ) (fun p => Ω (cartesianOrbitPoint p)) 0
        (cartesianDomain D) ![s,0,0] ∧
      HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianRadiusRatio r p^2) 0
        (cartesianDomain D) ![s,0,0])
    (hAl : ∀ l : Fin 3, HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1)) ((2*a) • spatialCovector (Pi.single l 1))
      (cartesianDomain D) ![t,0,0])
    (hBl : ∀ l : Fin 3, HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => cartesianRadiusRatio r q^2)
        (cartesianDomain D) p (Pi.single l 1)) ((4*b) • spatialCovector (Pi.single l 1))
      (cartesianDomain D) ![t,0,0])
    (hdivA : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (Ω (cartesianOrbitPoint p)-(1+a*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0])
    (hdivB : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (cartesianRadiusRatio r p^2-(1+(2*b)*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0]) :
    cartesianSecondJet D Ω r ![t,0,0] = centreQuadraticJet a b := by
  funext k l i j
  have H := cartesianMetric_second_of_coefficients hE hp hA hB haxis hAl hBl hdivA hdivB
    (Pi.single i 1) (Pi.single j 1) l
  change fderivWithin ℝ
    (fun p => fderivWithin ℝ (fun q => cartesianMetric Ω r q (Pi.single i 1) (Pi.single j 1))
      (cartesianDomain D) p (Pi.single l 1)) (cartesianDomain D) ![t,0,0] (Pi.single k 1) = _
  rw [H.fderivWithin (hE _ hp)]
  exact quadraticMetric_covector_eval a b k l i j

end CriticalCollapse.Riasm275.MetricBridge
