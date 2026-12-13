module

public import CriticalCollapse.Proofs.Riasm275.MetricSecondLinear
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianJetAssembly

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756): the
actual second partial of the radial quadratic polynomial is constant
throughout any chart domain with unique differentials. -/
theorem quadraticCartesian_second_eval {E : Set (Fin 3 → ℝ)} (hE : UniqueDiffOn ℝ E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (b : ℝ) (k l : Fin 3) :
    fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z : Fin 3 → ℝ => 1+b*(z 1^2+z 2^2)) E q (Pi.single l 1)) E p (Pi.single k 1) =
      2*b*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
        (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2) := by
  have he : EqOn (fun q => fderivWithin ℝ
      (fun z : Fin 3 → ℝ => 1+b*(z 1^2+z 2^2)) E q (Pi.single l 1))
      (fun q => 2*b*(q 1*(Pi.single l 1 : Fin 3 → ℝ) 1+q 2*(Pi.single l 1 : Fin 3 → ℝ) 2)) E := by
    intro q hq
    dsimp only
    rw [(quadraticCartesian_hasFDeriv b q).hasFDerivWithinAt.fderivWithin (hE q hq)]
    simp
    ring
  rw [fderivWithin_congr he (he hp),
    (quadraticCartesian_partial_hasFDeriv b l p).hasFDerivWithinAt.fderivWithin (hE p hp)]
  simp
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
the explicit regular quadratic metric polynomial has exactly the
centreQuadraticJet at every point of its chart domain. -/
theorem quadraticMetric_second_eval {E : Set (Fin 3 → ℝ)} (hE : UniqueDiffOn ℝ E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (a b : ℝ) (k l i j : Fin 3) :
    let X : Fin 3 → ℝ := Pi.single i 1
    let Y : Fin 3 → ℝ := Pi.single j 1
    let P := fun p : Fin 3 → ℝ =>
      -(1+a*(p 1^2+p 2^2))*X 0*Y 0+
        (1+(2*b)*(p 1^2+p 2^2))*(X 1*Y 1+X 2*Y 2)+
        (a-2*b)*spatialCovector X p*spatialCovector Y p
    fderivWithin ℝ (fun q => fderivWithin ℝ P E q (Pi.single l 1)) E p (Pi.single k 1) =
      centreQuadraticJet a b k l i j := by
  let X : Fin 3 → ℝ := Pi.single i 1
  let Y : Fin 3 → ℝ := Pi.single j 1
  let A := fun p : Fin 3 → ℝ => 1+a*(p 1^2+p 2^2)
  let B := fun p : Fin 3 → ℝ => 1+(2*b)*(p 1^2+p 2^2)
  let P := fun p : Fin 3 → ℝ => spatialCovector X p*spatialCovector Y p
  have hA : ContDiff ℝ 2 A := by dsimp [A]; fun_prop
  have hB : ContDiff ℝ 2 B := by dsimp [B]; fun_prop
  have hP : ContDiff ℝ 2 P := by dsimp [P]; fun_prop
  have hdA : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ A E q (Pi.single l 1)) E p :=
    (hA.contDiffWithinAt.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp).differentiableWithinAt one_ne_zero
  have hdB : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ B E q (Pi.single l 1)) E p :=
    (hB.contDiffWithinAt.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp).differentiableWithinAt one_ne_zero
  have hdP := (spatialProduct_second_partial hE hp X Y (Pi.single l 1)).differentiableWithinAt
  have he : EqOn (fun p => -A p*X 0*Y 0+B p*(X 1*Y 1+X 2*Y 2)+(a-2*b)*spatialCovector X p*spatialCovector Y p)
      (fun p => (-X 0*Y 0)*A p+(X 1*Y 1+X 2*Y 2)*B p+(0 : ℝ)+(a-2*b)*P p) E := by
    intro q _; dsimp only [P]; ring
  have hd0 : DifferentiableWithinAt ℝ
      (fun q => fderivWithin ℝ (fun _ : Fin 3 → ℝ => (0 : ℝ)) E q (Pi.single l 1)) E p := by
    simp only [fderivWithin_const_apply,zero_apply]
    exact differentiableWithinAt_const _
  have H := cartesianSecond_linear_eval hE
    (hA.differentiable (by norm_num)).differentiableOn
    (hB.differentiable (by norm_num)).differentiableOn (differentiableOn_const 0)
    (hP.differentiable (by norm_num)).differentiableOn he hp (Pi.single k 1) (Pi.single l 1)
    hdA hdB hd0 hdP
  change fderivWithin ℝ (fun q => fderivWithin ℝ
    (fun p => -A p*X 0*Y 0+B p*(X 1*Y 1+X 2*Y 2)+(a-2*b)*spatialCovector X p*spatialCovector Y p)
    E q (Pi.single l 1)) E p (Pi.single k 1) = _
  rw [H]
  dsimp only [A,B,P]
  rw [quadraticCartesian_second_eval hE hp a k l,
    quadraticCartesian_second_eval hE hp (2*b) k l]
  simp only [fderivWithin_const_apply,zero_apply,add_zero]
  rw [(spatialProduct_second_partial hE hp X Y (Pi.single l 1)).fderivWithin (hE p hp)]
  rw [← quadraticMetric_covector_eval a b k l i j]
  simp [spatialCovector,X,Y]
  ring

end CriticalCollapse.Riasm275.MetricBridge
