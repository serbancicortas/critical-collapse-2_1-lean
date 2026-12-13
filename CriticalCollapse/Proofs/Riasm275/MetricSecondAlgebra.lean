module

public import CriticalCollapse.Proofs.Riasm275.MetricJetCalc

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756): adding
the radial quadratic polynomial adds its constant actual second partial
at every chart point where the remainder first partial is differentiable. -/
theorem quadraticShift_second_eval {E : Set (Fin 3 → ℝ)} {f Q : (Fin 3 → ℝ) → ℝ}
    {b : ℝ} (hE : UniqueDiffOn ℝ E) (hQ : DifferentiableOn ℝ Q E)
    {p : Fin 3 → ℝ} (hp : p ∈ E)
    (he : EqOn f (fun p => Q p+(1+b*(p 1^2+p 2^2))) E) (k l : Fin 3)
    (hpartial : DifferentiableWithinAt ℝ
      (fun p => fderivWithin ℝ Q E p (Pi.single l 1)) E p) :
    fderivWithin ℝ (fun q => fderivWithin ℝ f E q (Pi.single l 1)) E p (Pi.single k 1) =
      fderivWithin ℝ (fun q => fderivWithin ℝ Q E q (Pi.single l 1)) E p (Pi.single k 1)+
        2*b*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
          (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2) := by
  have hfirst : EqOn (fun q => fderivWithin ℝ f E q (Pi.single l 1))
      (fun q => fderivWithin ℝ Q E q (Pi.single l 1)+
        2*b*(q 1*(Pi.single l 1 : Fin 3 → ℝ) 1+q 2*(Pi.single l 1 : Fin 3 → ℝ) 2)) E := by
    intro q hq
    dsimp only
    rw [fderivWithin_congr he (he hq)]
    rw [fderivWithin_fun_add (hE q hq) (hQ q hq)
      (quadraticCartesian_hasFDeriv b q).differentiableAt.differentiableWithinAt,
      (quadraticCartesian_hasFDeriv b q).hasFDerivWithinAt.fderivWithin (hE q hq)]
    simp
    ring
  have HH := (hpartial.hasFDerivWithinAt.add
    (quadraticCartesian_partial_hasFDeriv b l p).hasFDerivWithinAt).congr hfirst (hfirst hp)
  rw [HH.fderivWithin (hE p hp)]
  simp
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815): the actual
second Cartesian directional partial obeys the product rule, using
within-domain first derivatives and their actual differentials. -/
theorem cartesianSecond_product_eval {E : Set (Fin 3 → ℝ)} {f g : (Fin 3 → ℝ) → ℝ}
    (hE : UniqueDiffOn ℝ E) (hf : DifferentiableOn ℝ f E) (hg : DifferentiableOn ℝ g E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (W Z : Fin 3 → ℝ)
    (hdf : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ f E q Z) E p)
    (hdg : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ g E q Z) E p) :
    fderivWithin ℝ (fun q => fderivWithin ℝ (fun z => f z*g z) E q Z) E p W =
      fderivWithin ℝ (fun q => fderivWithin ℝ f E q Z) E p W*g p+
      fderivWithin ℝ f E p Z*fderivWithin ℝ g E p W+
      fderivWithin ℝ f E p W*fderivWithin ℝ g E p Z+
      f p*fderivWithin ℝ (fun q => fderivWithin ℝ g E q Z) E p W := by
  have he : EqOn (fun q => fderivWithin ℝ (fun z => f z*g z) E q Z)
      (fun q => fderivWithin ℝ f E q Z*g q+f q*fderivWithin ℝ g E q Z) E := by
    intro q hq
    dsimp only
    have H := ((hf q hq).hasFDerivWithinAt.mul (hg q hq).hasFDerivWithinAt).fderivWithin (hE q hq)
    change fderivWithin ℝ (fun z => f z*g z) E q = _ at H
    rw [H]
    simp
    ring
  have Hd := ((hdf.hasFDerivWithinAt.mul (hg p hp).hasFDerivWithinAt).add
    ((hf p hp).hasFDerivWithinAt.mul hdg.hasFDerivWithinAt)).congr he (he hp)
  rw [Hd.fderivWithin (hE p hp)]
  simp
  ring

end CriticalCollapse.Riasm275.MetricBridge
