module

public import CriticalCollapse.Proofs.Riasm275.MetricSecondAlgebra
public import CriticalCollapse.Proofs.Riasm275.MetricBoundedLimit
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianFactor

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the first
jet of the squared-radius remainder has a cancellation-preserving
normalized formula in the normalized-radius remainder. -/
theorem squareRemainder_first_divided_eval {E : Set (Fin 3 → ℝ)} {N Q : (Fin 3 → ℝ) → ℝ} {b : ℝ}
    (hE : UniqueDiffOn ℝ E) (hN : DifferentiableOn ℝ N E) (hQ : DifferentiableOn ℝ Q E)
    (he : EqOn N (fun p => Q p+(1+b*(p 1^2+p 2^2))) E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (l : Fin 3) :
    fderivWithin ℝ (fun p => N p^2-(1+(2*b)*(p 1^2+p 2^2))) E p (Pi.single l 1)/cartesianRadius p =
      2*N p*(fderivWithin ℝ Q E p (Pi.single l 1)/cartesianRadius p)+
        4*b*(N p-1)*radialProjection p (Pi.single l 1) := by
  have HN := ((hQ p hp).hasFDerivWithinAt.add
    (quadraticCartesian_hasFDeriv b p).hasFDerivWithinAt).congr he (he hp)
  have hfirst := congrArg (fun L => L (Pi.single l 1)) (HN.fderivWithin (hE p hp))
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply] at hfirst
  have Hd := (((hN p hp).hasFDerivWithinAt.pow 2).fun_sub
    (quadraticCartesian_hasFDeriv (2*b) p).hasFDerivWithinAt).fderivWithin (hE p hp)
  rw [Hd]
  simp only [sub_apply,smul_apply,smul_eq_mul]
  rw [hfirst]
  simp [radialProjection,div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): squaring
a normalized radius with the proved second-jet and divided-remainder
limits preserves the required quadratic residual limits. All inputs
are explicit analytic helper inputs, not added source premises. -/
theorem squareRemainder_limits {E : Set (Fin 3 → ℝ)} {N Q : (Fin 3 → ℝ) → ℝ} {b t : ℝ}
    (hE : UniqueDiffOn ℝ E) (hN : DifferentiableOn ℝ N E) (hQ : DifferentiableOn ℝ Q E)
    (he : EqOn N (fun p => Q p+(1+b*(p 1^2+p 2^2))) E)
    (hOff : ∀ p ∈ E, cartesianRadius p ≠ 0 → ContDiffWithinAt ℝ 2 N E p)
    (hN0 : Tendsto N (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 1))
    (hN1 : ∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ N E p (Pi.single l 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hN2 : ∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
      (fun q => fderivWithin ℝ N E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0])
      (𝓝 (2*b*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
        (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2))))
    (hQ0 : Tendsto (fun p => Q p/cartesianRadius p^2)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hQ1 : ∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ Q E p (Pi.single l 1)/cartesianRadius p)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0)) :
    let R := fun p => N p^2-(1+(2*b)*(p 1^2+p 2^2))
    let L := 𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]
    Tendsto (fun p => R p/cartesianRadius p^2) L (𝓝 0) ∧
      (∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ R E p (Pi.single l 1)/cartesianRadius p) L (𝓝 0)) ∧
      (∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
        (fun q => fderivWithin ℝ R E q (Pi.single l 1)) E p (Pi.single k 1)) L (𝓝 0)) := by
  let R := fun p => N p^2-(1+(2*b)*(p 1^2+p 2^2))
  let L := 𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]
  have hρcont : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
  have hρ : Tendsto cartesianRadius L (𝓝 0) := by
    simpa [cartesianRadius] using
      (hρcont.continuousAt (x := ![t,0,0])).tendsto.mono_left nhdsWithin_le_nhds
  have hρ2 : Tendsto (fun p => cartesianRadius p^2) L (𝓝 0) := by simpa using hρ.pow 2
  have hP0 : Tendsto (fun p => 1+b*cartesianRadius p^2) L (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hρ2.const_mul b)
  have hP : ContDiff ℝ 2 (fun p : Fin 3 → ℝ => 1+(2*b)*(p 1^2+p 2^2)) := by fun_prop
  have hR : DifferentiableOn ℝ R E := (hN.fun_pow 2).fun_sub
    (hP.differentiable (by norm_num)).differentiableOn
  refine ⟨?_,?_,?_⟩
  · have HH := (hQ0.mul (hN0.add hP0)).add (hρ2.const_mul (b^2))
    simp only [zero_mul,mul_zero,zero_add] at HH
    apply HH.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hNp := he hp.1
    change N p = Q p+(1+b*(p 1^2+p 2^2)) at hNp
    rw [← cartesianRadius_sq] at hNp
    rw [hNp,← cartesianRadius_sq]
    field_simp [hp.2]
    ring
  · intro l
    have HH1 := (hN0.mul (hQ1 l)).const_mul 2
    have HH2 := (tendsto_zero_mul_bounded (by simpa using hN0.sub_const 1)
      (Filter.Eventually.of_forall (fun p => radialProjection_basis_bound p l))).const_mul (4*b)
    have HH := HH1.add HH2
    simp only [mul_zero,zero_add] at HH
    apply HH.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have H := squareRemainder_first_divided_eval hE hN hQ he hp.1 l
    rw [H]
    ring
  · intro k l
    let C := 2*b*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
      (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2)
    have Hprod := ((((hN2 k l).mul hN0).add ((hN1 l).mul (hN1 k))).add
      ((hN1 k).mul (hN1 l))).add (hN0.mul (hN2 k l))
    have Hsq : Tendsto (fun p => fderivWithin ℝ
        (fun q => fderivWithin ℝ (fun z => N z^2) E q (Pi.single l 1)) E p (Pi.single k 1)) L (𝓝 (2*C)) := by
      change Tendsto _ L (𝓝 (C*1+0*0+0*0+1*C)) at Hprod
      have hc : C*1+0*0+0*0+1*C = 2*C := by ring
      rw [hc] at Hprod
      apply Hprod.congr'
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hd : DifferentiableWithinAt ℝ
          (fun q => fderivWithin ℝ N E q (Pi.single l 1)) E p :=
        ((hOff p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
          (by norm_num) hp.1).differentiableWithinAt one_ne_zero
      simpa only [pow_two] using (cartesianSecond_product_eval hE hN hN hp.1
        (Pi.single k 1) (Pi.single l 1) hd hd).symm
    have HH := Hsq.sub_const (2*C)
    simp only [sub_self] at HH
    apply HH.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hROff : ContDiffWithinAt ℝ 2 R E p := ((hOff p hp.1 hp.2).pow 2).sub hP.contDiffWithinAt
    have hd : DifferentiableWithinAt ℝ
        (fun q => fderivWithin ℝ R E q (Pi.single l 1)) E p :=
      (hROff.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
        (by norm_num) hp.1).differentiableWithinAt one_ne_zero
    have heR : EqOn (fun p => N p^2) (fun p => R p+(1+(2*b)*(p 1^2+p 2^2))) E := by
      intro p _; dsimp only [R]; ring
    have H := quadraticShift_second_eval hE hR hp.1 heR k l hd
    rw [H]
    dsimp only [C]
    ring

end CriticalCollapse.Riasm275.MetricBridge
