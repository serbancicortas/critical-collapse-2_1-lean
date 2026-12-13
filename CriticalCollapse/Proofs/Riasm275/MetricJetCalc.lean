module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitDifferential

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Asymptotics

/-- Paper L751 transformed to Cartesian coordinates: the spatial
covector associated to a fixed tangent vector. -/
noncomputable def spatialCovector (X : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  X 1 • ContinuousLinearMap.proj 1+X 2 • ContinuousLinearMap.proj 2

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the product
of two spatial coordinate linear forms has its actual constant second
partial on any domain with unique differentials. -/
theorem spatialProduct_second_partial {E : Set (Fin 3 → ℝ)} (hE : UniqueDiffOn ℝ E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (X Y Z : Fin 3 → ℝ) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => fderivWithin ℝ (fun z => spatialCovector X z*spatialCovector Y z) E q Z)
      (spatialCovector Y Z • spatialCovector X+spatialCovector X Z • spatialCovector Y) E p := by
  have he : EqOn
      (fun q => fderivWithin ℝ (fun z => spatialCovector X z*spatialCovector Y z) E q Z)
      (fun q => spatialCovector X q*spatialCovector Y Z+spatialCovector Y q*spatialCovector X Z) E := by
    intro q hq
    dsimp only
    have H := ((spatialCovector X).hasFDerivWithinAt.mul
      (spatialCovector Y).hasFDerivWithinAt).fderivWithin (hE q hq)
    change fderivWithin ℝ (⇑(spatialCovector X) * ⇑(spatialCovector Y)) E q Z = _
    rw [H]
    simp
  have H := (((spatialCovector X).hasFDerivAt.mul_const (spatialCovector Y Z)).add
    ((spatialCovector Y).hasFDerivAt.mul_const (spatialCovector X Z))).hasFDerivWithinAt (s := E) (x := p)
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => spatialCovector X q*spatialCovector Y Z+spatialCovector Y q*spatialCovector X Z)
      (spatialCovector Y Z • spatialCovector X+spatialCovector X Z • spatialCovector Y) E p := by
    convert H using 1
  exact HH.congr he (he hp)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a zero first
jet times a continuous coefficient has zero first jet, even when the
coefficient has no differential on the axis. -/
theorem zero_derivative_mul_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f g : E → ℝ} {p : E}
    (hf : HasFDerivWithinAt (𝕜 := ℝ) f 0 S p) (hval : f p = 0)
    (hg : ContinuousWithinAt g S p) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun q => f q*g q) 0 S p := by
  have h := hf.isLittleO
  simp only [zero_apply,sub_zero,hval] at h
  have H := h.norm_right.mul_isBigO (hg.tendsto.isBigO_one ℝ)
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  simp only [zero_apply,sub_zero,hval,zero_mul]
  exact isLittleO_norm_right.mp (by simpa only [mul_one] using H)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): squaring a
unit-valued scalar coefficient with zero first jet doubles its actual
second partial, using only differentiability within its domain. -/
theorem square_second_partial {E : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → ℝ}
    {p Z : Fin 3 → ℝ} {L : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hE : UniqueDiffOn ℝ E) (hd : DifferentiableOn ℝ f E) (hp : p ∈ E)
    (hv : f p = 1) (hf : HasFDerivWithinAt (𝕜 := ℝ) f 0 E p)
    (hpartial : HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => fderivWithin ℝ f E q Z) L E p) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => fderivWithin ℝ (fun z => f z^2) E q Z) ((2 : ℝ) • L) E p := by
  have hfirst := hf.fderivWithin (hE p hp)
  have H := (hf.mul hpartial).const_mul 2
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => 2*(f q*fderivWithin ℝ f E q Z)) ((2 : ℝ) • L) E p := by
    convert H using 1; simp [hv,hfirst]
  have he : EqOn (fun q => fderivWithin ℝ (fun z => f z^2) E q Z)
      (fun q => 2*(f q*fderivWithin ℝ f E q Z)) E := by
    intro q hq
    dsimp only
    rw [((hd q hq).hasFDerivWithinAt.pow 2).fderivWithin (hE q hq)]
    simp
    ring
  exact HH.congr he (he hp)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the regular
Cartesian radial quadratic polynomial has its expected first jet. -/
theorem quadraticCartesian_hasFDeriv (b : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => 1+b*(q 1^2+q 2^2))
      ((2*b) • (p 1 • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
        p 2 • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) p := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2) p := hasFDerivAt_apply 2 p
  have H := (((h1.pow 2).add (h2.pow 2)).const_mul b).const_add 1
  convert H using 1
  apply ContinuousLinearMap.ext
  intro Z
  simp
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): each first
partial of the radial quadratic polynomial has its constant differential. -/
theorem quadraticCartesian_partial_hasFDeriv (b : ℝ) (l : Fin 3) (p : Fin 3 → ℝ) :
    HasFDerivAt (𝕜 := ℝ)
      (fun q : Fin 3 → ℝ => 2*b*(q 1*(Pi.single l 1 : Fin 3 → ℝ) 1+
        q 2*(Pi.single l 1 : Fin 3 → ℝ) 2))
      ((2*b) • ((Pi.single l 1 : Fin 3 → ℝ) 1 •
          (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
        (Pi.single l 1 : Fin 3 → ℝ) 2 •
          (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) p := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2) p := hasFDerivAt_apply 2 p
  convert ((h1.mul_const ((Pi.single l 1 : Fin 3 → ℝ) 1)).add
    (h2.mul_const ((Pi.single l 1 : Fin 3 → ℝ) 2))).const_mul (2*b) using 1

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): adding a
radial quadratic polynomial to a remainder with zero second partial
identifies the actual second partial of the sum on its original domain. -/
theorem quadraticShift_second_partial {E : Set (Fin 3 → ℝ)} {f Q : (Fin 3 → ℝ) → ℝ}
    {t b : ℝ} (hE : UniqueDiffOn ℝ E) (hQ : DifferentiableOn ℝ Q E)
    (hp : ![t,0,0] ∈ E)
    (he : EqOn f (fun p => Q p+(1+b*(p 1^2+p 2^2))) E)
    (l : Fin 3)
    (hpartial : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ Q E p (Pi.single l 1)) 0 E ![t,0,0]) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ f E p (Pi.single l 1))
      ((2*b) • ((Pi.single l 1 : Fin 3 → ℝ) 1 •
          (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
        (Pi.single l 1 : Fin 3 → ℝ) 2 •
          (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) E ![t,0,0] := by
  have hpart : EqOn (fun p => fderivWithin ℝ f E p (Pi.single l 1))
      (fun p => fderivWithin ℝ Q E p (Pi.single l 1)+
        2*b*(p 1*(Pi.single l 1 : Fin 3 → ℝ) 1+p 2*(Pi.single l 1 : Fin 3 → ℝ) 2)) E := by
    intro p hpd
    dsimp only
    rw [fderivWithin_congr he (he hpd),fderivWithin_fun_add (hE p hpd) (hQ p hpd)
      (quadraticCartesian_hasFDeriv b p).differentiableAt.differentiableWithinAt,
      (quadraticCartesian_hasFDeriv b p).hasFDerivWithinAt.fderivWithin (hE p hpd)]
    simp
    ring
  have H := hpartial.add (quadraticCartesian_partial_hasFDeriv b l ![t,0,0]).hasFDerivWithinAt
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ Q E p (Pi.single l 1)+
        2*b*(p 1*(Pi.single l 1 : Fin 3 → ℝ) 1+p 2*(Pi.single l 1 : Fin 3 → ℝ) 2))
      ((2*b) • ((Pi.single l 1 : Fin 3 → ℝ) 1 •
          (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
        (Pi.single l 1 : Fin 3 → ℝ) 2 •
          (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) E ![t,0,0] := by
    convert H using 1; simp
  exact HH.congr hpart (hpart hp)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): subtracting
the radial quadratic model from a field with that second partial leaves
a zero actual second partial on the same domain. -/
theorem quadraticUnshift_second_partial {E : Set (Fin 3 → ℝ)} {f Q : (Fin 3 → ℝ) → ℝ}
    {t b : ℝ} (hE : UniqueDiffOn ℝ E) (hf : DifferentiableOn ℝ f E)
    (hp : ![t,0,0] ∈ E)
    (he : EqOn Q (fun p => f p-(1+b*(p 1^2+p 2^2))) E)
    (l : Fin 3)
    (hpartial : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ f E p (Pi.single l 1))
      ((2*b) • ((Pi.single l 1 : Fin 3 → ℝ) 1 •
          (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
        (Pi.single l 1 : Fin 3 → ℝ) 2 •
          (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) E ![t,0,0]) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ Q E p (Pi.single l 1)) 0 E ![t,0,0] := by
  have hpart : EqOn (fun p => fderivWithin ℝ Q E p (Pi.single l 1))
      (fun p => fderivWithin ℝ f E p (Pi.single l 1)-
        2*b*(p 1*(Pi.single l 1 : Fin 3 → ℝ) 1+p 2*(Pi.single l 1 : Fin 3 → ℝ) 2)) E := by
    intro p hpd
    dsimp only
    rw [fderivWithin_congr he (he hpd),fderivWithin_fun_sub (hE p hpd) (hf p hpd)
      (quadraticCartesian_hasFDeriv b p).differentiableAt.differentiableWithinAt,
      (quadraticCartesian_hasFDeriv b p).hasFDerivWithinAt.fderivWithin (hE p hpd)]
    simp
    ring
  have H := hpartial.fun_sub (quadraticCartesian_partial_hasFDeriv b l ![t,0,0]).hasFDerivWithinAt
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ f E p (Pi.single l 1)-
        2*b*(p 1*(Pi.single l 1 : Fin 3 → ℝ) 1+p 2*(Pi.single l 1 : Fin 3 → ℝ) 2)) 0 E ![t,0,0] := by
    convert H using 1; simp
  exact HH.congr hpart (hpart hp)

end CriticalCollapse.Riasm275.MetricBridge
