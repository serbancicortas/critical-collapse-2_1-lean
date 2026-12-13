module

public import CriticalCollapse.Proofs.Ria279.ImprovedForcing
public import CriticalCollapse.Proofs.Ri211.EnergySlicing
public import CriticalCollapse.Proofs.Ri211.KernelAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191 Ri211 GarfR

/-- Graph node C2PHI-E, E1 Young step (C2PHI-I L166–185): the scalar
wave equation absorbs its linear forcing into the positive dissipation.
The forcing coefficient is exactly 16*C0^2*r^3*Z^2. -/
theorem c2phiE_young {r a b m ru rv F C Z I : ℝ} (hr : 0 < r)
    (hw : 2*r*m+ru*b+rv*a = F)
    (hI : |energyErrorI r a b (ru+1/2) (rv-1/2)| ≤ I)
    (hF : |F| ≤ 4*C*r^2*Z) :
    2*a*m-2*b*m ≤ I+16*C^2*r^3*Z^2 := by
  have hir : r*energyErrorI r a b (ru+1/2) (rv-1/2) =
      -(a-b)*((ru+1/2)*b+(rv-1/2)*a) := by
    unfold energyErrorI
    field_simp
  have hwm := congrArg (fun x : ℝ => (a-b)*x) hw
  have hid : r*(2*a*m-2*b*m)+(a-b)^2/2 =
      r*energyErrorI r a b (ru+1/2) (rv-1/2)+(a-b)*F := by
    nlinarith only [hir,hwm]
  have hYoung : (a-b)*F ≤ F^2+(a-b)^2/4 := by
    nlinarith only [sq_nonneg (F-(a-b)/2)]
  have hI' := mul_le_mul_of_nonneg_left
    ((le_abs_self (energyErrorI r a b (ru+1/2) (rv-1/2))).trans hI) hr.le
  have hF2 := c2phiE_forcing_square hr.le hF
  have hF2' := mul_le_mul_of_nonneg_right hF2 hr.le
  rw [div_mul_cancel₀ _ hr.ne'] at hF2'
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith only [hid,hYoung,hI',hF2',sq_nonneg (a-b)]

/-- Graph node C2PHI-E, E1 area computation (C2PHI-I L201–205): the
actual iterated source triangle integral of a constant is its half-square area. -/
theorem c2phiE_triangle_constant (u v Q : ℝ) :
    (∫ s in u..v, ∫ _t in s..v, Q) = Q*(v-u)^2/2 := by
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  calc
    (∫ s in u..v, (v-s)*Q) = (∫ s in u..v, v-s)*Q := intervalIntegral.integral_mul_const _ _
    _ = Q*(v-u)^2/2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => v) (g := fun s : ℝ => s) intervalIntegrable_const (continuous_id.intervalIntegrable u v),
        intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring

/-- Graph node C2PHI-E, E1 slicing (C2PHI-I L166–185,L201–213):
integrate a continuous Young majorant and slice the two quadratic null
fluxes. B is supplied by the genuine finite supremum; this is an internal
integration lemma, not an additional node-root hypothesis. -/
theorem c2phiE_integrated_majorant {D : Set (ℝ × ℝ)} {u v k Q B : ℝ}
    (huv : u ≤ v) (hk : 0 ≤ k) {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0)
    (hEB : ∀ q ∈ centreTriangle u v, energy D f q ≤ B)
    (hpoint : ∀ q ∈ centreTriangle u v,
      partialV D (fun p => (partialU D f p)^2) q-
        partialU D (fun p => (partialV D f p)^2) q ≤
          k*((partialU D f q)^2+(partialV D f q)^2)+Q) :
    energy D f (u,v) ≤ 2*k*(v-u)*B+Q*(v-u)^2/2 := by
  let J := fun q => partialV D (fun p => (partialU D f p)^2) q-
    partialU D (fun p => (partialV D f p)^2) q
  let density := fun q => (partialU D f q)^2+(partialV D f q)^2
  have hA : ContDiffOn ℝ 1 (fun q => (partialU D f q)^2) D :=
    (contDiffOn_partialU (n := 1) hf hD).pow 2
  have hB : ContDiffOn ℝ 1 (fun q => (partialV D f q)^2) D :=
    (contDiffOn_partialV (n := 1) hf hD).pow 2
  have hJ : ContinuousOn J (centreTriangle u v) :=
    ((contDiffOn_partialV (n := 0) hA hD).continuousOn.sub
      (contDiffOn_partialU (n := 0) hB hD).continuousOn).mono hsub
  have hd : ContinuousOn density (centreTriangle u v) :=
    (((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2).add
      ((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2)).mono hsub
  have hh := riaEs_triangle_mono huv hJ ((continuousOn_const.mul hd).add continuousOn_const) hpoint
  change (∫ s in u..v, ∫ t in s..v, J (s,t)) ≤
    (∫ s in u..v, ∫ t in s..v, k*density (s,t)+Q) at hh
  rw [riaEs_triangle_add huv (f := fun q => k*density q) (g := fun _ => Q)
      (continuousOn_const.mul hd) continuousOn_const,
    riaEs_triangle_const_mul,c2phiE_triangle_constant] at hh
  have hden := riaEs_density_integral huv hD hf hsub hEB
  have hm := mul_le_mul_of_nonneg_left hden hk
  rw [← riaIe_energy_divergence hD hf huv hsub hz] at hh
  change energy D f (u,v) ≤ _ at hh
  nlinarith only [hh,hm]

end CriticalCollapse.Ria279
