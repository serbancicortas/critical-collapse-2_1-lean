module

public import CriticalCollapse.Proofs.RiEps.FrameActualCoefficients
public import CriticalCollapse.Proofs.RiEps.FramePolynomialBounds
public import CriticalCollapse.Proofs.RiEps.FrameWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): every actual
coordinate derivative through total order three has the common cubic
majorant of the ordered null/radial frame derivatives. Coefficient
corrections are derived from its ordered derivatives through order two;
no coordinate derivative or commutator bound is assumed. -/
theorem bondiFrame_actual_coordinate_bound
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hclosure : B ⊆ closure (interior B))
    (hb : ContDiffOn ℝ 2 b B) (hf : ContDiffOn ℝ 3 f B)
    {p : ℝ × ℝ} (hp : p ∈ B) {M : ℝ} (hM : 1 ≤ M) (hb0 : |b p| ≤ 1) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    (∀ a j : ℕ, a+j ≤ 2 → 0 < a+j →
      |((partialV B)^[a] (N^[j] b)) p| ≤ M) →
    (∀ a j : ℕ, a+j ≤ 3 →
      |((partialV B)^[a] (N^[j] f)) p| ≤ M) →
    ∀ a j : ℕ, a+j ≤ 3 →
      |((partialV B)^[a] ((partialU B)^[j] f)) p| ≤ 64*M^3 := by
  intro N hcoeff hframe
  let K := fun q => partialU B b q+b q*partialV B b q
  let J := fun q => partialU B K q+K q*partialV B b q+
    (b q)^2*partialV B (partialV B b) q
  have hd : |partialV B b p| ≤ M := hcoeff 1 0 (by norm_num) (by norm_num)
  have hdd : |partialV B (partialV B b) p| ≤ M := hcoeff 2 0 (by norm_num) (by norm_num)
  have hn : |N b p| ≤ M := hcoeff 0 1 (by norm_num) (by norm_num)
  have hdn : |partialV B (N b) p| ≤ M := hcoeff 1 1 (by norm_num) (by norm_num)
  have hnn : |N (N b) p| ≤ M := hcoeff 0 2 (by norm_num) (by norm_num)
  have h10 : |partialV B f p| ≤ M := hframe 1 0 (by norm_num)
  have h20 : |partialV B (partialV B f) p| ≤ M := hframe 2 0 (by norm_num)
  have h30 : |partialV B (partialV B (partialV B f)) p| ≤ M := hframe 3 0 (by norm_num)
  have h01 : |N f p| ≤ M := hframe 0 1 (by norm_num)
  have h11 : |partialV B (N f) p| ≤ M := hframe 1 1 (by norm_num)
  have h21 : |partialV B (partialV B (N f)) p| ≤ M := hframe 2 1 (by norm_num)
  have h02 : |N (N f) p| ≤ M := hframe 0 2 (by norm_num)
  have h12 : |partialV B (N (N f)) p| ≤ M := hframe 1 2 (by norm_num)
  have h03 : |N (N (N f)) p| ≤ M := hframe 0 3 (by norm_num)
  have hk := bondiFrame_actual_coefficient_bounds hB hclosure hb hp hM hb0 hd hdd hn hdn hnn
  change |K p| ≤ 3*M ∧ |partialV B K p| ≤ 5*M^2 ∧ |J p| ≤ 16*M^2 at hk
  obtain ⟨H1,H2,H3,H4,H5,H6⟩ := bondiFrame_coordinate_polynomials_bound hM hb0 hd hdd
    hk.1 hk.2.1 hk.2.2 h10 h20 h30 h01 h11 h21 h02 h12 h03
  have hC01 : |partialU B f p| ≤ 64*M^3 := by
    have he : partialU B f p = N f p+b p*partialV B f p := by dsimp only [N]; ring
    rw [he]
    exact H1
  have hC11 : |partialV B (partialU B f) p| ≤ 64*M^3 := by
    rw [(bondiFrame_actual_radial hB hb hf hp).1]
    exact H2
  have hC21 : |partialV B (partialV B (partialU B f)) p| ≤ 64*M^3 := by
    rw [(bondiFrame_actual_radial hB hb hf hp).2]
    exact H3
  have hC02 : |partialU B (partialU B f) p| ≤ 64*M^3 := by
    rw [bondiFrame_actual_second hB hclosure (hb.of_le (by norm_num)) (hf.of_le (by norm_num)) hp]
    exact H4
  have hC12 : |partialV B (partialU B (partialU B f)) p| ≤ 64*M^3 := by
    rw [bondiFrame_actual_second_radial hB hclosure hb hf hp]
    exact H5
  have hC03 : |partialU B (partialU B (partialU B f)) p| ≤ 64*M^3 := by
    rw [bondiFrame_actual_third hB hclosure hb hf hp]
    exact H6
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hM2 : M ≤ M^2 := by nlinarith only [mul_nonneg hM0 (sub_nonneg.mpr hM)]
  have hM3 : M^2 ≤ M^3 := by
    nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  have hbound : M ≤ 64*M^3 := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]
  intro a j haj
  have ha : a ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  interval_cases j
  · exact (hframe a 0 haj).trans hbound
  · have ha2 : a ≤ 2 := by omega
    interval_cases a
    · exact hC01
    · exact hC11
    · exact hC21
  · have ha1 : a ≤ 1 := by omega
    interval_cases a
    · exact hC02
    · exact hC12
  · have ha0 : a = 0 := by omega
    subst a
    exact hC03

/-- Graph node RIE-BCU ( §4): the common
frame majorant gives the registered U^-9 X^(3s+9) coordinate weight,
with the explicit coefficient fixed before fields, domain and scales. -/
theorem bondiFrame_actual_coordinate_weighted (C : ℝ) (hC : 1 ≤ C) :
    ∀ {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ B → B ⊆ closure (interior B) →
      ContDiffOn ℝ 2 b B → ContDiffOn ℝ 3 f B →
      ∀ {p : ℝ × ℝ}, p ∈ B → ∀ {U X s : ℝ},
      0 < U → U ≤ 1 → 1 ≤ X → 0 ≤ s → |b p| ≤ 1 →
      let M := C*U^(-3:ℝ)*X^(s+3)
      let N := fun g q => partialU B g q-b q*partialV B g q
      (∀ a j : ℕ, a+j ≤ 2 → 0 < a+j →
        |((partialV B)^[a] (N^[j] b)) p| ≤ M) →
      (∀ a j : ℕ, a+j ≤ 3 →
        |((partialV B)^[a] (N^[j] f)) p| ≤ M) →
      ∀ a j : ℕ, a+j ≤ 3 →
        |((partialV B)^[a] ((partialU B)^[j] f)) p| ≤
          (64*C^3)*U^(-9:ℝ)*X^(3*s+9) := by
  intro B b f hB hclosure hb hf p hp U X s hU hU1 hX hs hb0 M N hcoeff hframe a j haj
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hUinv : 1 ≤ U^(-3:ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hU hU1
      (show (-3:ℝ) ≤ 0 by norm_num)
  have hXp : 1 ≤ X^(s+3) := Real.one_le_rpow hX (by linarith only [hs])
  have hM : 1 ≤ M := by
    have hh : 1 ≤ C*U^(-3:ℝ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hUinv),hC,hUinv]
    change 1 ≤ (C*U^(-3:ℝ))*X^(s+3)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hXp),hh,hXp]
  have H := bondiFrame_actual_coordinate_bound hB hclosure hb hf hp hM hb0 hcoeff hframe a j haj
  calc
    _ ≤ 64*M^3 := H
    _ = (64*C^3)*U^(-9:ℝ)*X^(3*s+9) := by
      rw [bondiFrame_cubic_weight hU hX0]
      ring

end CriticalCollapse.RiEps
