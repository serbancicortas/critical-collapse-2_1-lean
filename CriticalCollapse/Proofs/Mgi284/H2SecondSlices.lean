module

public import CriticalCollapse.Proofs.Mgi284.H2Slices
public import CriticalCollapse.Proofs.Mgi284.H2Uniform

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2`, MASS-GAP L528–530: the second radial derivative
bound holds on each full slice, with exact constant 10 I0+1; all H2a inputs are
proved. This explicit export supplies the sharp-constants compactness step. -/
theorem mgH2_second_slice_bound_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hS2 : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₀,a) ≤ 1 / 2000)
 :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (uB D r u₀,y) ^ 2
    ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2) ≤ 10 * I0 + 1 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (uB D r u₀,y) ^ 2
  let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hE := mgH2_slice_bound_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu hA hAt himp hibulk hebulk hS1 hS2
  have hreg := mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ0 : 0 < δ := hreg.1
  have hδ1 : δ ≤ 1 := hreg.2.1
  have hrs : 0 ≤ r (u₀,a) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le,le_rfl⟩)).1
  have hI : 0 ≤ I0 := intervalIntegral.integral_nonneg hrs (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hη := mgH2_eta_sq_small hδ0 hδ1 hrs hS1
  intro t ht
  have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
  have hbt : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp ht0 ⟨ht.2.le,le_rfl⟩)).1
  have hbrs := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 ht ht.2.le le_rfl
  have hbsq : r (t,a) ^ 2 ≤ r (u₀,a) ^ 2 := by nlinarith
  have hηt : (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ ≤ (1 / 1000000 : ℝ) := by
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbsq (sq_nonneg (2 * |Λ| / δ))) hδ0.le).trans hη
  have hs := mgH2_h2c_slice hΛ hd hρ₀ hm ha ha2 hDp hv ht0
  have hEs := hE t ht
  have hηs := mul_le_mul_of_nonneg_left hηt (by norm_num : (0 : ℝ) ≤ 101)
  change S2 t ≤ (909 / 100 : ℝ) * _ + _ at hs
  change _ ≤ (10001 / 10000 : ℝ) * I0 at hEs
  change S2 t ≤ 10 * I0 + 1
  have hηs' : 101 * (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ ≤ (101 / 1000000 : ℝ) := by
    convert hηs using 1 <;> ring
  nlinarith only [hs,hEs,hηs',hI]

end CriticalCollapse.Mgi284
