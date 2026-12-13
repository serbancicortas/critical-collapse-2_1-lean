module

public import CriticalCollapse.Proofs.Mgi284.H2ErrorSum

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L497–516: all three coefficients,
the three bulk bounds BB, and the complete four-error kappa sum in source order.
Only the inherited MG-H1-IMP predecessor clauses remain as explicit inputs. -/
theorem mgH2CoeffKappa_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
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
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)))
    let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
    let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
    let gam := bondiGam D Ω r a
    let nw := nullDerivative U gb w
    let e1 := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
    let e2 := fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2
    let e3 := fun q : ℝ × ℝ => (gb q - 1) * nw q * partialV U w q
    let e4 := fun q : ℝ × ℝ => X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
    let I := fun f : ℝ × ℝ → ℝ => ∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, f (s,y)
    (∀ t ∈ Icc u₀ u₁, ∀ b ∈ Ioc 0 (rad (uB D r t) r₁),
      |partialU U gam (uB D r t,b)| ≤ c1 * b ^ (ρ / 2) * E ∧
      |partialU U (partialV U gb) (uB D r t,b)| ≤ |Λ| * c1 * b ^ (1 + ρ / 2) * E ∧
      |partialU U gb (uB D r t,b)| ≤ |Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E) ∧
    (I (fun q => q.2 * partialV U w q ^ 2) ≤ 2 * r (u₀,a) * E ^ 2) ∧
    (I (fun q => q.2 * nw q ^ 2) ≤ r (u₀,a) * E ^ 2) ∧
    (I (fun q => q.2 ^ (1 + 2 * ρ)) ≤ r (u₀,a) ^ (3 + 2 * ρ)) ∧
    |I e1| + |I e2| + |I e3| + |I e4| ≤ 42 * W * r (u₀,a) ^ 2 * E ^ 2 ∧
      42 * W * r (u₀,a) ^ 2 * E ^ 2 ≤ (21 / 1000000 : ℝ) * E ^ 2 := by
  dsimp only
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  refine ⟨mgH2_coefficients_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hr₁ h01 h1a h1v,
    ?_,?_,?_,mgH2_error_sum_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hibulk hebulk hS1 hS2 hr₁ h01 h1a h1v⟩
  · simpa only [Real.sq_sqrt hEn] using mgH2_bulk_wr_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  · simpa only [Real.sq_sqrt hEn] using mgH2_bulk_nw_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  · exact mgH2_bulk_power_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v (by norm_num : (0 : ℝ) ≤ 1 / 100)

end CriticalCollapse.Mgi284
