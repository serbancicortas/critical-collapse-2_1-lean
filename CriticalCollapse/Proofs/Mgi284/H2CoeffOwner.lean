module

public import CriticalCollapse.Proofs.Mgi284.H2CoeffKappa
public import CriticalCollapse.Proofs.Mgi284.H2InheritedImp
public import CriticalCollapse.Proofs.Mgi284.Shrink2

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L465–516: for any S2 cone
inside the original S1 cone, derive the inherited improved estimates with the
original A,Ã and prove all coefficient, BB and kappa-sum clauses directly. -/
theorem mgH2CoeffKappa {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      (∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000)
    {u₂ : ℝ} (hu₂ : u₂ ∈ Ico u₀ a)
    (hS2 : r (u₂,a) ≤ δ ^ 2 * (1 / 100 : ℝ) /
      (2000 * (1 + |Λ|) * (A + At + 1) ^ 2))
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₂,a)))
    {u₁ : ℝ} (h21 : u₂ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv ⟨hu.1.trans hu₂.1,hu₂.2⟩ r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₂
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu₂0 s label
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₂ a)))
    let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
    let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
    let gam := bondiGam D Ω r a
    let nw := nullDerivative U gb w
    let e1 := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
    let e2 := fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2
    let e3 := fun q : ℝ × ℝ => (gb q - 1) * nw q * partialV U w q
    let e4 := fun q : ℝ × ℝ => X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
    let I := fun f : ℝ × ℝ → ℝ => ∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, f (s,y)
    (∀ t ∈ Icc u₂ u₁, ∀ b ∈ Ioc 0 (rad (uB D r t) r₁),
      |partialU U gam (uB D r t,b)| ≤ c1 * b ^ (ρ / 2) * E ∧
      |partialU U (partialV U gb) (uB D r t,b)| ≤ |Λ| * c1 * b ^ (1 + ρ / 2) * E ∧
      |partialU U gb (uB D r t,b)| ≤ |Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E) ∧
    (I (fun q => q.2 * partialV U w q ^ 2) ≤ 2 * r (u₂,a) * E ^ 2) ∧
    (I (fun q => q.2 * nw q ^ 2) ≤ r (u₂,a) * E ^ 2) ∧
    (I (fun q => q.2 ^ (1 + 2 * ρ)) ≤ r (u₂,a) ^ (3 + 2 * ρ)) ∧
    |I e1| + |I e2| + |I e3| + |I e4| ≤ 42 * W * r (u₂,a) ^ 2 * E ^ 2 ∧
      42 * W * r (u₂,a) ^ 2 * E ^ 2 ≤ (21 / 1000000 : ℝ) * E ^ 2 := by
  dsimp only
  have hw := mgH2_imp_inherited_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw hu₂
  have hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
  have hreg := mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hrad := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 hu₂ hu₂.2.le le_rfl
  have hS1₂ : r (u₂,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)) := by
    rw [← hδ]; exact hrad.trans hS1
  have hn := mgH2Shrink2_numerics hδ0 hδ1 hA hAt (hr₁.1.le.trans hr₁.2) hS2
  have hS2small : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₂,a) ≤ 1 / 2000 := by
    have hh := hn.1.trans hn.2
    rw [hδ] at hh
    (convert hh using 1; simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  exact mgH2CoeffKappa_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu₂0 hA hAt
    hw.1 hw.2.1 hw.2.2.1 hS1₂ hS2small hr₁ h21 h1a h1v

end CriticalCollapse.Mgi284
