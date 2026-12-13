module

public import CriticalCollapse.Proofs.Mgh1b296.Bootstrap

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgh1b296

/-- Graph node `MG-H1-IMP#weighted-energy`:
the two geometric error estimates survive multiplication by r⁻ρ. -/
theorem mgH1Imp_geometric {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ rs : ℝ}
    (hΛ : Λ < 0) (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hq0 : 0 < q.2) (hrs : q.2 ≤ rs) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let gb := bondiGamBar D r a
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    q.2 ^ (-ρ) * (3 / 2 * partialV U gb q * partialV U ps q ^ 2) ≤
      (3 * |Λ| * rs ^ 2 / δ) * (q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2)) ∧
    1 / 2 * (q.2 ^ (-ρ) * (partialV U gb q * ps q ^ 2 / q.2 ^ 2)) ≤
      (|Λ| * rs ^ 2 / δ) * (q.2 ^ (-ρ) * (ps q ^ 2 / q.2 ^ 3)) := by
  dsimp only
  have hh := quartic_geometric hΛ hρ₀ hm hd ha hDp hv ha2 hq hq0 hrs
    (partialV (bondiImage D r a) (bondiPsi D r φ a) q)
  have hw := Real.rpow_nonneg hq0.le (-ρ)
  constructor
  · convert mul_le_mul_of_nonneg_left hh.1 hw using 1
    ring
  · convert mul_le_mul_of_nonneg_left hh.2 hw using 1 <;> ring

/-- Graph node `MG-H1-IMP#weighted-energy`:
ψ²≤0.0012 A²r follows directly from the landed MG-H1 bootstrap theorem,
with the same initial cone and no new bootstrap assumption. -/
theorem mgH1Imp_preliminaryPointwise {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000) :
    ∀ q ∈ bondiDomain D r u₀ a,
      bondiPsi D r φ a q ^ 2 ≤ (3 / 2500 : ℝ) * A ^ 2 * q.2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hPt⟩ :=
    mgH1Bootstrap_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hinit
  intro q hq
  have hpt := (hPt q hq).1
  have hq0 : 0 ≤ q.2 := by
    obtain ⟨⟨t,v⟩, hp, rfl⟩ := hq
    exact (hd.2.2.2.2.2.2.1 (t,v) (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩))).1
  have hs := pow_le_pow_left₀ (abs_nonneg _) hpt 2
  rw [sq_abs] at hs
  have hs' : (q.2 * bondiX D r φ a q) ^ 2 ≤ (3 / 2500 : ℝ) * A ^ 2 := by
    nlinarith [sq_nonneg A]
  have hmul := mul_le_mul_of_nonneg_left hs' hq0
  rw [bondiPsi_sq hq0]
  nlinarith only [hmul]

/-- Graph node `MG-H1-IMP#weighted-energy`:
S1 gives the linear-radius smallness used for the weighted quartic bulk. -/
theorem mgH1Imp_linearSmallness {Λ δ rs : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hrs : 0 ≤ rs) (hS1 : rs ≤ δ ^ 3 / (2000 * (1 + |Λ|))) :
    |Λ| * rs / δ ^ 2 ≤ 1 / 2000 := by
  have hL := abs_nonneg Λ
  have hh := (le_div_iff₀ (by positivity : 0 < 2000 * (1 + |Λ|))).mp hS1
  have hd : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  apply (div_le_iff₀ (sq_pos_of_pos hδ0)).mpr
  nlinarith

end CriticalCollapse.Mgi284
