module

public import CriticalCollapse.Proofs.Mgh1290.Transport
public import CriticalCollapse.Proofs.Mgh1290.HardyIbp
public import CriticalCollapse.Proofs.Mgv242.Quartic
public import CriticalCollapse.Proofs.Ms237.Shrink
public import CriticalCollapse.Proofs.Mgh1b296.Bootstrap

@[expose] public section
namespace CriticalCollapse.Mgh1o297

open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgh1290 Ms237 Mgh1b296

/-- Graph node `MG-H1` (WCC2 Prop. 3.1,
`L1042-L1143`), development form: in the `MG-GEOM` / `MG-DOMAIN` / `MG-S7-REG` setting
(`D` a development with `C³` data `φd`, `Λ < 0`, `ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`,
`Δ_p(a) ⊆ D`, `∂_v r > 0` on `Δ_p(a)`, `a ≤ 2 ρ₀`), for `u₀ ∈ [0, a)`, `δ = 1 - 𝔪(φ_d, ρ₀)`
satisfying `(S1)` `r(u₀, a) ≤ δ³ / (2000 (1 + |Λ|))`, and `A > 0` with initial bound
`sup_{[0, r(u₀, a)]} X(u₀, ·)² + ∫₀^{r(u₀, a)} (∂_r ψ)²(u₀, r) dr ≤ A² / 1000`:
on `𝒟(u₀) = bondiDomain D r u₀ a`:
1. `|r X| ≤ 0.034 A ≤ A / 2`;
2. `(∂_r ψ)² / r + ψ² / r³` is integrable on `𝒟(u₀)` and
   `sup_{u ∈ [u₀, a)} S(u) + Bulk(𝒟(u₀)) ≤ A² / 5`,
   where `S(u) = ∫₀^{r(u, a)} (∂_r ψ)²(u_B(u), r) dr` and
   `Bulk(𝒟(u₀)) = ∬_{𝒟(u₀)} ((∂_r ψ)²/r + ψ²/r³) dVol`. -/
theorem mgH1_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    (∀ q ∈ bondiDomain D r u₀ a,
      |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ (34 / 1000 : ℝ) * A ≤ A / 2 ∧ |q.2 * X q| ≤ A / 2) ∧
    IntegrableOn bulkDens (bondiDomain D r u₀ a) volume ∧
    sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5 := by
  obtain ⟨-, -, -, hInt, -, -, -, hSum, hPt⟩ := mgH1Bootstrap_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hinit
  refine ⟨fun q hq => ?_, hInt, hSum⟩
  have hpt := hPt q hq
  exact ⟨hpt.1, by linarith, hpt.2⟩

/-- Graph node `MG-H1` (WCC2 Prop. 3.1,
`L1042-L1143`): in the `MG-CENTRE-REDUCTION` / `MG-SHRINK-1` / `MG-S7-REG` setting
(`D` maximal, `Λ < 0`, `C³` data `φd`, `ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`, `u* = a`,
`δ = 1 - 𝔪(φ_d, ρ₀)`, `u₀ ∈ [0, u*)` satisfying `(S1)`, and `A > 0` with initial bound
`sup_{[0, r_*]} X(u₀, ·)² + ∫₀^{r_*} (∂_r ψ)²(u₀, r) dr ≤ A² / 1000`), on `𝒟(u₀)`:
1. `|r X| ≤ 0.034 A ≤ A / 2`;
2. `(∂_r ψ)² / r + ψ² / r³` is integrable on `𝒟(u₀)` and
   `sup_{u ∈ [u₀, u*)} S(u) + Bulk(𝒟(u₀)) ≤ A² / 5`,
   where `S(u) = ∫₀^{R₁(u)} (∂_r ψ)²(u_B(u), r) dr` (`R₁(u) = r(u, u*)`) and
   `Bulk(𝒟(u₀)) = ∬_{𝒟(u₀)} ((∂_r ψ)²/r + ψ²/r³) dVol`. -/
theorem mgH1 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    (∀ q ∈ bondiDomain D r u₀ a,
      |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ (34 / 1000 : ℝ) * A ≤ A / 2 ∧ |q.2 * X q| ≤ A / 2) ∧
    IntegrableOn bulkDens (bondiDomain D r u₀ a) volume ∧
    sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5 := by
  obtain ⟨-, -, -, hInt, -, -, -, hSum, hPt⟩ := mgH1Bootstrap hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hinit
  refine ⟨fun q hq => ?_, hInt, hSum⟩
  have hpt := hPt q hq
  exact ⟨hpt.1, by linarith, hpt.2⟩

/-- Combining `MG-SHRINK-1` with `MG-H1`: in the `MG-CENTRE-REDUCTION` setting, there exists
`u₁ ∈ [0, u*)` such that every `u₀ ∈ [u₁, u*)` satisfies `(S1)` (and the numerical bounds of
`MG-SHRINK-1`) and hence every `A > 0` meeting the initial cone bound at `u₀` yields the
`MG-H1` conclusion on `𝒟(u₀)`. -/
theorem mgH1_of_shrink1 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀) :
    ∃ u₁ ∈ Ico 0 a, ∀ u₀ ∈ Ico u₁ a,
      r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)) ∧
      (∀ {A : ℝ}, 0 < A →
        sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
          ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
            A ^ 2 / 1000 →
        let U := bondiImage D r a
        let ps := bondiPsi D r φ a
        let X := bondiX D r φ a
        let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
        let bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
        (∀ q ∈ bondiDomain D r u₀ a,
          |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ (34 / 1000 : ℝ) * A ≤ A / 2 ∧ |q.2 * X q| ≤ A / 2) ∧
        IntegrableOn bulkDens (bondiDomain D r u₀ a) volume ∧
        sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5) := by
  have hsh := mgShrink1 hmax hΛ hρ₀ hm haFirst hvFirst δ hδ
  obtain ⟨u₁, hu₁, hS1_all⟩ := hsh.1
  refine ⟨u₁, hu₁, fun u₀ hu₀ => ⟨hS1_all u₀ hu₀, fun hA hinit => ?_⟩⟩
  exact mgH1 hmax hΛ hf hρ₀ hm haFirst hvFirst ⟨hu₁.1.trans hu₀.1, hu₀.2⟩ hδ (hS1_all u₀ hu₀) hA hinit

end CriticalCollapse.Mgh1o297
