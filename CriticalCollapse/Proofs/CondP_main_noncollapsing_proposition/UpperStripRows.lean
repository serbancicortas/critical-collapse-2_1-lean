module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam

set_option autoImplicit false

/-- Transport the six frozen second-strip M2 estimates to the ambient
closed domain. The high derivatives use the same within-domain jets on
both closed edges of the second strip. -/
theorem mainNoncollapsing_secondStripM2
    {Λ C c t N : ℝ} {S D : Set (ℝ × ℝ)} {Ω r φ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hD : IsDoubleNullSolution 3 Λ D Ω r φ) (h₂ : IsDoubleNullSolution 3 Λ S Ω₂ r₂ φ₂)
    (hSub : S ⊆ D) (hΩ : EqOn Ω₂ Ω S) (hr : EqOn r₂ r S)
    (hRows : ∀ p ∈ S,
      let x := |p.1|
      let w := |p.2|
      let h := c ^ 2 + 2
      let y := x ^ h + w ^ (2 * N - 1)
      y / C ≤ partialV S r₂ p ∧ partialV S r₂ p ≤ C * y ∧
      x ^ (c ^ 2) / C ≤ Ω₂ p ∧ Ω₂ p ≤ C * x ^ (c ^ 2) ∧
      |((partialV S)^[3]) (fun q => Real.log (Ω₂ q)) p| ≤
        C * |t| ^ (-(1 / (4 * N - 2))) *
          (x ^ (3 * c ^ 2 + 3) + w ^ (N - 2 - N / h) + w ^ (N - 3) * |t| ^ (-(1 / 2) : ℝ)) ∧
      |((partialV S)^[4]) r₂ p| ≤ C * |t| ^ (-(1 / (4 * N - 2))) *
        (x ^ (4 * c ^ 2 + 5) + x ^ h * w ^ (N - 2 - N / h) + w ^ (N - 3) +
          y * w ^ (N - 3) * |t| ^ (-(1 / 2) : ℝ))) :
    ∀ p ∈ S,
      let x := |p.1|
      let w := |p.2|
      let h := c ^ 2 + 2
      let y := x ^ h + w ^ (2 * N - 1)
      C⁻¹ * y ≤ partialV D r p ∧ partialV D r p ≤ C * y ∧
      C⁻¹ * x ^ (c ^ 2) ≤ Ω p ∧ Ω p ≤ C * x ^ (c ^ 2) ∧
      |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤
        C * |t| ^ (-(1 / (4 * N - 2))) *
          (x ^ (3 * c ^ 2 + 3) + w ^ (N - 2 - N / h) + w ^ (N - 3) * |t| ^ (-(1 / 2) : ℝ)) ∧
      |partialV D (partialV D (partialV D (partialV D r))) p| ≤
        C * |t| ^ (-(1 / (4 * N - 2))) *
          (x ^ (4 * c ^ 2 + 5) + x ^ h * w ^ (N - 2 - N / h) + w ^ (N - 3) +
            y * w ^ (N - 3) * |t| ^ (-(1 / 2) : ℝ)) := by
  intro p hp x w h y
  obtain ⟨hLog,hR⟩ := mainNoncollapsing_regionalOutgoingJets hSub hD h₂ hΩ hr
  have h1 : partialV S r₂ p = partialV D r p := hR 1 (by decide) hp
  simpa only [h1, hΩ hp, hLog 3 (by decide) hp, hR 4 (by decide) hp,
    div_eq_inv_mul, show (4 : ℕ) = 3 + 1 by decide, show (3 : ℕ) = 2 + 1 by decide,
    show (2 : ℕ) = 1 + 1 by decide, Function.iterate_succ_apply',Function.iterate_one,Function.iterate_zero_apply,x,w,h,y]
    using hRows p hp

/-- Transport the strip-two Bondi comparison families to the joined chart
while preserving the full background derivative domain. -/
theorem mainNoncollapsing_secondStripM3
    {Λ C ε η α rem : ℝ} {S D P : Set (ℝ × ℝ)}
    {Ω r φ Ω₂ r₂ φ₂ Ωb rb φb : ℝ × ℝ → ℝ}
    (hD : IsDoubleNullSolution 3 Λ D Ω r φ) (hS : UniqueDiffOn ℝ S)
    (hSub : S ⊆ D) (hSlope : ∀ p ∈ D, 0 < partialV D r p)
    (hΩ : EqOn Ω₂ Ω S) (hr : EqOn r₂ r S) (hφ : EqOn φ₂ φ S)
    {p q : ℝ × ℝ} (hq : q ∈ S)
    (hDiff : ∀ k : KFamily,
      |k.value S Ω₂ r₂ φ₂ q - k.scale ε * k.value P Ωb rb φb p| ≤
        C * (ε * |p.1| ^ (-k.weight - η) + rem))
    (hBar : |lapseGammaBar S r₂ q - lapseGammaBar P rb p| ≤ C * ε * |p.1| ^ (2 - η))
    (hNull : |partialU S φ₂ q - (1 - ε) * partialU P φb p| ≤
      C * ε * |p.1| ^ (1 - α - η)) :
    let γ := lapseGamma D Ω r
    let γb := lapseGamma P Ωb rb
    let g := lapseGammaBar D r
    let gb := lapseGammaBar P rb
    |γ q - γb p| ≤ C * (ε * |p.1| ^ (-2 - η) + rem) ∧
    |bondiDr1 D r γ q - bondiDr1 P rb γb p| ≤ C * (ε * |p.1| ^ (-3 - η) + rem) ∧
    |bondiDr2 D r γ q - bondiDr2 P rb γb p| ≤ C * (ε * |p.1| ^ (-4 - η) + rem) ∧
    |g q - gb p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
    |bondiDr1 D r g q - bondiDr1 P rb gb p| ≤ C * (ε * |p.1| ^ (-1 - η) + rem) ∧
    |bondiDr2 D r g q - bondiDr2 P rb gb p| ≤ C * (ε * |p.1| ^ (-2 - η) + rem) ∧
    |bondiDr1 D r φ q - (1 - ε) * bondiDr1 P rb φb p| ≤ C * (ε * |p.1| ^ (-1 - η) + rem) ∧
    |bondiDr2 D r φ q - (1 - ε) * bondiDr2 P rb φb p| ≤ C * (ε * |p.1| ^ (-2 - η) + rem) ∧
    |partialU D φ q - (1 - ε) * partialU P φb p| ≤ C * (ε * |p.1| ^ (1 - α - η)) ∧
    |bondiDr1 D r (partialU D φ) q - (1 - ε) * bondiDr1 P rb (partialU P φb) p| ≤
      C * (ε * |p.1| ^ (-2 - η) + rem) := by
  intro γ γb g gb
  obtain ⟨hJets,hUJ⟩ := mainNoncollapsing_regionalBondiRestriction hSub hS hD hSlope hΩ hr hφ
  have hEq (k : KFamily) : k.value S Ω₂ r₂ φ₂ q = k.value D Ω r φ q := by
    cases k with
    | gamma i => exact (hJets i (by omega)).1 hq
    | gammabar i => exact (hJets (i+1) (by omega)).2.1 hq
    | scalar i => exact (hJets (i+1) (by omega)).2.2 hq
    | radialNull => exact hUJ 1 (by decide) hq
  have hRow (k : KFamily) := (hEq k) ▸ hDiff k
  have hg : lapseGammaBar S r₂ q = g q := (hJets 0 (by decide)).2.1 hq
  have hU : partialU S φ₂ q = partialU D φ q := hUJ 0 (by decide) hq
  have h0 := hRow (.gamma 0)
  have h1 := hRow (.gamma 1)
  have h2 := hRow (.gamma 2)
  have hb1 := hRow (.gammabar 0)
  have hb2 := hRow (.gammabar 1)
  have hs1 := hRow (.scalar 0)
  have hs2 := hRow (.scalar 1)
  have hu1 := hRow .radialNull
  simp only [KFamily.value,KFamily.weight,KFamily.scale] at h0 h1 h2 hb1 hb2 hs1 hs2 hu1
  norm_num at h0 h1 h2 hb1 hb2 hs1 hs2 hu1
  refine ⟨h0,h1,h2,?_,hb1,hb2,hs1,hs2,?_,hu1⟩
  · simpa only [hg,mul_assoc] using hBar
  · simpa only [hU,mul_assoc] using hNull

end CriticalCollapse.Cond
