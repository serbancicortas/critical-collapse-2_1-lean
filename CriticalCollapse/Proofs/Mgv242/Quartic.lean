module

public import CriticalCollapse.Proofs.Mgv242.QuarticIntegrated

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
include hΛ hρ₀ hm hd hDp hv ha2 hu h01 h1a

/-- A point of `𝒟_{u₁,r_*}` is a Bondi point of `Φ(Δ_p)` with `r ≤ r_*`. -/
lemma truncated_mem {q : ℝ × ℝ} (hq : q ∈ truncatedDomain D r u₀ u₁ a) :
    q ∈ bondiImage D r a ∧ q.2 ≤ r (u₀,a) := by
  obtain ⟨⟨t, v⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ := hq
  have htI : t ∈ Ico u₀ a := ⟨h1, h2.trans_lt h1a⟩
  have hp : (t, v) ∈ deltaP a := mem_deltaP_iff.mpr ⟨hu.1.trans h1, h3, h4, htI.2⟩
  refine ⟨mem_image_of_mem _ hp, ?_⟩
  refine (radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 htI h3 h4).trans ?_
  exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨h3.trans' h1, h4⟩ ⟨hu.2.le, le_rfl⟩ h4

end

/-- Graph node MG-H1#quartic (Steps 4 and 6; WCC2
l.1113-1135). In the MG-CENTRE-REDUCTION setting of MG-SHRINK-1 (`D` maximal, `Λ < 0` the
MASS-GAP standing setting, `ρ₀ ∈ (0,R]`, `𝔪(φ_d,ρ₀) < 1`, `u* = a`, `δ := 1 - 𝔪(φ_d,ρ₀)`), let
`u₀ ≤ u₁ < u*`, `r_* = r(u₀,u*)`, `𝒟_{u₁,r_*} = Φ{u₀ ≤ u ≤ u₁, u ≤ v ≤ u*}` (the outer generator
is `v = u*`, MG-DOMAIN), and `A` with the bootstrap `|rX| ≤ A` on `𝒟_{u₁,r_*}` (`u₁ ∈ 𝔅`; hence
`ψ² = r(rX)² ≤ A² r`). With `ψ = r^{3/2}X` and Bondi `∂_r`, `γ`, `γ̄`:
(i) `ψ ∂_rψ(∂_r²γ̄ - ∂_rγ̄/r) = (|Λ|γ/(4r)) ∂_r(ψ⁴)` at every Bondi point with `r > 0`;
(ii) on `𝒟_{u₁,r_*}` (`r > 0`): `(3/2)∂_rγ̄(∂_rψ)² ≤ (3|Λ|r_*²/δ)(∂_rψ)²/r` and
`(1/2)Gm ≤ (|Λ|r_*²/δ)ψ²/r³`, `Gm = ∂_rγ̄ ψ²/r²`;
(iii) quartic bulk `∬ |Λ|γψ⁴/(4r²) dVol ≤ |Λ|A²r_*²/δ²`
(`dVol = du dr`, `∬_{𝒟_{u₁,r_*}} E dVol = ∫_{u₀}^{u₁}∫₀^{r(χ_{u₀,r_*}(u))} E dr du`);
(iv) quartic boundary `∫_{u₀}^{u₁}|Λ|γψ⁴/(4r)(χ_{u₀,r_*}(s)) ds ≤ (2|Λ|r_*²/δ²)∬(∂_rψ)²/r dVol`.
All times are normalized by `u_B` (MASS-GAP L275). No `(S1)` hypothesis is used. -/
theorem mgH1Quartic {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀) {A : ℝ}
    (hboot : ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * bondiX D r φ a q| ≤ A) :
    (∀ q ∈ bondiImage D r a, 0 < q.2 →
      bondiPsi D r φ a q * partialV (bondiImage D r a) (bondiPsi D r φ a) q *
          (partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiGamBar D r a)) q -
            partialV (bondiImage D r a) (bondiGamBar D r a) q / q.2) =
        |Λ| * bondiGam D Ω r a q / (4 * q.2) *
          partialV (bondiImage D r a) (fun q' => bondiPsi D r φ a q' ^ 4) q) ∧
    (∀ q ∈ truncatedDomain D r u₀ u₁ a, 0 < q.2 →
      3 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) q *
          partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 ≤
        3 * |Λ| * r (u₀,a) ^ 2 / δ *
          partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 ∧
      1 / 2 * (partialV (bondiImage D r a) (bondiGamBar D r a) q *
          bondiPsi D r φ a q ^ 2 / q.2 ^ 2) ≤
        |Λ| * r (u₀,a) ^ 2 / δ * bondiPsi D r φ a q ^ 2 / q.2 ^ 3) ∧
    (let hd := hmax.1
     let hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
     let hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
     let hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := fun q hq =>
       ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q
         (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
     (∫ s in (Mg155.uB D r u₀)..(Mg155.uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
          |Λ| * bondiGam D Ω r a (s, y) * bondiPsi D r φ a (s, y) ^ 4 / (4 * y ^ 2)) ≤
        |Λ| * A ^ 2 * r (u₀,a) ^ 2 / δ ^ 2 ∧
      (∫ s in (Mg155.uB D r u₀)..(Mg155.uB D r u₁),
        |Λ| * bondiGam D Ω r a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) *
          bondiPsi D r φ a (s, generatorRadius hd hDp hv hu s (r (u₀,a))) ^ 4 /
            (4 * generatorRadius hd hDp hv hu s (r (u₀,a)))) ≤
        2 * |Λ| * r (u₀,a) ^ 2 / δ ^ 2 *
          ∫ s in (Mg155.uB D r u₀)..(Mg155.uB D r u₁),
            ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
              partialV (bondiImage D r a) (bondiPsi D r φ a) (s, y) ^ 2 / y) := by
  have hd := hmax.1
  have hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
  have hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
  have hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := fun q hq =>
    ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q
      (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
  have ha2 : a ≤ 2 * ρ₀ := hcentre.2.2.2.2.1
  have ha : 0 < a := hu.1.trans_lt hu.2
  subst hδ
  refine ⟨fun q hq hq0 => quartic_identity hΛ hρ hm hd ha hDp hv ha2 hq hq0, ?_,
    quartic_bulk hΛ hρ hm hd hDp hv ha2 hu h01 h1a hboot,
    quartic_boundary_integrated hΛ hρ hm hd hDp hv ha2 hu h01 h1a⟩
  intro q hq hq0
  obtain ⟨hqI, hqr⟩ := truncated_mem hΛ hρ hm hd hDp hv ha2 hu h01 h1a hq
  exact quartic_geometric hΛ hρ hm hd ha hDp hv ha2 hqI hq0 hqr _

end CriticalCollapse.Mgv242
