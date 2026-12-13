module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Existence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingAssembly
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BondiComparisons

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam Elem NCData Rrx294 RrChainD

private theorem enlargePointwise {D S2T : Set (ℝ × ℝ)} {c N uEps : ℝ} {tildeV : ℝ → ℝ}
    {Ω2Tε rTε φTε : ℝ × ℝ → ℝ} {C K : ℝ} (hc : 0 < C) (hle : C ≤ K) :
  let row := fun C : ℝ =>
    ∀ p ∈ D,
      let u := p.1
      let V := p.2
      let W := tildeV V
      let q : ℝ × ℝ := (u, W)
      let γTε := lapseGamma S2T Ω2Tε rTε
      let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
      C⁻¹ * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ≤ partialV S2T rTε q ∧
      partialV S2T rTε q ≤ C * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ∧
      C⁻¹ * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ≤ γTε q ∧
      γTε q ≤ C * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ∧
      C⁻¹ * |u| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |u| ^ (c ^ 2) ∧
      |partialV S2T φTε q| ≤ C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1) * |u| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S2T lΩTε q| ≤
        C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1 - N / (c ^ 2 + 2))) ∧
      |partialV S2T (partialV S2T rTε) q| ≤
        C * (|u| ^ (2 * c ^ 2 + 3) + |u| ^ (c ^ 2 + 2) * |W| ^ (N - 1 - N / (c ^ 2 + 2)) +
          |W| ^ (2 * N - 2)) ∧
      |partialV S2T (partialV S2T φTε) q| ≤
        C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2) * |u| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S2T (partialV S2T lΩTε) q| ≤
        C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2 - N / (c ^ 2 + 2))) ∧
      |partialV S2T (partialV S2T (partialV S2T rTε)) q| ≤
        C * (|u| ^ (3 * c ^ 2 + 4) + |u| ^ (c ^ 2 + 2) * |V| ^ (N - 2 - N / (c ^ 2 + 2)) +
          |V| ^ (2 * N - 3)) ∧
      |partialV S2T (partialV S2T (partialV S2T φTε)) q| ≤
        C * (|u| ^ (3 * c ^ 2 + 3) + |V| ^ (N - 3) * |u| ^ (-(1 / 2) : ℝ) +
          |V| ^ (N - 2 - N / (c ^ 2 + 2)) * |u| ^ (c ^ 2 + 1)) ∧
      |partialV S2T (partialV S2T (partialV S2T lΩTε)) q| ≤
        C * |uEps| ^ (-(1 / (4 * N - 2))) *
          (|u| ^ (3 * c ^ 2 + 3) + |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
            |W| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S2T (partialV S2T (partialV S2T (partialV S2T rTε))) q| ≤
        C * |uEps| ^ (-(1 / (4 * N - 2))) *
          (|u| ^ (4 * c ^ 2 + 5) +
            |u| ^ (c ^ 2 + 2) * |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
            |W| ^ (N - 3) +
            (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) * |W| ^ (N - 3) *
              |uEps| ^ (-(1 / 2) : ℝ))
  row C → row K := by
  intro row h p hp
  dsimp only [row]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h p hp
  have hinv := inv_anti₀ hc hle
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans h1
  · exact h2.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans h3
  · exact h4.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans h5
  · exact h6.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h7.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h8.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h9.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h10.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h11.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h12.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h13.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h14.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
  · exact h15.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))

private theorem enlargeBondi {S2T : Set (ℝ × ℝ)}
    {Ω2Tε rTε φTε : ℝ × ℝ → ℝ} {C K : ℝ} (hle : C ≤ K) :
  let row := fun C : ℝ =>
    ∀ q ∈ S2T,
      let γTε := lapseGamma S2T Ω2Tε rTε
      let γBarTε := lapseGammaBar S2T rTε
      |bondiDr1 S2T rTε γTε q| ≤
        C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr2 S2T rTε γTε q| ≤
        C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr3 S2T rTε γTε q| ≤
        C * (|q.1| ^ (-5 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |γBarTε q| ≤ C ∧
      |bondiDr1 S2T rTε γBarTε q| ≤
        C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr2 S2T rTε γBarTε q| ≤
        C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr3 S2T rTε γBarTε q| ≤
        C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr1 S2T rTε φTε q| ≤
        C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr2 S2T rTε φTε q| ≤
        C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr3 S2T rTε φTε q| ≤
        C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |partialU S2T φTε q| ≤ C * |q.1| ^ (-1 : ℝ) ∧
      |bondiDr1 S2T rTε (partialU S2T φTε) q| ≤
        C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr2 S2T rTε (partialU S2T φTε) q| ≤
        C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
      |bondiDr3 S2T rTε (partialU S2T φTε) q| ≤
        C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ))
  row C → row K := by
  intro row h p hp
  dsimp only [row]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := h p hp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h1.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h2.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h3.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h4.trans hle
  · exact h5.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h6.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h7.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h8.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h9.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h10.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h11.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h12.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h13.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact h14.trans (mul_le_mul_of_nonneg_right hle (by positivity))

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- Proposition 6.5, L.2732–2764. At each time the native seam errors on
ε < |u|^η suffice for both printed Bondi clauses. The two incoming errors
along the seam and the two scalar radial errors at its incoming endpoint
suffice for the printed equal-radius conclusions on the same development. -/
theorem regionIIEpsilonPart2_frozenOfLocalSeamEstimates (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∀ M ≥ (0 : ℝ), ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ,
          let family := fun (u : ℝ) (q : KFamily) =>
            |q.value D1 Ω2ε rε φε (u,vEps) - q.scale ε * q.value (b0D uIn)
              (paperLapse n Ω2BgV) (rBgV ∘ toUV n) (φBgV ∘ toUV n) (u,vEps)| ≤
              M * (ε * |u|^(-q.weight-η) + ε * |VEps| * |u|^(-10:ℝ))
          let incoming := fun u =>
            |Gt36.bondiGammabar D1 rε (u,vEps) - Gt36.bondiGammabar (b0D uIn)
              (rBgV ∘ toUV n) (u,vEps)| ≤ M*ε*|u|^(2-η) ∧
            |partialU D1 φε (u,vEps) - (1-ε)*partialU (b0D uIn)
              (φBgV ∘ toUV n) (u,vEps)| ≤ M*ε*|u|^(1-α-η)
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          IsDoubleNullSolution 3 Λ S2T Ω2Tε rTε φTε ∧
          (∀ p ∈ S2T, 0 < rTε p ∧ 0 < partialV S2T rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps 0,
            rTε (uEps, tildeV V) = rBgV (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φBgV (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) =
              |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2BgV (uEps, V)) ∧
          -- Step 4 `(u, Ṽ)` pointwise `C³` estimates (L.2699–2717) and `J-U` for L.2719
          (∀ p ∈ S2V,
            let u := p.1
            let V := p.2
            let W := tildeV V
            let q : ℝ × ℝ := (u, W)
            let γTε := lapseGamma S2T Ω2Tε rTε
            let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
            C⁻¹ * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ≤ partialV S2T rTε q ∧
            partialV S2T rTε q ≤ C * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ∧
            C⁻¹ * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ≤ γTε q ∧
            γTε q ≤ C * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ∧
            C⁻¹ * |u| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |u| ^ (c ^ 2) ∧
            |partialV S2T φTε q| ≤ C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1) * |u| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T lΩTε q| ≤
              C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1 - N / (c ^ 2 + 2))) ∧
            |partialV S2T (partialV S2T rTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 3) + |u| ^ (c ^ 2 + 2) * |W| ^ (N - 1 - N / (c ^ 2 + 2)) +
                |W| ^ (2 * N - 2)) ∧
            |partialV S2T (partialV S2T φTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2) * |u| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T (partialV S2T lΩTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2 - N / (c ^ 2 + 2))) ∧
            |partialV S2T (partialV S2T (partialV S2T rTε)) q| ≤
              C * (|u| ^ (3 * c ^ 2 + 4) + |u| ^ (c ^ 2 + 2) * |V| ^ (N - 2 - N / (c ^ 2 + 2)) +
                |V| ^ (2 * N - 3)) ∧
            |partialV S2T (partialV S2T (partialV S2T φTε)) q| ≤
              C * (|u| ^ (3 * c ^ 2 + 3) + |V| ^ (N - 3) * |u| ^ (-(1 / 2) : ℝ) +
                |V| ^ (N - 2 - N / (c ^ 2 + 2)) * |u| ^ (c ^ 2 + 1)) ∧
            |partialV S2T (partialV S2T (partialV S2T lΩTε)) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|u| ^ (3 * c ^ 2 + 3) + |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |W| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T (partialV S2T (partialV S2T (partialV S2T rTε))) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|u| ^ (4 * c ^ 2 + 5) +
                  |u| ^ (c ^ 2 + 2) * |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |W| ^ (N - 3) +
                  (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) * |W| ^ (N - 3) *
                    |uEps| ^ (-(1 / 2) : ℝ))) ∧
          -- Bondi `C³` estimates (L.2723–2728)
          (∀ q ∈ S2T,
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γBarTε := lapseGammaBar S2T rTε
            |bondiDr1 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-5 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |γBarTε q| ≤ C ∧
            |bondiDr1 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |partialU S2T φTε q| ≤ C * |q.1| ^ (-1 : ℝ) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ))) ∧
          (∀ W ∈ Set.Icc tildeVEps 0,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
          -- Bondi `C²` differences on `S₂` (L.2740–2745, `P₅` pairing, `RR-F3` `|Ṽ_ε|^{1/2}` term)
          (∀ p ∈ S2V, (ε < |p.1|^η → incoming p.1 ∧ ∀ q, family p.1 q) →
            let u := p.1
            let qε : ℝ × ℝ := (u, tildeV p.2)
            let q0 : ℝ × ℝ := p
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γV_bg := lapseGamma P_full Ω2BgV rBgV
            let γBarTε := lapseGammaBar S2T rTε
            let γBarV_bg := lapseGammaBar P_full rBgV
            |γTε qε - γV_bg q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε γTε qε - bondiDr1 P_full rBgV γV_bg q0| ≤
              C * (ε * |u| ^ (-3 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γTε qε - bondiDr2 P_full rBgV γV_bg q0| ≤
              C * (ε * |u| ^ (-4 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |γBarTε qε - γBarV_bg q0| ≤ C * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 S2T rTε γBarTε qε - bondiDr1 P_full rBgV γBarV_bg q0| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γBarTε qε - bondiDr2 P_full rBgV γBarV_bg q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε φTε qε - (1 - ε) * bondiDr1 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε φTε qε - (1 - ε) * bondiDr2 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |partialU S2T φTε qε - (1 - ε) * partialU P_full φBgV q0| ≤
              C * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) qε -
                (1 - ε) * bondiDr1 P_full rBgV (partialU P_full φBgV) q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ))) ∧
          -- Bondi `C²` differences on `C₀⁻ ∩ ℛ^II_ε` (L.2749–2754)
          (∀ u ∈ Set.Icc uIn uEps, (ε < |u|^η → incoming u ∧ ∀ q, family u q) →
            let q0 : ℝ × ℝ := (u, 0)
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γV_bg := lapseGamma P_full Ω2BgV rBgV
            let γBarTε := lapseGammaBar S2T rTε
            let γBarV_bg := lapseGammaBar P_full rBgV
            |γTε q0 - γV_bg q0| ≤ C * (ε * |u| ^ (-2 - η)) ∧
            |bondiDr1 S2T rTε γTε q0 - bondiDr1 P_full rBgV γV_bg q0| ≤ C * (ε * |u| ^ (-3 - η)) ∧
            |bondiDr2 S2T rTε γTε q0 - bondiDr2 P_full rBgV γV_bg q0| ≤ C * (ε * |u| ^ (-4 - η)) ∧
            |γBarTε q0 - γBarV_bg q0| ≤ C * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 S2T rTε γBarTε q0 - bondiDr1 P_full rBgV γBarV_bg q0| ≤ C * (ε * |u| ^ (-1 - η)) ∧
            |bondiDr2 S2T rTε γBarTε q0 - bondiDr2 P_full rBgV γBarV_bg q0| ≤ C * (ε * |u| ^ (-2 - η)) ∧
            |bondiDr1 S2T rTε φTε q0 - (1 - ε) * bondiDr1 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-1 - η)) ∧
            |bondiDr2 S2T rTε φTε q0 - (1 - ε) * bondiDr2 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-2 - η)) ∧
            |partialU S2T φTε q0 - (1 - ε) * partialU P_full φBgV q0| ≤
              C * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) q0 -
                (1 - ε) * bondiDr1 P_full rBgV (partialU P_full φBgV) q0| ≤
              C * (ε * |u| ^ (-2 - η))) ∧
          -- `C_in RII difference 2` (L.2762): equal-radius `C²` convergence on `C_in^+ ∩ S₂`
          ((∀ u ∈ Icc uIn uEps, ε < |u|^η → incoming u) →
           (ε < |uIn|^η → ∀ j : Fin 2, family uIn (.scalar j)) →
          (∀ W ∈ Set.Icc tildeVEps 0,
            ∃ V', (uIn, V') ∈ P_full ∧ rTε (uIn, W) = rBgV (uIn, V')) ∧
          (∀ W V', W ∈ Set.Icc tildeVEps 0 → (uIn, V') ∈ P_full →
            rTε (uIn, W) = rBgV (uIn, V') →
            |φTε (uIn, W) - φBgV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr1 S2T rTε φTε (uIn, W) -
              bondiDr1 P_full rBgV φBgV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr2 S2T rTε φTε (uIn, W) -
              bondiDr2 P_full rBgV φBgV (uIn, V')| ≤ C_in * ε)) := by
  have hcanon : c = b0c n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcn.trans (b0c_sq_eq n hn).symm) with e | e
    · exact e
    · linarith only [e,hc,b0Par_c_pos n hn]
  subst c
  let c := b0c n
  have hn₁ : 1 ≤ n := by omega
  have hδ : 0 < 2-alphaC c := by
    change 0 < 2-c^2*(c^2+1)
    nlinarith only [mul_pos (sub_pos.mpr (b0Par_c_sq_mem n hn).1.2) (show 0 < c^2+2 by positivity)]
  intro Cbg hCbg
  obtain ⟨η₀,hη₀,construction⟩ :=
    regionIIEpsilonPart2_frozenExistenceWithStripReduction n hn c hc hcn Λ hΛ Cbg hCbg
  obtain ⟨UF,hUF,background⟩ := regionIIEpsilonPart2_fullBackground n hn Λ hΛ
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,_,seam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min η₀ (min 1 (2-alphaC c)),lt_min hη₀ (lt_min one_pos hδ),?_⟩
  intro η hη M hM
  have hη₁ := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηδ := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨U,VStar,C,hU,hVStar,hC,A,hA,B,hB,S,hS,run⟩ :=
    construction η ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
  let K := max C (max (A+M+1) (B+2*M+2*S))
  have hCK : C ≤ K := le_max_left _ _
  have hOK : A+M+1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hFK : B+2*M+2*S ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let U' := min U (min UF (min UD (min US 1)))
  refine ⟨U',VStar,K,lt_min hU (lt_min hUF (lt_min hUD (lt_min hUS one_pos))),hVStar,hC.trans_le hCK,?_⟩
  intro uIn hu V₀ hV O r f OV rV fV hBg
  have cut {z : ℝ} (hz : U' ≤ z) : uIn ∈ Ico (-z) 0 := ⟨(neg_le_neg hz).trans hu.1,hu.2⟩
  have hu₁ := (cut (z := 1) (by simp [U',min_le_iff])).1
  obtain ⟨e₀,Cin,he₀,hCin,get⟩ := run uIn (cut (min_le_left _ _)) V₀ hV O r f OV rV fV hBg
  obtain ⟨hFull,hSol,hPos,_,hPaper⟩ := background uIn (cut (by simp [U',min_le_iff])) V₀ hV.1 Cbg O r f OV rV fV hBg
  let Ob : ℝ × ℝ → ℝ := fun q => if q.2 < 0 then 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1)*O (q.1,-|q.2|^(2*(n:ℝ))) else OV q
  let rb : ℝ × ℝ → ℝ := fun q => if q.2 < 0 then r (q.1,-|q.2|^(2*(n:ℝ))) else rV q
  let fb : ℝ × ℝ → ℝ := fun q => if q.2 < 0 then f (q.1,-|q.2|^(2*(n:ℝ))) else fV q
  have hz : rb (uIn,b0VGamma n uIn) = 0 := by
    have hd := domain c hcn uIn (cut (by simp [U',min_le_iff]))
    have hp : (uIn,uIn) ∈ b0D uIn := ⟨le_rfl,le_rfl,hu.2⟩
    have hz' := ((hBg.2.1.1 (uIn,uIn) (hd.symm ▸ hp)).2).mpr (show (uIn,uIn) ∈ centerLine from rfl)
    exact (hPaper.2.1 hp).trans hz'
  obtain ⟨eI,KIn,heI,hKIn,incomingRun⟩ := regionIIEpsilonPart2_frozenIncomingOfScalarRows
    hn₁ hu₁ hu.2 hV.1 (show η ≤ 2 by linarith only [hη₁]) (sub_pos.mpr hηδ)
    (hC.le.trans hCK) hSol hPos hz
  obtain ⟨eg,heg,geometry⟩ := regionIIEpsilonPart2_incomingGeometry hn₁ hu₁ hu.2 hV.1.le
  refine ⟨min e₀ (min eI (min eg eS)),max Cin KIn,lt_min he₀ (lt_min heI (lt_min heg heS)),hCin.trans_le (le_max_left _ _),?_⟩
  intro ε he t ce α N ne v V Pbg Dv DbgV P OB RB FB RI S1 D1 coord S1V χ W SB E
  obtain ⟨O₁,r₁,f₁,Ov,rv,fv,O₂,r₂,f₂,hut,hsol₁,hcent,htr₁,hpos₁,hsolv,htag,hsol₂,hpos,hmatch,hterm,point,bondi,inc,_,order,families,_⟩ :=
    get ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have hP : P = b0P n uIn V₀ := hFull
  have geom : V < 0 ∧ W < 0 ∧ |W| ≤ 1 ∧ BijOn χ (Icc V 0) (Icc W 0) := order.1
  have hE : E = strip2 uIn t W := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,hz.2.1,geom.2.2.2.mapsTo hz.2.2⟩
    · intro hp
      obtain ⟨z,hz,hχ⟩ := geom.2.2.2.surjOn hp.2.2
      exact ⟨(p.1,z),⟨hp.1,hp.2.1,hz⟩,Prod.ext rfl hχ⟩
  have hepos := he.1
  refine ⟨O₁,r₁,f₁,Ov,rv,fv,O₂,r₂,f₂,?_⟩
  intro family incoming
  refine ⟨hut,hsol₁,hcent,htr₁,hpos₁,hsolv,htag,hsol₂,hpos,hmatch,hterm,?_,?_,?_,?_,?_,?_⟩
  · exact enlargePointwise hC hCK point
  · exact enlargeBondi hCK bondi
  · intro w hw
    obtain ⟨a,b,d,e⟩ := inc w hw
    exact ⟨a.trans (le_max_left _ _),b.trans (le_max_left _ _),d.trans (le_max_left _ _),e.trans (le_max_left _ _)⟩
  · intro p hp rows
    have hi : p.1 ∈ Icc uIn t := ⟨hp.1,hp.2.1⟩
    have hv : p.2 ∈ Icc V 0 := hp.2.2
    obtain ⟨g,nul⟩ := order.2 p.1 hi M hM (fun h => (rows h).1) p.2 hv (χ p.2) (geom.2.2.2.mapsTo hv)
    apply regionIIEpsilonPart2_frozenBondiComparisons (η := η) (α := α) (u := p.1) (ε := ε)
    · intro q
      have H := ((families p.1 hi q).2.2.2.2.2.2 M hM (fun h => (rows h).2 q)).2 p.2 hv (χ p.2) (geom.2.2.2.mapsTo hv)
      exact H.trans (mul_le_mul_of_nonneg_right hFK (by positivity))
    · rw [← mul_assoc]; exact g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOK he.1.le) (by positivity))
    · rw [← mul_assoc]; exact nul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOK he.1.le) (by positivity))
  · intro u hu' rows
    have hv : (0:ℝ) ∈ Icc V 0 := ⟨geom.1.le,le_rfl⟩
    have hw : (0:ℝ) ∈ Icc W 0 := ⟨geom.2.1.le,le_rfl⟩
    obtain ⟨g,nul⟩ := order.2 u hu' M hM (fun h => (rows h).1) 0 hv 0 hw
    have H := regionIIEpsilonPart2_frozenBondiComparisons (P_full := P) (S2T := E) (Ω2BgV := OB) (rBgV := RB) (φBgV := FB)
      (Ω2Tε := O₂) (rTε := r₂) (φTε := f₂) (u := u) (η := η) (α := α) (C := K) (ε := ε) (rem := 0) (q0 := (u,0)) (qε := (u,0))
      (fun q => by
        rw [add_zero,← mul_assoc]
        exact ((families u hu' q).2.2.2.2.2.2 M hM (fun h => (rows h).2 q)).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFK he.1.le) (by positivity)))
      (by rw [← mul_assoc]; exact g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOK he.1.le) (by positivity)))
      (by rw [← mul_assoc]; exact nul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOK he.1.le) (by positivity)))
    simpa only [add_zero] using H
  · intro hg hf
    have hvSource : epsilonSeam c Λ ε = v := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) (uEps ε)
    have hsU : -US ≤ uIn := (cut (z := US) (by simp [U',min_le_iff])).1
    have hloc := seam uIn hu.2 (by rw [abs_of_neg hu.2]; linarith only [hsU]) ε he.1
      (he.2.le.trans (by simp [min_le_iff])) hut
    have hv' : v ∈ Ioo (uEps ε) 0 := hvSource ▸ ⟨hloc.1,hloc.2.1.trans hloc.2.2.1⟩
    obtain ⟨hVmin,_,hsub,_⟩ := geometry ε ⟨he.1,he.2.trans_le (by simp [min_le_iff])⟩ v hv'
    change IsDoubleNullSolution 3 Λ E O₂ r₂ f₂ at hsol₂
    have hPos' : ∀ p ∈ strip2 uIn t W, 0 < partialV (strip2 uIn t W) r₂ p :=
      hE ▸ (fun p hp => (hpos p hp).2 : ∀ p ∈ E, 0 < partialV E r₂ p)
    have H := incomingRun (ε := ε) (uEps := t) (VEps := V) (tildeV := χ)
      ⟨he.1,he.2.trans_le (by simp [min_le_iff])⟩ hut.le (uEps_neg he.1) hVmin geom.2.1 geom.2.2.1
      (hE ▸ hsol₂) hPos' hsub geom.2.2.2 (fun z hz => ⟨(hterm z hz).1,(hterm z hz).2.1⟩)
      (fun z hz j => by
        rw [← hE,← hP]
        have H := ((families uIn ⟨le_rfl,hut.le⟩ (.scalar j)).2.2.2.2.2.2 M hM
          (fun h => hf h j)).2 z hz (χ z) (geom.2.2.2.mapsTo hz)
        exact H.trans (mul_le_mul_of_nonneg_right hFK (by positivity)))
      (fun u hi z hz => by
        rw [← hE,← hP]
        have H := order.2 u hi M hM (hg u hi) z hz (χ z) (geom.2.2.2.mapsTo hz)
        exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOK he.1.le) (by positivity)),
          H.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOK he.1.le) (by positivity))⟩)
      (fun w hw => by
        rw [← hE]
        have mem : (uIn,w) ∈ E := by rw [hE]; exact ⟨le_rfl,hut.le,hw⟩
        have hb := bondi (uIn,w) mem
        exact ⟨hb.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCK (by positivity)),
          hb.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCK (by positivity)),
          hb.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCK (by positivity))⟩)
    rw [← hP,← hE] at H
    refine ⟨H.2.1,?_⟩
    intro w z hw hz hr
    obtain ⟨a,b,d⟩ := H.2.2 w z hw hz hr
    have hcoef := mul_le_mul_of_nonneg_right (le_max_right Cin KIn) he.1.le
    exact ⟨a.trans hcoef,b.trans hcoef,d.trans hcoef⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenOfLocalSeamEstimates
