module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Existence

@[expose] public section

namespace CriticalCollapse.Cond

set_option linter.unusedVariables false in
/-- Corrected Proposition 6.5 through the uniform incoming scalar C³ bound.
All nine fields and the constants have the frozen quantifier order. -/
theorem regionIIEpsilonPart2_frozenIncomingExistence (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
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
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) := by
  intro Cbg hCbg
  obtain ⟨η₀,hη₀,H⟩ := regionIIEpsilonPart2_frozenExistenceWithIncomingSize n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨U,VStar,C,hU,hVStar,hC,_,_,run⟩ := H η hη
  refine ⟨U,VStar,C,hU,hVStar,hC,?_⟩
  intro uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  obtain ⟨ε₀,C_in,hε₀,hC_in,runε⟩ := run uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  refine ⟨ε₀,C_in,hε₀,hC_in,?_⟩
  intro ε hε
  obtain ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,_⟩ := runε ε hε
  exact ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenIncomingExistence
