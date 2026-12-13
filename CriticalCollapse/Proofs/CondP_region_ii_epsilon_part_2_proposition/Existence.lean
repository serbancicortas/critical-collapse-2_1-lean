module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.StripReduction

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam Elem GammaCe Geom LocRi191 NCData RiiX2 Rrx294 RrChainC RrChainD
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- On the corrected development, all eight families have uniform zero-edge sizes and
outgoing slope bounds. On |u|^η ≤ ε their zero-edge differences satisfy the paper weights.
If additionally |Vε| ≤ ε |u|^19, the native seam differences satisfy the audited remainder.
The lower-order physical seam comparisons also hold at the terminal corner. -/
theorem regionIIEpsilonPart2_frozenExistenceWithSeamComparisons (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∃ C₄ > (0 : ℝ), ∃ C₈ > (0 : ℝ), ∃ C₆ > (0 : ℝ),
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
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)))
          ∧
          (∀ W ∈ Set.Icc tildeVEps 0,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
          (∀ u ∈ Icc uIn uEps, u = uEps ∨ |u|^η ≤ ε →
            |lapseGamma S2T Ω2Tε rTε (u,tildeVEps) - lapseGamma P_full Ω2BgV rBgV (u,VEps)| ≤
              C₄ * ε * |u|^(-2-η) ∧
            |(KFamily.gammabar 0).value S2T Ω2Tε rTε φTε (u,tildeVEps) -
              (KFamily.gammabar 0).value P_full Ω2BgV rBgV φBgV (u,VEps)| ≤
              C₄ * ε * |u|^(-1-η) ∧
            |Gt36.bondiGammabar S2T rTε (u,tildeVEps) - Gt36.bondiGammabar P_full rBgV (u,VEps)| ≤
              C₄ * ε * |u|^(2-η) ∧
            |partialU S2T φTε (u,tildeVEps) - (1-ε)*partialU P_full φBgV (u,VEps)| ≤
              C₄ * ε * |u|^(1-alphaC c-η)) ∧
          (∀ u ∈ Icc uIn uEps, ∀ q : KFamily,
            |q.value S2T Ω2Tε rTε φTε (u,0)| + |q.value P_full Ω2BgV rBgV φBgV (u,0)| ≤
              C₈ * |u|^(-q.weight) ∧
            (|u|^η ≤ ε → |q.value S2T Ω2Tε rTε φTε (u,0) -
              q.scale ε * q.value P_full Ω2BgV rBgV φBgV (u,0)| ≤
              C₈ * ε * |u|^(-q.weight-η)) ∧
            (∀ z ∈ Icc VEps 0, |partialV P_full (q.value P_full Ω2BgV rBgV φBgV) (u,z)| ≤
              C₆ * |u|^(-20:ℝ)) ∧
            (∀ z ∈ Icc tildeVEps 0, |partialV S2T (q.value S2T Ω2Tε rTε φTε) (u,z)| ≤
              C₆ * |u|^(-20:ℝ)) ∧
            (|u|^η ≤ ε → |VEps| ≤ ε*|u|^(19:ℝ) →
              |q.value D1 Ω2ε rε φε (u,vEps) -
                q.scale ε * q.value (b0D uIn) (paperLapse n Ω2BgV)
                  (rBgV ∘ toUV n) (φBgV ∘ toUV n) (u,vEps)| ≤
              (C₈+2*C₆) * (ε * |u|^(-q.weight-η) + ε * |VEps| * |u|^(-10:ℝ)))) ∧
          (∀ u ∈ Icc uIn uEps,
            let Dv := b0D uIn
            let O := paperLapse n Ω2BgV
            let R := rBgV ∘ toUV n
            let F := φBgV ∘ toUV n
            (∀ q : KFamily,
              q.value P_full Ω2BgV rBgV φBgV (u,VEps) = q.value Dv O R F (u,vEps) ∧
              q.value S2T Ω2Tε rTε φTε (u,tildeVEps) = q.value D1 Ω2ε rε φε (u,vEps)) ∧
            Gt36.bondiGammabar P_full rBgV (u,VEps) = Gt36.bondiGammabar Dv R (u,vEps) ∧
            Gt36.bondiGammabar S2T rTε (u,tildeVEps) = Gt36.bondiGammabar D1 rε (u,vEps) ∧
            partialU P_full φBgV (u,VEps) = partialU Dv F (u,vEps) ∧
            partialU S2T φTε (u,tildeVEps) = partialU D1 φε (u,vEps) ∧
            (u = uEps → ∀ j : Fin 2,
              (KFamily.scalar j).value S2T Ω2Tε rTε φTε (u,tildeVEps) =
                (1 - ε) * (KFamily.scalar j).value P_full Ω2BgV rBgV φBgV (u,VEps)) ∧
            (u = uEps →
              let p := (u,VEps)
              let p₂ := (u,tildeVEps)
              let R := BdBondi.radial P_full rBgV
              let R₂ := BdBondi.radial S2T rTε
              let G := Gt36.bondiGamma P_full Ω2BgV rBgV
              let G₂ := Gt36.bondiGamma S2T Ω2Tε rTε
              let σ := (1-ε)^2
              let m := (2/G p)^(ε*(2-ε))
              G₂ p₂ = m*G p ∧
              R₂ G₂ p₂ = m*σ*R G p ∧
              R₂ (R₂ G₂) p₂ = m*σ*(R (R G) p + (σ-1)*G p*rBgV p^2*(R φBgV p)^4) ∧
              R₂ (Gt36.bondiGammabar S2T rTε) p₂ = m*R (Gt36.bondiGammabar P_full rBgV) p ∧
              R₂ (R₂ (Gt36.bondiGammabar S2T rTε)) p₂ =
                m*(σ*R (R (Gt36.bondiGammabar P_full rBgV)) p - Λ*(1-σ)*G p))) := by
  intro Cbg hCbg
  obtain ⟨η₀,hη₀,H⟩ := regionIIEpsilonPart2_frozenExistenceWithStripReduction n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨U,VStar,C,hU,hVStar,hC,C₄,hC₄,C₈,hC₈,C₆,hC₆,run⟩ := H η hη
  refine ⟨U,VStar,C,hU,hVStar,hC,C₄,hC₄,C₈,hC₈,C₆,hC₆,?_⟩
  intro uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  obtain ⟨e,Cin,he,hCin,runε⟩ := run uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  refine ⟨e,Cin,he,hCin,?_⟩
  intro ε hε
  obtain ⟨O,r₁,f,Ov,rv,fv,Ot,rt,ft,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,inc,comp,_,fam,ids⟩ := runε ε hε
  refine ⟨O,r₁,f,Ov,rv,fv,Ot,rt,ft,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,inc,comp,?_,ids⟩
  intro u hu' q
  obtain ⟨a,b,c',d,e',_⟩ := fam u hu' q
  exact ⟨a,b,c',d,e'⟩

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- The common development realizes the corrected frozen prefix through the uniform
incoming scalar bound, the seam identities and terminal jets, and the zeroth
lapse comparison on the terminal and small-|u| portion of the seam. -/
theorem regionIIEpsilonPart2_frozenExistenceWithIncomingSize (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∃ C₄ > (0 : ℝ),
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
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)))
          ∧
          (∀ W ∈ Set.Icc tildeVEps 0,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
          (∀ u ∈ Icc uIn uEps, u = uEps ∨ |u|^η ≤ ε →
            |lapseGamma S2T Ω2Tε rTε (u,tildeVEps) - lapseGamma P_full Ω2BgV rBgV (u,VEps)| ≤
              C₄ * ε * |u|^(-2-η)) ∧
          (∀ u ∈ Icc uIn uEps,
            let Dv := b0D uIn
            let O := paperLapse n Ω2BgV
            let R := rBgV ∘ toUV n
            let F := φBgV ∘ toUV n
            (∀ q : KFamily,
              q.value P_full Ω2BgV rBgV φBgV (u,VEps) = q.value Dv O R F (u,vEps) ∧
              q.value S2T Ω2Tε rTε φTε (u,tildeVEps) = q.value D1 Ω2ε rε φε (u,vEps)) ∧
            Gt36.bondiGammabar P_full rBgV (u,VEps) = Gt36.bondiGammabar Dv R (u,vEps) ∧
            Gt36.bondiGammabar S2T rTε (u,tildeVEps) = Gt36.bondiGammabar D1 rε (u,vEps) ∧
            partialU P_full φBgV (u,VEps) = partialU Dv F (u,vEps) ∧
            partialU S2T φTε (u,tildeVEps) = partialU D1 φε (u,vEps) ∧
            (u = uEps → ∀ j : Fin 2,
              (KFamily.scalar j).value S2T Ω2Tε rTε φTε (u,tildeVEps) =
                (1 - ε) * (KFamily.scalar j).value P_full Ω2BgV rBgV φBgV (u,VEps)) ∧
            (u = uEps →
              let p := (u,VEps)
              let p₂ := (u,tildeVEps)
              let R := BdBondi.radial P_full rBgV
              let R₂ := BdBondi.radial S2T rTε
              let G := Gt36.bondiGamma P_full Ω2BgV rBgV
              let G₂ := Gt36.bondiGamma S2T Ω2Tε rTε
              let σ := (1-ε)^2
              let m := (2/G p)^(ε*(2-ε))
              G₂ p₂ = m*G p ∧
              R₂ G₂ p₂ = m*σ*R G p ∧
              R₂ (R₂ G₂) p₂ = m*σ*(R (R G) p + (σ-1)*G p*rBgV p^2*(R φBgV p)^4) ∧
              R₂ (Gt36.bondiGammabar S2T rTε) p₂ = m*R (Gt36.bondiGammabar P_full rBgV) p ∧
              R₂ (R₂ (Gt36.bondiGammabar S2T rTε)) p₂ =
                m*(σ*R (R (Gt36.bondiGammabar P_full rBgV)) p - Λ*(1-σ)*G p))) := by
  intro Cbg hCbg
  obtain ⟨η₀,hη₀,H⟩ := regionIIEpsilonPart2_frozenExistenceWithSeamComparisons n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨U,VStar,C,hU,hVStar,hC,C₄,hC₄,_,_,_,_,run⟩ := H η hη
  refine ⟨U,VStar,C,hU,hVStar,hC,C₄,hC₄,?_⟩
  intro uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  obtain ⟨ε₀,C_in,hε₀,hC_in,runε⟩ := run uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  refine ⟨ε₀,C_in,hε₀,hC_in,?_⟩
  intro ε hε
  obtain ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,incoming,comparison,_,seam⟩ := runε ε hε
  exact ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,incoming,fun u hu hb => (comparison u hu hb).1,seam⟩


set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- The common development realizes the corrected frozen existence prefix
and identifies every comparison field on its two seam charts. -/
theorem regionIIEpsilonPart2_frozenExistenceWithSeam (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)))
          ∧ (∀ u ∈ Icc uIn uEps,
            let Dv := b0D uIn
            let O := paperLapse n Ω2BgV
            let R := rBgV ∘ toUV n
            let F := φBgV ∘ toUV n
            (∀ q : KFamily,
              q.value P_full Ω2BgV rBgV φBgV (u,VEps) = q.value Dv O R F (u,vEps) ∧
              q.value S2T Ω2Tε rTε φTε (u,tildeVEps) = q.value D1 Ω2ε rε φε (u,vEps)) ∧
            Gt36.bondiGammabar P_full rBgV (u,VEps) = Gt36.bondiGammabar Dv R (u,vEps) ∧
            Gt36.bondiGammabar S2T rTε (u,tildeVEps) = Gt36.bondiGammabar D1 rε (u,vEps) ∧
            partialU P_full φBgV (u,VEps) = partialU Dv F (u,vEps) ∧
            partialU S2T φTε (u,tildeVEps) = partialU D1 φε (u,vEps) ∧
            (u = uEps → ∀ j : Fin 2,
              (KFamily.scalar j).value S2T Ω2Tε rTε φTε (u,tildeVEps) =
                (1 - ε) * (KFamily.scalar j).value P_full Ω2BgV rBgV φBgV (u,VEps)) ∧
            (u = uEps →
              let p := (u,VEps)
              let p₂ := (u,tildeVEps)
              let R := BdBondi.radial P_full rBgV
              let R₂ := BdBondi.radial S2T rTε
              let G := Gt36.bondiGamma P_full Ω2BgV rBgV
              let G₂ := Gt36.bondiGamma S2T Ω2Tε rTε
              let σ := (1-ε)^2
              let m := (2/G p)^(ε*(2-ε))
              G₂ p₂ = m*G p ∧
              R₂ G₂ p₂ = m*σ*R G p ∧
              R₂ (R₂ G₂) p₂ = m*σ*(R (R G) p + (σ-1)*G p*rBgV p^2*(R φBgV p)^4) ∧
              R₂ (Gt36.bondiGammabar S2T rTε) p₂ = m*R (Gt36.bondiGammabar P_full rBgV) p ∧
              R₂ (R₂ (Gt36.bondiGammabar S2T rTε)) p₂ =
                m*(σ*R (R (Gt36.bondiGammabar P_full rBgV)) p - Λ*(1-σ)*G p))) := by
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
  obtain ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,_,_,seam⟩ := runε ε hε
  exact ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,seam⟩


set_option linter.unusedVariables false in
/-- The corrected frozen Proposition 6.5 through the closed-strip Bondi
C³ estimates, with the original statement. -/
theorem regionIIEpsilonPart2_frozenExistence (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ))) := by
  intro Cbg hCbg
  obtain ⟨η₀,hη₀,H⟩ := regionIIEpsilonPart2_frozenExistenceWithSeam n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨U,VStar,C,hU,hVStar,hC,run⟩ := H η hη
  refine ⟨U,VStar,C,hU,hVStar,hC,?_⟩
  intro uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  obtain ⟨ε₀,C_in,hε₀,hC_in,runε⟩ := run uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  refine ⟨ε₀,C_in,hε₀,hC_in,?_⟩
  intro ε hε
  obtain ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,_⟩ := runε ε hε
  exact ⟨O₁,r₁,φ₁,OV,rV₁,φV₁,O₂,r₂,φ₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenExistenceWithIncomingSize

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenExistence

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenExistenceWithSeam

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenExistenceWithSeamComparisons
