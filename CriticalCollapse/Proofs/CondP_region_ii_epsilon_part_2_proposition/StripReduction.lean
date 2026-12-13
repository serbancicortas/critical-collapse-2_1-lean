module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.PairedVariation
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.StripWidth
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.OrderZeroPropagation
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Background
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerStrip
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.UpperStrip
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Pointwise
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenBondi
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BackgroundSeam
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.MixedSeam
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.TerminalBondi
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SmallSeamIncoming
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SmallSeamLapse
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerSeamEstimates
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SeamScalarValue
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingScalarSize
public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedBondi
public import CriticalCollapse.Proofs.RrChainD.PrescribedFiniteEstimates
public import CriticalCollapse.Proofs.RrChainD.PrescribedConeCarriers

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam Elem GammaCe Geom LocRi191 NCData RiiX2 Rrx294 RrChainC RrChainD
open scoped ContDiff

private theorem insertIncoming {P B I L Z E S : Prop} (f : P → B → I) (g : P → S → L)
    (z : P → B → S → L → Z) (j : P → B → S → E) (hp : P) (hb : B) (hs : S) :
    P ∧ B ∧ I ∧ L ∧ Z ∧ E ∧ S :=
  ⟨hp,hb,f hp hb,g hp hs,z hp hb hs (g hp hs),j hp hb hs,hs⟩

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- On the corrected development, all eight families have uniform zero-edge sizes and
outgoing slope bounds. On |u|^η ≤ ε their zero-edge differences satisfy the paper weights.
If additionally |Vε| ≤ ε |u|^19, the native seam differences satisfy the audited remainder.
At every incoming time, variation from the zero edge costs at most the frozen width
remainder. The native seam estimate on ε < |u|^η suffices for both family bounds. -/
theorem regionIIEpsilonPart2_frozenExistenceWithStripReduction (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
          ((VEps < 0 ∧ tildeVEps < 0 ∧ |tildeVEps| ≤ 1 ∧
            BijOn tildeV (Icc VEps 0) (Icc tildeVEps 0)) ∧
           ∀ u ∈ Icc uIn uEps, ∀ M ≥ (0:ℝ),
            (ε < |u|^η →
              |Gt36.bondiGammabar D1 rε (u,vEps) -
                Gt36.bondiGammabar (b0D uIn) (rBgV ∘ toUV n) (u,vEps)| ≤ M*ε*|u|^(2-η) ∧
              |partialU D1 φε (u,vEps) - (1-ε)*partialU (b0D uIn) (φBgV ∘ toUV n) (u,vEps)| ≤
                M*ε*|u|^(1-α-η)) →
            ∀ z ∈ Icc VEps 0, ∀ w ∈ Icc tildeVEps 0,
              |Gt36.bondiGammabar S2T rTε (u,w) - Gt36.bondiGammabar P_full rBgV (u,z)| ≤
                (C₄+M+1)*ε*|u|^(2-η) ∧
              |partialU S2T φTε (u,w) - (1-ε)*partialU P_full φBgV (u,z)| ≤
                (C₄+M+1)*ε*|u|^(1-α-η)) ∧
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
              (C₈+2*C₆) * (ε * |u|^(-q.weight-η) + ε * |VEps| * |u|^(-10:ℝ))) ∧
            (let Δ := fun z w => q.value S2T Ω2Tε rTε φTε (u,w) -
                q.scale ε * q.value P_full Ω2BgV rBgV φBgV (u,z)
             (∀ z ∈ Icc VEps 0, ∀ w ∈ Icc tildeVEps 0, |Δ z w - Δ 0 0| ≤
                2*C₆*(ε*|tildeVEps|^(1/2:ℝ)*|u|^(-20:ℝ))) ∧
             ∀ A ≥ (0:ℝ), (ε < |u|^η →
               |q.value D1 Ω2ε rε φε (u,vEps) -
                 q.scale ε * q.value (b0D uIn) (paperLapse n Ω2BgV)
                   (rBgV ∘ toUV n) (φBgV ∘ toUV n) (u,vEps)| ≤
                 A*(ε*|u|^(-q.weight-η) + ε*|VEps| * |u|^(-10:ℝ))) →
               |Δ 0 0| ≤ (C₈+2*A+2*C₆)*ε*|u|^(-q.weight-η) ∧
               ∀ z ∈ Icc VEps 0, ∀ w ∈ Icc tildeVEps 0, |Δ z w| ≤
                 (C₈+2*A+2*C₆)*(ε*|u|^(-q.weight-η) + ε*|tildeVEps|^(1/2:ℝ)*|u|^(-20:ℝ)))) ∧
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
  have hCanon : c = b0c n := by
    have hsq := hcn.trans (b0c_sq_eq n hn).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · exact he
    · linarith only [he, hc, b0Par_c_pos n hn]
  subst c
  intro Cbg hCbg
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨UF,hUF,full⟩ := regionIIEpsilonPart2_fullBackground n hn Λ hΛ
  obtain ⟨UD,hUD,hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UB,hUB,bgData⟩ := regionIIEpsilonPart2_backgroundData n hn Λ hΛ Cbg hCbg
  obtain ⟨US,hUS,eS,heS,heS16,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨Tlo,hTlo,T,hT,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U₀ : ℝ := 1 / (2 * T + 1)
  have hU₀ : 0 < U₀ := by dsimp [U₀]; positivity
  let η₀ := 1 / (4 * (n : ℝ))
  refine ⟨η₀, by dsimp [η₀]; positivity, ?_⟩
  intro η hη
  obtain ⟨UG,hUG,_,eG,heG,heG16,CG,hCG,CJ,hCJ,CK,hCK,run⟩ :=
    strip2GJ_prescribedFiniteSource hn hΛ hη.1 hη.2.le Cbg hCbg
  obtain ⟨UBondi,hUBondi,_,eBondi,heBondi,_,CB,hCB,runBondi⟩ :=
    rr655_onPrescribedMixed hn hΛ hη.1 hη.2.le Cbg hCbg
  obtain ⟨UN,hUN,eN,heN,_,A,hA,lowerLeading⟩ := regionIIEpsilonPart2_lowerSeamLeading hn hΛ
  obtain ⟨UZ,hUZ,eZ,heZ,propagate⟩ := regionIIEpsilonPart2_orderZeroPropagation hn hΛ
    (hCB.trans_le (le_max_right (max CG CJ) CB)) hA
  let UL₀ := min UN UZ
  let eL₀ := min eN eZ
  have hUL₀ := lt_min hUN hUZ
  have heL₀ := lt_min heN heZ
  have hηone : η ≤ 1 := hη.2.le.trans ((div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).2
    (by have hfour : (4:ℝ) ≤ n := by exact_mod_cast hn
        linarith))
  obtain ⟨UM,hUM,eM,heM,CM,hCM,seamIncoming⟩ :=
    regionIIEpsilonPart2_smallSeamIncoming hn hΛ ⟨hη.1,hηone⟩
  let UL := min UL₀ UM
  let eL := min eL₀ eM
  have hUL := lt_min hUL₀ hUM
  have heL := lt_min heL₀ heM
  obtain ⟨UT,hUT,eT,heT,B,hB,terminalValue⟩ := regionIIEpsilonPart2_terminalScalarValue hn hΛ
  obtain ⟨UX₀,hUX₀,eX,heX,CX,hCX,smallLapse⟩ := regionIIEpsilonPart2_smallSeamLapseRadius hn hΛ
    (max (max CG CJ) CB) (1+A) (hCB.trans_le (le_max_right _ _)).le
  obtain ⟨UE₀,hUE₀,CE,hCE,backgroundEndpoint⟩ := regionIIEpsilonPart2_fullBackgroundEndpoint hn hΛ hCbg
  obtain ⟨UFam,hUFam,CFam,hCFam,bgSlopes⟩ := regionIIEpsilonPart2_fullBackgroundFamilySlopes hn hΛ
  let UE := min UE₀ UFam
  have hUE := lt_min hUE₀ hUFam
  let UX := min UX₀ UE
  have hUX := lt_min hUX₀ hUE
  let Ubase₀ := min (1/2) (min U₀ (min UF (min UD (min UB (min US (min UG UBondi))))))
  have hUbase₀ : 0 < Ubase₀ := lt_min (by norm_num)
    (lt_min hU₀ (lt_min hUF (lt_min hUD (lt_min hUB (lt_min hUS (lt_min hUG hUBondi))))))
  let Ubase := min Ubase₀ UX
  have hUbase := lt_min hUbase₀ hUX
  let U := min Ubase (min UL UT)
  have hU : 0 < U := lt_min hUbase (lt_min hUL hUT)
  have hbase : U ≤ Ubase₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hUX' : U ≤ UX := (min_le_left _ _).trans (min_le_right Ubase₀ UX)
  refine ⟨U, 1, max (max CG CJ) CB, hU, one_pos, hCB.trans_le (le_max_right _ _), max CX CM, hCX.trans_le (le_max_left _ _),
    max (max CG CJ) CB + CE, add_pos (hCB.trans_le (le_max_right _ _)) hCE,
    max CFam (4*(max (max CG CJ) CB)^2), hCFam.trans_le (le_max_left _ _), ?_⟩
  intro uIn hu V₀ hV Ω2 r φ Ω2V rV φV hBg
  have hU₁ : U ≤ 1/2 := hbase.trans (min_le_left _ _)
  have hU₀' : U ≤ U₀ := hbase.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUF' : U ≤ UF :=
    hbase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUD' : U ≤ UD :=
    hbase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUB' : U ≤ UB :=
    hbase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hUS' : U ≤ US :=
    hbase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hGorB : U ≤ min UG UBondi :=
    hbase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hUG' := hGorB.trans (min_le_left _ _)
  have hUBondi' := hGorB.trans (min_le_right _ _)
  have hCut {u : ℝ} (h : U ≤ u) : uIn ∈ Ico (-u) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu₁ : -1 < uIn := by linarith only [hu.1, hU₁]
  have he1 : 0 < eps1 uIn := by
    unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne)]
    rw [one_mul,abs_of_neg hu.2]
    linarith
  obtain ⟨hFull, hSol, hPos, hAgreeV, hAgreePaper⟩ :=
    full uIn (hCut hUF') V₀ hV.1 Cbg Ω2 r φ Ω2V rV φV hBg
  let Ωb : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 0 then 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) *
      Ω2 (p.1, -|p.2| ^ (2 * (n : ℝ))) else Ω2V p
  let rb : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 0 then r (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
  let φb : ℝ × ℝ → ℝ := fun p =>
    if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
  have hPaperDom := hDomain _ hcn uIn (hCut hUD')
  have hBg' := regionIIEpsilonPart2_fullBackgroundPredicate hΛ hBg hPaperDom hAgreeV hAgreePaper
  obtain ⟨hJets, hCentre, hCurve, hExt⟩ := bgData uIn (hCut hUB') V₀ hV.1 Ωb rb φb hBg' hSol
  let ebase₀ := min (min eG eBondi) (min eS (eps1 uIn))
  let ebase := min ebase₀ eX
  let e := min ebase (min eL eT)
  have he : 0 < e := lt_min (lt_min (lt_min (lt_min heG heBondi) (lt_min heS he1)) heX) (lt_min heL heT)
  let c := b0c n
  let δ := 2-alphaC c
  have hc01 := (b0Par_c_sq_mem n hn).1
  have hδ : 0 < δ := by
    change 0 < 2-c^2*(c^2+1)
    nlinarith only [mul_pos (sub_pos.mpr hc01.2) (show 0 < c^2+2 by positivity)]
  let M := B + A/δ + |Real.log (-uIn)|
  obtain ⟨Cin,hCin,sizeOnCone⟩ :=
    regionIIEpsilonPart2_incomingSizeFromSeam (u := uIn) (c := c) (N := (n:ℝ))
      (M := M) (C := max (max CG CJ) CB) (hCB.trans_le (le_max_right _ _)).le
  obtain ⟨eEnd,heEnd,_,hendSmall⟩ := BdSmall2.bdSmall hη.1 (le_refl (1:ℝ))
  let Aγ := max 1 CE
  let κ := Aγ⁻¹*(4:ℝ)^(-(c^2+2))
  have hAγ : 0 < Aγ := zero_lt_one.trans_le (le_max_left _ _)
  have hκ : 0 < κ := mul_pos (inv_pos.mpr hAγ) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨eWidth,heWidth,width⟩ := regionIIEpsilonPart2_stripWidthCutoff hn₁ hκ
  obtain ⟨eThin,heThin,thin⟩ := regionIIEpsilonPart2_hardWidthCutoff hn₁ hη.1 (by norm_num : (0:ℝ) < 19)
  refine ⟨min e (min eEnd (min eWidth eThin)), Cin, lt_min he (lt_min heEnd (lt_min heWidth heThin)), hCin, ?_⟩
  intro ε hε' t cε α N nε v V P_bg D_bg D_bgV P_full Ω2BgV rBgV φBgV RIε S1 D1 coordVε S1V χ W S2V S2T
  have hε : ε ∈ Ioo 0 e := ⟨hε'.1,hε'.2.trans_le (min_le_left _ _)⟩
  have heG' : ε ≤ eG := ((hε.2.le.trans (min_le_left _ _)).trans (min_le_left ebase₀ eX)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have heBondi' : ε ≤ eBondi := ((hε.2.le.trans (min_le_left _ _)).trans (min_le_left ebase₀ eX)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have heS' : ε ≤ eS := ((hε.2.le.trans (min_le_left _ _)).trans (min_le_left ebase₀ eX)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he1' : ε < eps1 uIn := ((hε.2.trans_le (min_le_left _ _)).trans_le (min_le_left ebase₀ eX)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have he16 := heG'.trans heG16
  have ⟨hut,ht⟩ := (bn01_between_iff hu.2 hu₁ hε.1).2 he1'
  have hvSource : epsilonSeam (b0c n) Λ ε = v :=
    congrFun (Eps290.vCurveEps_eq_vCurve (b0c n) Λ ε) (uEps ε)
  have hVSource : epsilonVSeam n (b0c n) Λ ε = b0Vchart n (epsilonSeam (b0c n) Λ ε) := rfl
  have hVFrozen : V = b0Vchart n v := rfl
  have ⟨htv,hvb,hb,hLV,hVB⟩ :=
    hSeam uIn hu.2 (hAbs.trans hUS') ε hε.1 heS' hut
  rw [hvSource] at htv hvb
  have hv : v < 0 := hvb.trans hb
  have hVneg : b0Vchart n v < 0 := b0Vchart_neg hv
  obtain ⟨K,J,O,G,XL,d,hMax,hDer,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hORay,
      D₀,E₀,hED₀,hEO₀,hER₀,hEF₀,hCover,hG,hJ,hCompact⟩ :=
    run uIn (hCut hUG') V₀ hV Ωb rb φb ⟨hSol,hCentre⟩ hExt hCurve ε hε.1 heG' he1'
  have hChartSeam := strip2G_wholeCone_seamChart hn₁ (htv.trans hvb) htv.le hvb.le hb hK
    (fun z => (hDer z).1)
  have hNativeTrace := strip2G_wholeCone_negativeTrace hn₁ htv hvb hb hV.1.le hK hDer hNeg hTrace
  have hJv : J (b0Vchart n v) = 2 * (n : ℝ) * |b0Vchart n v| ^ (2 * (n : ℝ) - 1) := by
    rw [hChartSeam.2, outgoingJacobian_sourceFormula n hVneg]
    have he : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    rw [he]
  have hTopPos := regionIIEpsilonPart2_mixedTerminalSlope d
    ((b0Vchart_neg (n := n) ht).trans hV.1) hChart hDer
    (fun z hz => show (t,z) ∈ b0P n uIn V₀ from ⟨hut.le,ht,hz.1,hz.2⟩)
    (hSol.2.2.2.1.differentiableOn (by norm_num))
    (fun z hz => hPos _ ⟨hut.le,ht,hz.1,hz.2⟩) (fun z hz => (hTrace z hz).1)
  have hTop : v ≤ K V₀ := by
    rw [← hChartSeam.1]
    exact (hChart.mapsTo ⟨(b0Vchart_le_iff hn₁ ht hv).2 htv.le,hVneg.le.trans hV.1.le⟩).2
  have hCover' : strip2 uIn t (b0Vchart n v) ⊆
      (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain := by
    simpa only [hVSource,hvSource,t,uEpsVal,uEps] using hCover
  have hCorner : (uIn,v) ∈ d.domain := by
    have h := hCover' (show (uIn,b0Vchart n v) ∈ strip2 uIn t (b0Vchart n v) from
      ⟨le_rfl,hut.le,le_rfl,hVneg.le⟩)
    change (uIn,K (b0Vchart n v)) ∈ d.domain at h
    rwa [hChartSeam.1] at h
  have hce : cε ≠ 0 :=
    (mul_pos (by linarith only [he16] : 0 < 1 - ε) (b0Par_c_pos n hn)).ne'
  have hce₁ : (cEps (b0c n) ε)^2 < 1 := by
    have h := (b0Par_c_sq_mem n hn).1
    exact ((rrP_parameterShifts h.1 h.2 hε.1.le he16).2.2.2.2.1).trans_lt h.2
  have hSmall : |uIn| <
      (curveCoeffEps (b0c n) Λ ε) ^ (-(1 / ((cEps (b0c n) ε) ^ 2 + 1))) := by
    let B := curveCoeffEps (b0c n) Λ ε
    let q := (cEps (b0c n) ε)^2 + 1
    have hq : 0 < q := by dsimp [q]; positivity
    have hB := hCoeff (b0c n) ε hcn hε.1.le he16
    have hB₀ : 0 < B := hTlo.trans_le hB.1
    have hx : 0 < |uIn| := abs_pos.mpr hu.2.ne
    have hx₁ : |uIn| ≤ 1 := (hAbs.trans hU₁).trans (by norm_num)
    have hPow : |uIn| ^ q ≤ |uIn| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx₁
        (show 1 ≤ q by dsimp [q]; nlinarith only [sq_nonneg (cEps (b0c n) ε)])
    have hTU : T * U₀ < 1 := by
      dsimp only [U₀]
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have hProduct := (mul_le_mul hB.2 (hPow.trans (hAbs.trans hU₀'))
      (Real.rpow_nonneg hx.le _) hT.le).trans_lt hTU
    change |uIn| < B ^ (-(1 / q))
    apply (Real.rpow_lt_rpow_iff hx.le (Real.rpow_nonneg hB₀.le _) hq).mp
    rw [← Real.rpow_mul hB₀.le, show -(1/q)*q = -1 by field_simp, Real.rpow_neg_one]
    rw [← one_div]
    exact (lt_div_iff₀ hB₀).2 (by simpa [mul_comm] using hProduct)
  have hPaperTrace (z : ℝ) (hz : z ∈ Icc t v) :
      d.radius (t,z) = r (t,z) ∧ d.scalar (t,z) = (1 - ε) * φ (t,z) := by
    have hzD : (t,z) ∈ b0D uIn := ⟨hut.le,hz.1,hz.2.trans_lt hv⟩
    have h := hNativeTrace z hz
    exact ⟨h.2.1.trans (hAgreePaper.2.1 hzD),
      h.2.2.2.trans (congrArg ((1 - ε) * ·) (hAgreePaper.2.2 hzD))⟩
  obtain ⟨hD₁,hLower,hCenter,hLowerTrace,hLowerPos,hLowerV,hLowerFields,_⟩ :=
    regionIIEpsilonPart2_lowerCharts hut ht hΛ hce hce₁ hSmall hTop d hCorner hTopPos hPaperTrace
  have hCD := NonColl.nonCollapsingDataDefinition_centerNormalization hut
    (fun x hx => by
      unfold phiCenterLog
      exact (differentiableAt_id.neg.log (neg_pos.mpr (hx.2.trans_lt ht)).ne').const_mul _) d
  obtain ⟨D,E,hDom,hDO,hDR,hDF,hED,hEO,hER,hEF,hSourceTrace⟩ :=
    strip2G_prescribedConeCarriers hn hΛ hut
      (show uEps ε < epsilonSeam (b0c n) Λ ε from hvSource ▸ htv)
      (show epsilonSeam (b0c n) Λ ε < b0vC n Λ (uEps ε) from hvSource ▸ hvb)
      hb hV.1 ⟨hSol,hJets,hCentre⟩ hExt hK hDer hChart rfl d hCD
      (fun z hz => ⟨(hTrace z hz).1,(hTrace z hz).2.2⟩)
  have hETrace (z : ℝ) (hz : z ∈ Icc (b0Vchart n v) 0) :
      d.radius (t,K z) = rb (t,z) ∧ d.lapse (t,K z) * J z = E.OmegaEpsSq (t,z) ∧
      d.scalar (t,K z) = (1 - ε) * φb (t,z) := by
    have hz' : z ∈ Icc (b0VGamma n t) V₀ :=
      ⟨((b0Vchart_le_iff hn₁ ht hv).2 htv.le).trans hz.1,hz.2.trans hV.1.le⟩
    have hz'' : z ∈ Icc (epsilonVSeam n (b0c n) Λ ε) V₀ := by
      rw [hVSource,hvSource]
      exact ⟨hz.1,hz'.2⟩
    exact ⟨(hTrace z hz').1, (hSourceTrace z hz'').symm, (hTrace z hz').2.2⟩
  -- Replace the source seam indices together so the carrier retains its dependent type.
  have hUpper := regionIIEpsilonPart2_upperStrip (c := b0c n) hn₁ hΛ hut
    (show t < epsilonSeam (b0c n) Λ ε from hvSource ▸ htv)
    (show epsilonSeam (b0c n) Λ ε < 0 from hvSource ▸ hv) hV.1
    (mul_nonneg hε.1.le (by linarith only [he16])) d hChart hDer
    (show K (b0Vchart n (epsilonSeam (b0c n) Λ ε)) = epsilonSeam (b0c n) Λ ε by
      rw [hvSource]; exact hChartSeam.1)
    (show J (b0Vchart n (epsilonSeam (b0c n) Λ ε)) =
      2 * (n : ℝ) * |b0Vchart n (epsilonSeam (b0c n) Λ ε)| ^ (2 * (n : ℝ) - 1) by
      rw [hvSource]; exact hJv)
    hCover hSol hPos E hED hEO hER
    (fun z hz => hETrace z (by simpa only [hvSource] using hz))
  let β := epsilonVSeam n (b0c n) Λ ε
  let F := tildeVMap (b0P n uIn V₀) (b0c n) t ε Ωb rb
  let iF := Function.invFunOn F (Icc β 0)
  let O₂ : ℝ × ℝ → ℝ := fun p => d.lapse (p.1,K (iF p.2)) *
    derivWithin K (Icc β 0) (iF p.2) * Real.exp (-coneLogJacobian E ((b0c n) ^ 2) (iF p.2))
  let R₂ : ℝ × ℝ → ℝ := fun p => d.radius (p.1,K (iF p.2))
  let Φ₂ : ℝ × ℝ → ℝ := fun p => d.scalar (p.1,K (iF p.2))
  let w := fun p : ℝ × ℝ => (p.1, inverseVChart nε p.2)
  have hF : χ = F := by
    change tildeVMap P_full (b0c n) t ε Ωb rb = F
    rw [show P_full = b0P n uIn V₀ from hFull]
  have hβ : β = V := by dsimp only [β]; rw [hVSource,hvSource, hVFrozen]
  have hDomain₂ : S2T = (fun p : ℝ × ℝ => (p.1,F p.2)) '' strip2 uIn t β := by
    change (fun p : ℝ × ℝ => (p.1,χ p.2)) '' strip2 uIn t V = _
    rw [hF,hβ]
  obtain ⟨hWneg,hUpperImage,hUpperSol,hUpperPos,hUpperSeam,hUpperTrace⟩ := hUpper
  have hRay (z : ℝ) (hz : z ∈ Icc (b0VGamma n t) 0) : (t,z) ∈ b0P n uIn V₀ :=
    ⟨hut.le,ht,hz.1,hz.2.trans hV.1.le⟩
  have hRad (z : ℝ) (hz : z ∈ Icc (b0VGamma n t) 0) : 0 ≤ rb (t,z) := by
    rcases hz.2.lt_or_eq with hz' | rfl
    · have hD : (t,z) ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D hn₁]
        exact ⟨hut.le,ht,hz.1,hz'⟩
      obtain ⟨p,hp,hpEq⟩ := hD
      have hr := (hBg'.2.1.1 p (hPaperDom.symm ▸ hp)).1
      change 0 ≤ rb (toUV n p) at hr
      rwa [hpEq] at hr
    · have hzP : (t,(0 : ℝ)) ∈ regionIIV n (b0c n) Λ uIn ∪ regionExt uIn V₀ :=
        Or.inr ⟨hut.le,ht,le_rfl,hV.1.le⟩
      exact ((hBg'.2.2.2.2.2.2.1 _ hzP).1).le
  have hGamma0 : Gt36.bondiGamma (b0P n uIn V₀) Ωb rb (t,b0VGamma n t) = 2 := by
    have ha := hCentre t ⟨hut.le,ht⟩
    let j := 2 * (n : ℝ) * |b0VGamma n t| ^ (2 * (n : ℝ) - 1)
    have hj : 0 < j := by
      dsimp [j]
      exact mul_pos (mul_pos two_pos hn₀)
        (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) ht).ne) _)
    have hp : (t,t) ∈ b0D uIn := ⟨hut.le,le_rfl,ht⟩
    have hLapse := (hBg'.2.1.2 (t,t) (hPaperDom.symm ▸ hp) rfl).2.2.2.2.1
    change Ωb (t,b0VGamma n t) / j = 1 at hLapse
    have hG0 := (div_eq_one_iff_eq hj.ne').1 hLapse
    have hR0 := (div_eq_iff hj.ne').1 ha.2.2.2
    change Ωb (t,b0VGamma n t) / partialV (b0P n uIn V₀) rb (t,b0VGamma n t) = 2
    rw [hG0, hR0]
    field_simp [hj.ne']
  have hβneg : β < 0 := by rw [hβ,hVFrozen]; exact hVneg
  have hβlow : b0VGamma n t ≤ β := by
    rw [hβ,hVFrozen]
    exact (b0Vchart_le_iff hn₁ ht hv).2 htv.le
  have ht₁ : |t| ≤ 1 := by
    have htt : t < 0 := ht
    have hut' : uIn < t := hut
    have hLow : -U ≤ uIn := hu.1
    rw [abs_of_neg htt]
    linarith only [hut', hLow, hU₁]
  have hChartAbs : ∀ z ∈ Icc β 0, |F z| ≤ |z| :=
    regionIIEpsilonPart2_chart_abs_le hSol ht₁ (mul_nonneg hε.1.le (by linarith only [he16]))
      hβlow hβneg.le hRay hRad (fun z hz => hPos _ (hRay z hz)) hGamma0
  refine ⟨d.lapse,d.radius,d.scalar,
    (fun p => d.lapse (w p) * derivWithin (inverseVChart nε) (Iio 0) p.2),
    d.radius ∘ w,d.scalar ∘ w,O₂,R₂,Φ₂,hut,hLower,hCenter,hLowerTrace,hLowerPos,
    hLowerV,hLowerFields,?_,?_,?_,?_,?_⟩
  · exact hDomain₂.symm ▸ hUpperSol
  · exact hDomain₂.symm ▸ hUpperPos
  · change ∀ u ∈ Icc uIn t,
      R₂ (u,F β) = d.radius (u,epsilonSeam (b0c n) Λ ε) ∧
      Φ₂ (u,F β) = d.scalar (u,epsilonSeam (b0c n) Λ ε) ∧
      O₂ (u,F β) * deriv F β = 2 * N * |β| ^ (2 * N - 1) *
        d.lapse (u,epsilonSeam (b0c n) Λ ε) at hUpperSeam
    change ∀ u ∈ Icc uIn t,
      R₂ (u,χ V) = d.radius (u,v) ∧ Φ₂ (u,χ V) = d.scalar (u,v) ∧
      O₂ (u,χ V) * deriv χ V = 2 * N * |V| ^ (2 * N - 1) * d.lapse (u,v)
    rw [hF, ← hβ, ← hvSource]
    exact hUpperSeam
  · change ∀ z ∈ Icc β 0,
      R₂ (t,F z) = rb (t,z) ∧ Φ₂ (t,F z) = (1 - ε) * φb (t,z) ∧
      O₂ (t,F z) = |t| ^ (-(ε * (b0c n) ^ 2 * (2 - ε))) * Ωb (t,z) at hUpperTrace
    change ∀ z ∈ Icc V 0,
      R₂ (t,χ z) = rb (t,z) ∧ Φ₂ (t,χ z) = (1 - ε) * φb (t,z) ∧
      O₂ (t,χ z) = |t| ^ (-(ε * (b0c n) ^ 2 * (2 - ε))) * Ωb (t,z)
    rw [hF, ← hβ]
    exact hUpperTrace
  · have hPaperC : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb)
        (rb ∘ toUV n) (φb ∘ toUV n) := by
      have hDom' : regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn = b0D uIn := hPaperDom
      rw [← hDom']
      exact hBg'.2.1
    have hQ : D1 = kM uIn t (epsilonSeam c Λ ε) := by rw [hvSource]; exact hD₁
    have nativeTrace (z : ℝ) (hz : z ∈ Icc t (epsilonSeam c Λ ε)) :
        d.radius (t,z) = rb (toUV n (t,z)) ∧ d.scalar (t,z) = (1-ε)*φb (toUV n (t,z)) := by
      rw [hvSource] at hz
      exact ⟨(hNativeTrace z hz).2.1,(hNativeTrace z hz).2.2.2⟩
    have nativePos (z : ℝ) (hz : z ∈ Icc t (epsilonSeam c Λ ε)) :
        0 < partialV (kM uIn t (epsilonSeam c Λ ε)) d.radius (t,z) := by
      rw [← hQ]
      apply hLowerPos
      change (t,z) ∈ D1
      rw [hQ]
      exact ⟨hut.le,le_rfl,hz⟩
    have hUL' : U ≤ UL := (min_le_right _ _).trans (min_le_left _ _)
    have hLowerCut : ε ∈ Ioo 0 (min eL (eps1 uIn)) :=
      ⟨hε.1,lt_min (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) he1'⟩
    have subcut {e' : ℝ} (hle : eL ≤ e') : ε ∈ Ioo 0 (min e' (eps1 uIn)) :=
      ⟨hLowerCut.1,hLowerCut.2.trans_le (min_le_min_right _ hle)⟩
    have hNative := lowerLeading uIn (hCut (hUL'.trans ((min_le_left _ _).trans (min_le_left _ _))))
      V₀ hV.1 Ωb rb φb hSol hPaperC ε (subcut ((min_le_left _ _).trans (min_le_left _ _))) hut (hvSource.symm ▸ htv)
      d.lapse d.radius d.scalar (hQ ▸ hLower) (hQ ▸ hCenter)
      nativePos nativeTrace
    apply insertIncoming
    · intro pointRows bondiRows
      have hTermCut : ε ∈ Ioo 0 (min eT (eps1 uIn)) :=
        ⟨hε.1,lt_min (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) he1'⟩
      have hUpperT : cEps c ε ^ 2 ≤ c^2 :=
        (rrP_parameterShifts hc01.1 hc01.2 hε.1.le he16).2.2.2.2.1
      have hα : alphaC (cEps c ε) ≤ alphaC c :=
        mul_le_mul hUpperT (by linarith only [hUpperT]) (by positivity) (sq_nonneg c)
      have hEnd := terminalValue uIn (hCut ((min_le_right _ _).trans (min_le_right _ _)))
        V₀ hV.1 Ωb rb φb hSol hPaperC ε hTermCut hut.le (hvSource.symm ▸ htv.le) (hvSource.symm ▸ hv)
      have hEnd' := (nativeTrace _ ⟨hvSource.symm ▸ htv.le,le_rfl⟩).2
      change |(1-ε)*φb (toUV n (t,epsilonSeam c Λ ε))+cEps c ε*Real.log (-t)| ≤ B at hEnd
      rw [← hEnd'] at hEnd
      have hs : epsilonSeam c Λ ε = v := hvSource
      rw [hs] at hEnd
      have hDu (x : ℝ) (hx : x ∈ Icc uIn t) :
          abs (partialU D1 d.scalar (x,v)-cEps c ε/|x|) ≤ A*|x|^(1-alphaC (cEps c ε)) := by
        rw [hQ,← hs]
        exact (hNative x hx).2.2
      have hBoundAtSeam := regionIIEpsilonPart2_seamScalarIntegral hut.le ht hu₁.le hδ hA.le
        (Q := D1) (v := v)
        (fun x hx => by change (x,v) ∈ D1; rw [hQ,hs]; exact ⟨hx.1,hx.2,hx.2.trans htv.le,le_rfl⟩)
        (hLower.2.2.2.2.1.differentiableOn (by norm_num))
        (fun x hx => (hDu x hx).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hx.2.trans_lt ht).ne)
            (by rw [abs_of_neg (hx.2.trans_lt ht)]; linarith only [hu₁,hx.1])
            (by change 2-alphaC c-1 ≤ 1-alphaC (cEps c ε); linarith only [hα])) hA.le)) hEnd
      have hceAbs : |cEps c ε| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hUpperT,hc01.2],
        by nlinarith only [hUpperT,hc01.2]⟩
      have hVal : |d.scalar (uIn,v)| ≤ M := by
        have h := abs_sub_le (d.scalar (uIn,v)+cEps c ε*Real.log (-uIn)) (0:ℝ)
          (cEps c ε*Real.log (-uIn))
        simp only [add_sub_cancel_right,sub_zero,zero_sub,abs_neg,abs_mul] at h
        exact h.trans (add_le_add hBoundAtSeam (mul_le_of_le_one_left (abs_nonneg _) hceAbs))
      have hDm : S2T = strip2 uIn t (F β) := hDomain₂.trans hUpperImage
      have hW : W = F β := by change χ V = F β; rw [hF,hβ]
      have hRayIn (z : ℝ) (hz : z ∈ Icc W 0) : (uIn,z) ∈ S2T := by
        rw [hDm,← hW]
        exact ⟨le_rfl,hut.le,hz⟩
      have hφseam := (hUpperSeam uIn ⟨le_rfl,hut.le⟩).2.1
      change Φ₂ (uIn,F β) = d.scalar (uIn,epsilonSeam c Λ ε) at hφseam
      rw [← hW,hvSource] at hφseam
      have hWsize : |W| ≤ 1 := by
        rw [hW]
        apply (hChartAbs β ⟨le_rfl,hβneg.le⟩).trans
        rw [hβ,hVFrozen,abs_of_neg hVneg]
        change -(-|v|^(1/(2*(n:ℝ)))) ≤ 1
        rw [neg_neg]
        apply Real.rpow_le_one (abs_nonneg _) _ (chartExp_pos hn₁).le
        rw [abs_of_neg hv]
        linarith only [hu₁,hut,htv]
      apply sizeOnCone (r := R₂) (φ := Φ₂) (by rw [hW]; exact hWneg.le) hWsize (by exact_mod_cast hn₁)
        hRayIn (hDomain₂.symm ▸ hUpperSol.2.2.2.2.1.differentiableOn (by norm_num))
        (hφseam.symm ▸ hVal)
      · intro z hz
        obtain ⟨p,hp,heq⟩ := hRayIn z hz
        have hu' := congrArg Prod.fst heq
        have hz' := congrArg Prod.snd heq
        change p.1 = uIn at hu'
        change χ p.2 = z at hz'
        have h := (pointRows p hp).2.2.2.2.2.2.1
        simpa only [hu',hz'] using h
      · intro z hz
        have h := (bondiRows (uIn,z) (hRayIn z hz)).2.2.2.2.2.2.2
        exact ⟨h.1,h.2.1,h.2.2.1⟩
    · intro rows ids u hu' hbranch
      have hsmall : |u|^η ≤ ε := hbranch.elim (fun hut' => by
        rw [hut']
        simpa only [t,uEpsVal,uEps,one_mul] using hendSmall ε hε.1 (hε'.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))) id
      have hp : (u,V) ∈ S2V := ⟨hu'.1,hu'.2,le_rfl,(hVFrozen.symm ▸ hVneg).le⟩
      have hupper := (rows (u,V) hp).2.2.2.1
      have hq : (u,W) ∈ S2T := ⟨(u,V),hp,rfl⟩
      have hgs : IsDoubleNullSolution 3 Λ S2T O₂ R₂ Φ₂ := hDomain₂.symm ▸ hUpperSol
      have hpositive : ∀ p ∈ S2T, 0 < R₂ p ∧ 0 < partialV S2T R₂ p :=
        hDomain₂.symm ▸ hUpperPos
      have hcut : ε ∈ Ioo 0 (min eX (eps1 uIn)) :=
        ⟨hε.1,lt_min ((hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right ebase₀ eX)) he1'⟩
      obtain ⟨hl,hproduct⟩ := smallLapse uIn (hCut (hUX'.trans (min_le_left _ _))) V₀ hV.1 Ωb rb φb hSol hPaperC hPos ε hcut
        u hu' η hsmall (lapseGamma S2T O₂ R₂ (u,W)) W
        (div_pos (hgs.2.2.2.2.2.1 _ hq) (hpositive _ hq).2).le hupper
      change |lapseGamma S2T O₂ R₂ (u,W) -
        Gt36.bondiGamma (b0P n uIn V₀) Ωb rb (u,b0Vchart n (epsilonSeam (b0c n) Λ ε))| ≤ _ at hl
      rw [hvSource,← hVFrozen] at hl
      have grow {a K p : ℝ} (H : a ≤ K*ε*|u|^p) (hle : K ≤ max CX CM) :
          a ≤ max CX CM*ε*|u|^p :=
        H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hε.1.le)
          (Real.rpow_nonneg (abs_nonneg _) _))
      constructor
      · change |lapseGamma S2T O₂ R₂ (u,W) - Gt36.bondiGamma P_full Ωb rb (u,V)| ≤ _
        rw [show P_full = b0P n uIn V₀ from hFull]
        exact grow hl (le_max_left _ _)
      constructor
      · have hx := abs_pos.mpr (hu'.2.trans_lt ht).ne
        have hx1 : |u| ≤ 1 := by rw [abs_of_neg (hu'.2.trans_lt ht)]; linarith only [hu₁,hu'.1]
        have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx1
          (by nlinarith only [sq_nonneg (cEps c ε)] : (1:ℝ) ≤ (cEps c ε)^2+2)
        rw [Real.rpow_one] at hpow
        have hraw := le_of_abs_le (hNative u hu').1
        have hTop : R₂ (u,W) = d.radius (u,epsilonSeam c Λ ε) := by
          change R₂ (u,χ V) = _
          rw [hF,← hβ]
          exact (hUpperSeam u hu').1
        have hRad : |R₂ (u,W)| ≤ (1+A)*|u| := by
          rw [abs_of_pos (hpositive _ hq).1,hTop]
          linarith only [hraw,mul_le_mul_of_nonneg_left hpow hA.le,hx.le]
        have hProd := hproduct _ hRad
        change |(-Λ)*Gt36.bondiGamma S2T O₂ R₂ (u,W)*R₂ (u,W) -
          (-Λ)*Gt36.bondiGamma (b0P n uIn V₀) Ωb rb (u,b0Vchart n (epsilonSeam c Λ ε))*
            rb (u,b0Vchart n (epsilonSeam c Λ ε))| ≤ _ at hProd
        rw [hvSource,← hVFrozen] at hProd
        have hpbg : (u,V) ∈ b0P n uIn V₀ := ⟨hu'.1,hu'.2.trans_lt ht,
          hVFrozen.symm ▸ (b0Vchart_le_iff hn₁ (hu'.2.trans_lt ht) hv).2 (hu'.2.trans htv.le),
          (hVFrozen.symm ▸ hVneg).le.trans hV.1.le⟩
        have hDom := hDomain₂.trans hUpperImage
        have hcl : S2T ⊆ closure (interior S2T) := by
          rw [hDom,strip2_closureInterior hut hWneg]
        change |BdBondi.radial S2T R₂ (Gt36.bondiGammabar S2T R₂) (u,W) -
          BdBondi.radial P_full rb (Gt36.bondiGammabar P_full rb) (u,V)| ≤ _
        rw [show P_full = b0P n uIn V₀ from hFull,
          BdBondi.bdBondi_gammabar_radial hgs hq (hcl hq),
          BdBondi.bdBondi_gammabar_radial hSol hpbg (regionIIEpsilonPart2_fullBackgroundClosure hn₁ hu.2 hV.1 hpbg)]
        exact grow hProd (le_max_left _ _)
      · have H := seamIncoming uIn (hCut (hUL'.trans (min_le_right _ _))) V₀ hV.1
          Ωb rb φb hSol hPos hPaperC ε (subcut (min_le_right _ _)) d.lapse d.radius d.scalar
          (hQ ▸ hLower) (hQ ▸ hCenter) nativePos nativeTrace u hu' hbranch
        change |Gt36.bondiGammabar (kM uIn t (epsilonSeam c Λ ε)) d.radius (u,epsilonSeam c Λ ε) -
          Gt36.bondiGammabar (b0D uIn) (rb ∘ toUV n) (u,epsilonSeam c Λ ε)| ≤ _ ∧
          |partialU (kM uIn t (epsilonSeam c Λ ε)) d.scalar (u,epsilonSeam c Λ ε) -
          (1-ε)*partialU (b0D uIn) (φb ∘ toUV n) (u,epsilonSeam c Λ ε)| ≤ _ at H
        rw [← hQ,hvSource] at H
        have hID := ids u hu'
        rw [hID.2.2.1,hID.2.1,hID.2.2.2.2.1,hID.2.2.2.1]
        exact ⟨grow H.1 (le_max_right _ _),grow H.2 (le_max_right _ _)⟩
    · intro rows bondiRows ids small
      let C₄ := max CX CM
      have hC₄ := hCX.trans_le (le_max_left CX CM)
      have hgs : IsDoubleNullSolution 3 Λ S2T O₂ R₂ Φ₂ := hDomain₂.symm ▸ hUpperSol
      have hpositive : ∀ p ∈ S2T, 0 < R₂ p ∧ 0 < partialV S2T R₂ p := hDomain₂.symm ▸ hUpperPos
      have hDm : S2T = strip2 uIn t W := by
        change S2T = strip2 uIn t (χ V); rw [hF,← hβ]; exact hDomain₂.trans hUpperImage
      have hW0 : W < 0 := by change χ V < 0; rw [hF,← hβ]; exact hWneg
      have hW1 : |W| ≤ 1 := by
        change |χ V| ≤ 1; rw [hF,← hβ]
        apply (hChartAbs β ⟨le_rfl,hβneg.le⟩).trans
        rw [hβ,hVFrozen]; change |- |v|^(1/(2*(n:ℝ)))| ≤ 1
        rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_one (abs_nonneg _) ((abs_le_abs_of_nonpos hv.le htv.le).trans ht₁) (by positivity)
      have chart := strip2G_actualChartC4 (a := (b0c n)^2) E hβneg hV.1.le
      simp only [hED,hEO,hER] at chart
      change DoubleNull.IsIncrDiffeoOn 4 F iF (Icc β 0) (Icc (F β) 0) at chart
      refine ⟨⟨(hVFrozen.symm ▸ hVneg),hW0,hW1,?_⟩,?_⟩
      · change BijOn χ (Icc V 0) (Icc (χ V) 0)
        rw [hF,← hβ]
        exact ⟨chart.mapsTo,chart.strictMonoOn.injOn,fun _ hw => ⟨_,chart.mapsTo_inv hw,chart.rightInvOn hw⟩⟩
      intro u hui M hM native z hz w hw
      have mem z' (hz' : z' ∈ Icc W 0) : (u,z') ∈ S2T := hDm.symm ▸ ⟨hui.1,hui.2,hz'⟩
      have cl : S2T ⊆ closure (interior S2T) := by rw [hDm,strip2_closureInterior (show uIn < t from hut) hW0]
      have hRseam : R₂ (u,W) = d.radius (u,epsilonSeam c Λ ε) := by
        change R₂ (u,χ V) = _; rw [hF,← hβ]; exact (hUpperSeam u hui).1
      have hbar := (ids u hui).2.2.1
      change -2*partialU S2T R₂ (u,W) = -2*partialU D1 d.radius (u,v) at hbar
      have hRu : partialU S2T R₂ (u,W) = partialU (kM uIn t (epsilonSeam c Λ ε)) d.radius (u,epsilonSeam c Λ ε) := by
        rw [← hQ,hvSource]; linarith only [hbar]
      have hNativeTime := hNative u hui
      have hG := (propagate uIn (hCut (hUL'.trans ((min_le_left _ _).trans (min_le_right _ _))))
        V₀ hV.1 Ωb rb φb hSol hPaperC ε (subcut ((min_le_left _ _).trans (min_le_right _ _))) u hui)
      have chartEq : Rrx294.tildeV ε ((b0c n)^2) |uEps ε|
          (fun z => Gt36.bondiGamma (b0P n uIn V₀) Ωb rb (uEps ε,z))
          (epsilonVSeam n (b0c n) Λ ε) = W := by
        change F β = χ V; rw [hF,hβ]
      dsimp only at hG
      rw [chartEq,show epsilonVSeam n (b0c n) Λ ε = V from hβ] at hG
      have H := hG hW0.le hW1 S2T O₂ R₂ Φ₂ hgs (fun y hy => ⟨mem y hy,cl (mem y hy)⟩)
        (hRseam.symm ▸ hNativeTime.1) (hRu.symm ▸ hNativeTime.2.1)
      have jets (y : ℝ) (hy : y ∈ Icc W 0) := bondiRows (u,y) (mem y hy)
      specialize H (by
        intro y hy
        obtain ⟨p,hp,hEq⟩ := mem y hy
        have hu' : p.1 = u := congrArg Prod.fst hEq
        have hy' : χ p.2 = y := congrArg Prod.snd hEq
        have pt := rows p hp
        dsimp only at pt
        rw [hu',hy'] at pt
        exact ⟨(hpositive _ (mem y hy)).2,pt.2.1,pt.2.2.2.2.2.1,
          pt.2.2.2.2.2.2.1,(jets y hy).2.2.2.2.2.2.2.2.2.2.1⟩) η hη.1.le (C₄+M)
      have grow {v a b : ℝ} (h : v ≤ a*ε*|u|^b) (hle : a ≤ C₄+M) :
          v ≤ (C₄+M)*ε*|u|^b := h.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _))
      have se : |Gt36.bondiGammabar S2T R₂ (u,W)-Gt36.bondiGammabar P_full rb (u,V)| ≤
            (C₄+M)*ε*|u|^(2-η) ∧
          |partialU S2T Φ₂ (u,W)-(1-ε)*partialU P_full φb (u,V)| ≤ (C₄+M)*ε*|u|^(1-α-η) := by
        rcases le_or_gt (|u|^η) ε with h | h
        · obtain ⟨_,_,g,f⟩ := small u hui (Or.inr h)
          exact ⟨grow g (by linarith only [hM]),grow f (by linarith only [hM])⟩
        · have idu := ids u hui
          rw [idu.2.2.1,idu.2.1,idu.2.2.2.2.1,idu.2.2.2.1]
          exact ⟨grow (native h).1 (by linarith only [hC₄]),grow (native h).2 (by linarith only [hC₄])⟩
      rw [show P_full = b0P n uIn V₀ from hFull] at se ⊢
      exact H se.1 se.2 z hz w hw
    · intro rows bondiRows ids u hui q
      have hPaper := (NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV.1
        ⟨hSol,hJets,hCentre⟩).1 2 le_rfl
      have leUE : U ≤ UE := hUX'.trans (min_le_right _ _)
      have back := backgroundEndpoint uIn (hCut (leUE.trans (min_le_left _ _))) V₀ hV.1 Ωb rb φb
        hPaperDom.subset hPaper hPaperC hCurve hSol hPos u ⟨hui.1,hui.2.trans_lt ht⟩ q
      have zeroV : χ 0 = 0 := by change (∫ _ in (0:ℝ)..0, _) = 0; exact intervalIntegral.integral_same
      have hp : (u,0) ∈ S2V := ⟨hui.1,hui.2,(hVFrozen.symm ▸ hVneg).le,le_rfl⟩
      have hq : (u,0) ∈ S2T := ⟨(u,0),hp,Prod.ext rfl zeroV⟩
      have bondi := bondiRows (u,0) hq
      change _ ∧ _ at bondi
      simp only [abs_zero,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),zero_mul,add_zero] at bondi
      rcases bondi with ⟨g1,g2,_,_,b1,b2,_,f1,f2,_,_,j1,_,_⟩
      let A₀ := max (max CG CJ) CB
      have g0 := (rows (u,0) hp).2.2.2.1
      change lapseGamma S2T O₂ R₂ (u,χ 0) ≤ A₀*(|u|^(c^2)/(|u|^(c^2+2)+|χ 0|^(2*N-1))) at g0
      have hx := abs_pos.mpr (hui.2.trans_lt ht).ne
      have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
      have hN : 2*N-1 ≠ 0 := by change 2*(n:ℝ)-1 ≠ 0; linarith only [hnR]
      rw [zeroV,abs_zero,Real.zero_rpow hN,
          add_zero,← Real.rpow_sub hx,show c^2-(c^2+2) = (-2:ℝ) by ring] at g0
      have hgs : IsDoubleNullSolution 3 Λ S2T O₂ R₂ Φ₂ := hDomain₂.symm ▸ hUpperSol
      have hpositive : ∀ p ∈ S2T, 0 < R₂ p ∧ 0 < partialV S2T R₂ p := hDomain₂.symm ▸ hUpperPos
      have gpos : 0 < lapseGamma S2T O₂ R₂ (u,0) :=
        div_pos (hgs.2.2.2.2.2.1 _ hq) (hpositive _ hq).2
      have front := regionIIEpsilonPart2_endpointFields (by rwa [abs_of_pos gpos]) g1 g2 b1 b2 f1 f2 j1 q
      have hscale := BdFam.scale_abs_le_one q hε.1.le (he16.trans (by norm_num))
      have pair := add_le_add front back
      rw [← add_mul] at pair
      have hend (hsmall : |u|^η ≤ ε) :
          |q.value S2T O₂ R₂ Φ₂ (u,0) - q.scale ε*q.value (b0P n uIn V₀) Ωb rb φb (u,0)| ≤
          (A₀+CE)*ε*|u|^(-q.weight-η) := by
        have hweight : |u|^(-q.weight) ≤ ε*|u|^(-q.weight-η) := by
          calc
            _ = |u|^η*|u|^(-q.weight-η) := by rw [← Real.rpow_add hx]; congr 1; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hx.le _)
        have hscaled := mul_le_of_le_one_left
          (abs_nonneg (q.value (b0P n uIn V₀) Ωb rb φb (u,0))) hscale
        rw [mul_assoc (A₀+CE) ε]
        exact (abs_sub _ _).trans ((add_le_add (le_refl _) ((abs_mul _ _).le.trans hscaled)).trans
          (pair.trans (mul_le_mul_of_nonneg_left hweight (add_nonneg (hCB.le.trans (le_max_right _ _)) hCE.le))))
      let C₆ := max CFam (4*A₀^2)
      have hA : 0 < A₀ := hCB.trans_le (le_max_right _ _)
      have hC₆ : 0 ≤ C₆ := hCFam.le.trans (le_max_left _ _)
      have hBack := bgSlopes uIn (hCut (leUE.trans (min_le_right _ _))) V₀ hV.1 Ωb rb φb
        hPaper hPaperC hSol hPos ε hε.1 he16
      have hNativeV : coordV n (epsilonSeam c Λ ε) = V := by rw [hvSource]
      have hS (z : ℝ) (hz : z ∈ Icc V 0) : (u,z) ∈ strip2 uIn (uEps ε) (coordV n (epsilonSeam c Λ ε)) := by
        rw [hNativeV]
        exact ⟨hui.1,hui.2,hz⟩
      have bSlope (z : ℝ) (hz : z ∈ Icc V 0) :
          |partialV (b0P n uIn V₀) (q.value (b0P n uIn V₀) Ωb rb φb) (u,z)| ≤ C₆*|u|^(-20:ℝ) :=
        ((hBack (u,z) (hS z hz)).1 q).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
      have hx1 : |u| ≤ 1 := by rw [abs_of_neg (hui.2.trans_lt ht)]; linarith only [hu₁,hui.1]
      have hV1 : |V| ≤ 1 := by
        change |- |v|^(1/(2*(n:ℝ)))| ≤ 1
        rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_one (abs_nonneg _) ((abs_le_abs_of_nonpos hv.le (show t ≤ v from htv.le)).trans ht₁) (by positivity)
      have hWle : |W| ≤ |V| := by change |χ V| ≤ |V|; rw [hF,← hβ]; exact hChartAbs β ⟨le_rfl,hβneg.le⟩
      have hW0 : W < 0 := by change χ V < 0; rw [hF,← hβ]; exact hWneg
      have hDm : S2T = strip2 uIn t W := by
        change S2T = strip2 uIn t (χ V)
        rw [hF,← hβ]; exact hDomain₂.trans hUpperImage
      have eseg (z : ℝ) (hz : z ∈ Icc W 0) : (u,z) ∈ S2T := by
        rw [hDm]; exact ⟨hui.1,hui.2,hz⟩
      have eSlope (z : ℝ) (hz : z ∈ Icc W 0) :
          |partialV S2T (q.value S2T O₂ R₂ Φ₂) (u,z)| ≤ C₆*|u|^(-20:ℝ) := by
        have hm := eseg z hz
        obtain ⟨p,hp,hpEq⟩ := hm
        have heq₁ : p.1 = u := congrArg Prod.fst hpEq
        have heq₂ : χ p.2 = z := congrArg Prod.snd hpEq
        have hz1 := (abs_le_abs_of_nonpos hz.2 hz.1).trans (hWle.trans hV1)
        have hrv := (rows p hp).2.1
        change partialV S2T R₂ (p.1,χ p.2) ≤ A₀*(|p.1|^(c^2+2)+|χ p.2|^(2*N-1)) at hrv
        rw [heq₁,heq₂] at hrv
        have hExp : 0 ≤ 2*N-1 := by change 0 ≤ 2*(n:ℝ)-1; linarith only [hnR]
        have hrv' : partialV S2T R₂ (u,z) ≤ 2*A₀ := hrv.trans (by
          have a := Real.rpow_le_one (abs_nonneg _) hx1 (show 0 ≤ c^2+2 by positivity)
          have b := Real.rpow_le_one (abs_nonneg _) hz1 hExp
          nlinarith only [mul_le_mul_of_nonneg_left (add_le_add a b) hA.le])
        rcases bondiRows (u,z) (eseg z hz) with ⟨g1,g2,g3,_,_,b2,b3,_,f2,f3,_,_,n2,_⟩
        exact (regionIIEpsilonPart2_familySlopeFromJets hx hx1 hz1 hA.le
          (hpositive _ (eseg z hz)).2 hrv' g1 g2 g3 b2 b3 f2 f3 n2 q).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _))
      rw [show P_full = b0P n uIn V₀ from hFull]
      have bseg z (hz : z ∈ Icc V 0) : (u,z) ∈ b0P n uIn V₀ :=
        (regionIIEpsilonPart2_backgroundStrip hn₁ hut htv hv hV.1.le (show (u,z) ∈ strip2 uIn t (b0Vchart n v) by
          rw [← hVFrozen]; exact ⟨hui.1,hui.2,hz⟩)).1
      have idq := ((ids u hui).1 q)
      change q.value P_full Ωb rb φb (u,V) = _ ∧ q.value S2T O₂ R₂ Φ₂ (u,W) = _ at idq
      rw [show P_full = b0P n uIn V₀ from hFull] at idq
      refine ⟨pair,hend,bSlope,eSlope,?_,?_⟩
      · intro hsmall hnarrow
        have H := regionIIEpsilonPart2_familiesFromEndpoint hSol hgs hPos (fun p hp => (hpositive p hp).2)
          bseg eseg (hVFrozen.symm ▸ hVneg).le hW0.le hWle hC₆ ⟨hε.1.le,he16.trans (by norm_num)⟩
          hx hx1 hη.1.le hnarrow q bSlope eSlope (hend hsmall)
        rw [idq.2,idq.1] at H
        rw [mul_assoc] at H
        have hrem : 0 ≤ ε*|V| * |u|^(-10:ℝ) :=
          mul_nonneg (mul_nonneg hε.1.le (abs_nonneg _)) (Real.rpow_nonneg hx.le _)
        exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrem)
          (show 0 ≤ (A₀+CE)+2*C₆ by positivity))
      · have ray (y : ℝ) (hy : y ∈ Icc V 0) : y ∈ Icc (b0VGamma n t) 0 :=
          ⟨(hβ ▸ hβlow).trans hy.1,hy.2⟩
        have gb := backgroundEndpoint uIn (hCut (leUE.trans (min_le_left _ _))) V₀ hV.1 Ωb rb φb
          hPaperDom.subset hPaper hPaperC hCurve hSol hPos t ⟨hut.le,ht⟩ (.gamma 0)
        rw [show (KFamily.gamma 0).weight = (2:ℝ) by norm_num [KFamily.weight]] at gb
        have gg : Gt36.bondiGamma (b0P n uIn V₀) Ωb rb (t,0) ≤ Aγ*|t|^(-2:ℝ) :=
          (le_of_abs_le gb).trans (mul_le_mul_of_nonneg_right (le_max_right 1 CE) (Real.rpow_nonneg (abs_nonneg t) _))
        have hcomp := regionIIEpsilonPart2_chartLower (c := c) (V := V) (le_max_left 1 CE)
          hε.1 (he16.trans_lt (by norm_num)) (hVFrozen.symm ▸ hVneg).le hSol
          (fun z hz => hRay z (ray z hz)) (fun z hz => hRad z (ray z hz))
          (fun z hz => hPos _ (hRay z (ray z hz))) gg
        change κ*|V| ≤ |F V| at hcomp
        have hwc : κ*|V| ≤ |W| := by change κ*|V| ≤ |χ V|; rwa [hF]
        have hWide := width ε ⟨hε.1,hε'.2.trans_le (by simp [min_le_iff])⟩ v ⟨htv.le,hv.le⟩ W hwc
        have hThin := thin ε ⟨hε.1,hε'.2.trans_le (by simp [min_le_iff])⟩ v ⟨htv.le,hv.le⟩ |u| hx
        have red := regionIIEpsilonPart2_familyReduction hSol hgs hPos (fun p hp => (hpositive p hp).2)
          bseg eseg (hVFrozen.symm ▸ hVneg).le hW0.le hWle hC₆ (add_nonneg hA.le hCE.le)
          hx hx1 hη.1.le ⟨hε.1.le,he16.trans (by norm_num)⟩ hWide hThin q bSlope eSlope hend
        refine ⟨red.1,?_⟩
        intro A hA' hnative
        apply red.2 A hA'
        intro hh
        change |q.value S2T O₂ R₂ Φ₂ (u,W) - q.scale ε * q.value (b0P n uIn V₀) Ωb rb φb (u,V)| ≤ _
        rw [idq.2,idq.1]
        exact hnative hh
    · have hDm : S2T = strip2 uIn t (F β) := hDomain₂.trans hUpperImage
      have hChartMaps : MapsTo F (Icc β 0) (Icc (F β) 0) := by
        intro z hz
        have hp : (uIn,z) ∈ strip2 uIn t β := ⟨le_rfl,hut.le,hz⟩
        exact ((hUpperImage ▸ mem_image_of_mem (fun p : ℝ × ℝ => (p.1,F p.2)) hp) :
          (uIn,F z) ∈ strip2 uIn t (F β)).2.2
      have hPoint := regionIIEpsilonPart2_frozenPointwise hn
        (uIn := uIn) (uEps := t) (c := b0c n)
        (zero_lt_one.trans_le hCG) ((le_max_left CG CJ).trans (le_max_left _ CB))
        ((le_max_right CG CJ).trans (le_max_left _ CB)) hChartAbs hChartMaps
        (Ω2Tε := O₂) (rTε := R₂) (φTε := Φ₂)
      have hHalf : -(1 / 2 : ℝ) = (-1 : ℝ) / 2 := by ring
      have hG' := hG.2.2.2
      have hJ' := hJ
      simp only [hED₀,hEO₀,hER₀] at hG' hJ'
      have hChartSource : F = Rrx294.tildeV ε ((b0c n) ^ 2) |t|
          (fun z => Ωb (t,z) / partialV (b0P n uIn V₀) rb (t,z)) := rfl
      intro p hp
      have hp' : p ∈ strip2 uIn t β := by rw [hβ]; exact hp
      dsimp only
      rw [hDm,hF]
      apply hPoint _ _ p hp'
      · intro q hq
        rw [hChartSource] at hq
        obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,_⟩ := hG' q hq
        simpa only [hChartSource, iF, O₂, R₂, Φ₂, t, uEpsVal, uEps, β, Function.comp_apply, coneLogJacobian, hED, hEO, hER, hED₀, hEO₀, hER₀, hHalf, lapseGamma] using
          And.intro g1 (And.intro g2 (And.intro g3 (And.intro g4
            (And.intro g5 (And.intro g6 (And.intro g7 (And.intro g8
              (And.intro g9 (And.intro g10 (And.intro g11 (And.intro g12 g13)))))))))))
      · simpa only [hChartSource, iF, O₂, R₂, Φ₂, t, uEpsVal, uEps, β, Function.comp_apply, coneLogJacobian, hED, hEO, hER, hED₀, hEO₀, hER₀, hHalf] using hJ'
    · have hβneg : β < 0 := by rw [hβ,hVFrozen]; exact hVneg
      have hβlow : b0VGamma n t ≤ β := by
        rw [hβ,hVFrozen]
        exact (b0Vchart_le_iff hn₁ ht hv).2 htv.le
      have hSub : Icc β 0 ⊆ Icc (b0VGamma n t) V₀ := Icc_subset_Icc hβlow hV.1.le
      have hDeriv (z : ℝ) (hz : z ∈ Icc β 0) : derivWithin K (Icc β 0) z = J z :=
        (hDer z).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hβneg z hz)
      have hK2 := (BnChainA.bnc01_compact_diffeomorphism hβneg
        (hChart.contDiffOn.mono hSub) (fun z hz => by rw [hDeriv z hz]; exact (hDer z).2)).1
      have hK0 : K 0 ≤ K V₀ := (hChart.mapsTo (hSub ⟨hβneg.le,le_rfl⟩)).2
      have hinv (z : ℝ) (hz0 : z < 0) : b0Vchart n (-|z|^(2*n)) = z := by
        have heq := b0Vchart_b0vOfV hn₁ hz0
        rw [← GammaCe.inverseOutgoingChart_eq_b0vOfV] at heq
        simpa only [GammaCe.inverseOutgoingChart, abs_of_neg hz0] using heq
      have hRad (z : ℝ) (_ : z ∈ Icc β 0) (hz0 : z < 0) :
          E.radius (t,z) = D.radius (Eiib299.chartW n (t,z)) := by
        rw [hER,hDR]
        change rb (t,z) = rb (t,b0Vchart n (-|z|^(2*n)))
        rw [hinv z hz0]
      have hSc (z : ℝ) (_ : z ∈ Icc β 0) (hz0 : z < 0) :
          E.phi (t,z) = D.phi (Eiib299.chartW n (t,z)) := by
        rw [hEF,hDF]
        change φb (t,z) = φb (t,b0Vchart n (-|z|^(2*n)))
        rw [hinv z hz0]
      have hLap (z : ℝ) (_ : z ∈ Icc β 0) (hz0 : z < 0) :
          E.OmegaSq (t,z) = (2*(n : ℝ)*|z|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,z)) := by
        rw [hEO,hDO]
        change Ωb (t,z) = (2*(n:ℝ)*|z|^(2*(n:ℝ)-1))*
          (Ωb (t,b0Vchart n (-|z|^(2*n)))/(2*(n:ℝ)*|b0Vchart n (-|z|^(2*n))|^(2*(n:ℝ)-1)))
        rw [hinv z hz0]
        have hNZ : 2*(n:ℝ)*|z|^(2*(n:ℝ)-1) ≠ 0 :=
          (mul_pos (mul_pos two_pos hn₀) (Real.rpow_pos_of_pos (abs_pos.mpr hz0.ne) _)).ne'
        rw [mul_comm (2*(n:ℝ)*|z|^(2*(n:ℝ)-1)),div_mul_cancel₀ _ hNZ]
      obtain ⟨hPaperSol,hPaperCentre⟩ :=
        NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV.1 ⟨hSol,hJets,hCentre⟩
      obtain ⟨ηMixed, hηMixed, hData⟩ := hMixed
      have hCoverSeam : K β = epsilonSeam (b0c n) Λ ε := by
        rw [hβ,hVFrozen,hvSource,hChartSeam.1]
      have hBondi := (runBondi uIn (hCut hUBondi') ε hε.1 heBondi' he1' V₀ hV.1
        Ωb rb φb ⟨hSol,hJets,hCentre⟩ D E
        (by rw [hDO,hDR,hDF]; exact hPaperSol 2 (by norm_num))
        (by rw [hDO,hDR,hDF]; exact hPaperCentre)
        (by rw [hDO,hDR,hDF]; exact hCurve) hRad hSc hLap
        hData d hMax
        (show uEps ε < epsilonSeam (b0c n) Λ ε from hvSource ▸ htv)
        hCoverSeam hK0 hK2
        (fun z hz => by
          rw [hvSource] at hz
          exact ⟨(hNativeTrace z hz).2.1,(hNativeTrace z hz).2.2.2⟩)
        (fun z hz => by rw [hER]; exact (hTrace z (hSub hz)).1)
        (fun z hz => by rw [hEF]; exact (hTrace z (hSub hz)).2.2)
        (by
          change d.lapse (t,K β) * derivWithin K (Icc β 0) β = E.OmegaEpsSq (t,β)
          rw [hDeriv β ⟨le_rfl,hβneg.le⟩]
          exact (hSourceTrace β ⟨le_rfl,hβneg.le.trans hV.1.le⟩).symm)).2
      have hDm : S2T = strip2 uIn t (F β) := hDomain₂.trans hUpperImage
      have hSol₂ : IsDoubleNullSolution 3 Λ (strip2 uIn t (F β)) O₂ R₂ Φ₂ :=
        hUpperImage ▸ hUpperSol
      have hPos₂ : ∀ p ∈ strip2 uIn t (F β), 0 < R₂ p ∧ 0 < partialV (strip2 uIn t (F β)) R₂ p :=
        hUpperImage ▸ hUpperPos
      have hChartSource : F = Rrx294.tildeV ε ((b0c n) ^ 2) |t|
          (fun z => Ωb (t,z) / partialV (b0P n uIn V₀) rb (t,z)) := rfl
      change F β < 0 at hWneg
      dsimp only
      rw [hDm]
      apply regionIIEpsilonPart2_frozenBondiC3 hut hWneg (le_max_right _ _) hSol₂ hPos₂
      simpa only [hChartSource,hED,hEO,hER,iF,O₂,R₂,Φ₂,t,uEpsVal,uEps,β,Function.comp_apply,coneLogJacobian,Ωb,rb] using hBondi

    · have hβneg : β < 0 := hβ.symm ▸ hVneg
      have hβlow : b0VGamma n t ≤ β := hβ.symm ▸ (b0Vchart_le_iff hn₁ ht hv).2 htv.le
      have hSub : Icc β 0 ⊆ Icc (b0VGamma n t) V₀ := Icc_subset_Icc hβlow hV.1.le
      have hK2 := (BnChainA.bnc01_compact_diffeomorphism hβneg
        (hChart.contDiffOn.mono hSub) (fun z hz => by
          rw [(hDer z).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hβneg z hz)]
          exact (hDer z).2)).1
      have hKβ : K β = v := hβ.symm ▸ hChartSeam.1
      have hNativeCover : Icc uIn t ×ˢ Icc (K β) (K 0) ⊆ d.domain := by
        intro p hp
        have hz := hK2.mapsTo_inv hp.2
        have hzImage := hCover (show (p.1,Function.invFunOn K (Icc β 0) p.2) ∈ strip2 uIn t β from
          ⟨hp.1.1,hp.1.2,hz⟩)
        change (p.1,K (Function.invFunOn K (Icc β 0) p.2)) ∈ d.domain at hzImage
        rwa [hK2.rightInvOn hp.2,Prod.mk.eta] at hzImage
      have hχ' := strip2G_actualChartC4 (a := (b0c n)^2) E hβneg hV.1.le
      simp only [hED,hEO,hER] at hχ'
      change DoubleNull.IsIncrDiffeoOn 4 F iF (Icc β 0) (Icc (F β) 0) at hχ'
      have hFE : F = Rrx294.tildeV ε ((b0c n)^2) |t|
          (fun z => E.OmegaSq (t,z)/partialV E.domain E.radius (t,z)) := by
        rw [hED,hEO,hER]
        rfl
      have hF0 : F 0 = 0 := by rw [hFE]; exact intervalIntegral.integral_same
      have hDensity (z : ℝ) (hz : z ∈ Icc β 0) :
          derivWithin F (Icc β 0) z = Real.exp (coneLogJacobian E ((b0c n)^2) z) := by
        have heq : EqOn F (RrChainB.renormalizedV (coneLogJacobian E ((b0c n)^2)) 0)
            (Icc β 0) := by
          rw [hFE]
          exact strip2G_actualChart_eq_integral (a := (b0c n)^2) E hV.1.le
        rw [derivWithin_congr heq (heq hz)]
        exact (RrChainB.rrF1ChDef_hasDerivWithinAt
          ((strip2G_actualLogJacobianC3 (a := (b0c n)^2) E).continuousOn.mono
            (Icc_subset_Icc le_rfl hV.1.le)) hz).derivWithin (uniqueDiffOn_Icc hβneg z hz)
      change D1 = kM uIn t v at hD₁
      have hLowerCover : D1 ⊆ d.domain := by
        rw [hD₁]
        exact fun z hz => d.past.2 _ hCorner z
          ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans hTop⟩ ⟨hz.1,hz.2.2.2⟩
      intro u huI
      have hp : (u,K β) ∈ D1 := by
        rw [hKβ,hD₁]
        exact ⟨huI.1,huI.2,huI.2.trans htv.le,le_rfl⟩
      have hBgID := regionIIEpsilonPart2_backgroundSeam hn hu.2 hV.1 hSol hPos
        (p := (u,v)) ⟨huI.1,huI.2.trans htv.le,hv⟩
      have hMixedID := regionIIEpsilonPart2_mixedSeam hut hβneg d.solution
        (regionIIEpsilonPart2_nativeSlope hΛ d hTopPos) hLowerCover hLower.2.1
        hK2 hNativeCover hχ' hF0 hDensity u huI hp
      change (∀ q : KFamily, q.value _ _ _ _ (u,V) = _) ∧
        Gt36.bondiGammabar _ _ (u,V) = _ ∧ partialU _ _ (u,V) = _ at hBgID
      have hW' : W = F β := by
        change χ V = F β
        rw [hF,hβ]
      have hP : P_full = b0P n uIn V₀ := hFull
      have hD₂ : S2T = strip2 uIn t (F β) := hDomain₂.trans hUpperImage
      rw [hW',hP,hD₂]
      rw [hKβ] at hMixedID
      refine ⟨fun q => ⟨hBgID.1 q,hMixedID.1 q⟩,hBgID.2.1,hMixedID.2.1,hBgID.2.2,hMixedID.2.2,?_⟩
      have htNeg : t < 0 := ht
      have hChartTop : DoubleNull.IsIncrDiffeoOn 4 F iF (Icc β 0) (Icc (F β) (F 0)) := by
        rwa [hF0]
      have hCone₀ (z : ℝ) (hz : z ∈ Icc β 0) : (t,z) ∈ b0P n uIn V₀ :=
        ⟨hut.le,ht,hβlow.trans hz.1,hz.2.trans hV.1.le⟩
      have hCone₂ (z : ℝ) (hz : z ∈ Icc (F β) (F 0)) : (t,z) ∈ strip2 uIn t (F β) :=
        ⟨hut.le,le_rfl,hz.1,hz.2.trans_eq hF0⟩
      have hTopTrace (z : ℝ) (hz : z ∈ Icc β 0) :
          R₂ (t,F z) = rb (t,z) ∧ Φ₂ (t,F z) = (1 - ε) * φb (t,z) :=
        ⟨(hUpperTrace z hz).1,(hUpperTrace z hz).2.1⟩
      rw [← hβ]
      have hSol₂ : IsDoubleNullSolution 3 Λ (strip2 uIn t (F β)) O₂ R₂ Φ₂ := hUpperImage ▸ hUpperSol
      have hPos₂ : ∀ p ∈ strip2 uIn t (F β), 0 < R₂ p ∧ 0 < partialV (strip2 uIn t (F β)) R₂ p :=
        hUpperImage ▸ hUpperPos
      have hβmem : β ∈ Icc β 0 := ⟨le_rfl,hβneg.le⟩
      have hDerF (z : ℝ) (hz : z ∈ Icc β 0) :
          derivWithin F (Icc β 0) z =
            (2*|t|^((b0c n)^2)/Gt36.bondiGamma (b0P n uIn V₀) Ωb rb (t,z))^(ε*(2-ε)) := by
        rw [hDensity z hz]
        change Real.exp (coneLogJacobian E ((b0c n)^2) z) = _
        dsimp only [coneLogJacobian]
        rw [hED,hEO,hER]
        exact Real.exp_log (Real.rpow_pos_of_pos
          (div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr htNeg.ne) _))
            (div_pos (hSol.2.2.2.2.2.1 _ (hCone₀ z hz))
            (hPos _ (hCone₀ z hz)))) _)
      have hRad : rb (t,β) ≠ 0 := by
        rw [← (hTopTrace β hβmem).1]
        exact (hPos₂ _ (hCone₂ _ (hChartTop.mapsTo hβmem))).1.ne'
      constructor
      · intro huEq j
        subst u
        exact regionIIEpsilonPart2_terminalScalar hβneg hSol hSol₂ hPos
          (fun p hp => (hPos₂ p hp).2) hChartTop hCone₀ hCone₂ hTopTrace β hβmem j
      · intro huEq
        subst u
        exact regionIIEpsilonPart2_terminalBondi hβneg htNeg.ne hSol hSol₂
          (regionIIEpsilonPart2_fullBackgroundClosure hn₁ hu.2 hV.1)
          (fun p hp => (strip2_closureInterior hut hWneg).symm ▸ hp)
          hPos (fun p hp => (hPos₂ p hp).2) hChartTop hCone₀ hCone₂ hUpperTrace hDerF β hβmem hRad

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenExistenceWithStripReduction
