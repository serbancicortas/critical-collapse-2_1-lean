module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalAssembly
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripIncoming
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerChart
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.NearCentreComparison
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.PaperIncomingRange
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.UpperChart
public import CriticalCollapse.Proofs.BnChainC.ReviewedCurveOrder
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.NonColl.NativeRegionIComparison

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BnChainA CentreExt DoubleNull Elem Geom LocRi191 NCData P66ExtA RiiX2 Rrx294

set_option autoImplicit false

private theorem bondiDr2_eq_quotient {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hP : partialV D r p ≠ 0) :
    bondiDr2 D r φ p = partialV D (partialV D φ) p / (partialV D r p) ^ 2 -
      partialV D (partialV D r) p * partialV D φ p / (partialV D r p) ^ 3 := by
  unfold bondiDr2 bondiDr1
  rw [Cont180.partialV_div' (hD p hp) hP
    (differentiableWithinAt_partialV hφ hD hp) (differentiableWithinAt_partialV hr hD hp)]
  field_simp

/-- The corrected M1 and M5 clauses, the upper M2 and M3 rows and first-strip
M3 rows, and the incoming comparisons on one full-width development. -/
theorem mainNoncollapsing_frozenM1
    (hExterior : Skel.P_exterior_region_epsilon_proposition)
    (hStrip : Skel.P_region_ii_epsilon_part_2_proposition)
    (hFirst : Skel.P_region_ii_epsilon_part_1_proposition)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C CE CF : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ CE > 0 ∧ CF > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ (rIn : ℝ), rIn > 0 ∧ ∃ φd0 : ℝ → ℝ,
      rIn ≤ rV (uIn, V₀) ∧
      ContDiffOn ℝ 3 φd0 (Icc 0 rIn) ∧
      (∀ v, (uIn, v) ∈ regionI c Λ uIn ∪ regionII c Λ uIn →
        r (uIn, v) ≤ rIn → φ (uIn, v) = φd0 (r (uIn, v))) ∧
      (∀ V, (uIn, V) ∈ regionIIV n c Λ uIn ∪ regionExt uIn V₀ →
        rV (uIn, V) ≤ rIn → φV (uIn, V) = φd0 (rV (uIn, V))) ∧
      ∃ ε₀ C_in : ℝ, ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪ regionExt uIn V₀
        let P_bg_full :=
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ coordV n p.1 ≤ p.2 ∧ p.2 ≤ V₀}
        let Ω2V_full : ℝ × ℝ → ℝ := fun p =>
          if p.2 < 0 then 2 * N * |p.2| ^ (2 * N - 1) * Ω2 (p.1, -|p.2| ^ (2 * N))
          else Ω2V p
        let rV_full : ℝ × ℝ → ℝ := fun p =>
          if p.2 < 0 then r (p.1, -|p.2| ^ (2 * N)) else rV p
        let φV_full : ℝ × ℝ → ℝ := fun p =>
          if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * N)) else φV p
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_bg_full c uEps ε Ω2V_full rV_full
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
        let RExtSharp := exteriorRectangle uIn uEps VSharp
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ, ∃ φdε : ℝ → ℝ,
          -- (M1) Glued `C³` solution on `ℛ^I_ε ∪ ℛ^II_ε ∪ ℛ^Ext_ε` and Def. 6.1 data
          uIn < uEps ∧
          VSharp ≤ tildeV₀ ∧
          rIn ≤ rTε (uIn, VSharp) ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          (∀ p ∈ S1V, 0 < rVeε p ∧ 0 < partialV S1V rVeε p) ∧
          IsDoubleNullSolution 3 Λ PT Ω2Tε rTε φTε ∧
          (∀ p ∈ PT, 0 < rTε p ∧ 0 < partialV PT rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps V₀,
            rTε (uEps, tildeV V) = rV_full (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φV_full (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) = |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2V_full (uEps, V)) ∧
          (∀ p ∈ S2V,
            let q : ℝ × ℝ := (p.1, tildeV p.2)
            let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
            C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ≤ partialV PT rTε q ∧
            partialV PT rTε q ≤ C * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT (partialV PT (partialV PT lΩTε)) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|p.1| ^ (3 * c ^ 2 + 3) + |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |q.2| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT rTε))) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|p.1| ^ (4 * c ^ 2 + 5) +
                  |p.1| ^ (c ^ 2 + 2) * |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |q.2| ^ (N - 3) +
                  (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) * |q.2| ^ (N - 3) *
                    |uEps| ^ (-(1 / 2) : ℝ))) ∧
          (∀ p ∈ S2V,
            let u := p.1
            let qε : ℝ × ℝ := (u, tildeV p.2)
            let γTε := lapseGamma PT Ω2Tε rTε
            let γV_bg := lapseGamma P_bg_full Ω2V_full rV_full
            let γBarTε := lapseGammaBar PT rTε
            let γBarV_bg := lapseGammaBar P_bg_full rV_full
            |γTε qε - γV_bg p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 PT rTε γTε qε - bondiDr1 P_bg_full rV_full γV_bg p| ≤
              C * (ε * |u| ^ (-3 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 PT rTε γTε qε - bondiDr2 P_bg_full rV_full γV_bg p| ≤
              C * (ε * |u| ^ (-4 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |γBarTε qε - γBarV_bg p| ≤ C * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 PT rTε γBarTε qε - bondiDr1 P_bg_full rV_full γBarV_bg p| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 PT rTε γBarTε qε - bondiDr2 P_bg_full rV_full γBarV_bg p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 PT rTε φTε qε - (1 - ε) * bondiDr1 P_bg_full rV_full φV_full p| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 PT rTε φTε qε - (1 - ε) * bondiDr2 P_bg_full rV_full φV_full p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |partialU PT φTε qε - (1 - ε) * partialU P_bg_full φV_full p| ≤
              C * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 PT rTε (partialU PT φTε) qε -
                (1 - ε) * bondiDr1 P_bg_full rV_full (partialU P_bg_full φV_full) p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ))) ∧
          (∀ p ∈ RExtT,
            |rTε p - -p.1 / 2| ≤ CE * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT rTε p + 1 / 2| ≤ CE * |p.1| ^ (c ^ 2 + 1) ∧
            CE⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
            partialV PT rTε p ≤ CE * |p.1| ^ (c ^ 2 + 2) ∧
            CE⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ CE * |p.1| ^ (c ^ 2) ∧
            |bondiDr1 PT rTε φTε p| ≤ CE * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε φTε p| ≤ CE * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε φTε p| ≤ CE * |p.1| ^ (-3 : ℝ)) ∧
          (∀ p ∈ RExtSharp,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γV_bg := lapseGamma P_bg Ω2V rV
            let γBarTε := lapseGammaBar PT rTε
            let γBarV_bg := lapseGammaBar P_bg rV
            |γTε p - γV_bg p| ≤ CE * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |bondiDr1 PT rTε γTε p - bondiDr1 P_bg rV γV_bg p| ≤
              CE * (ε * |p.1| ^ (-3 - 2 * η)) ∧
            |bondiDr2 PT rTε γTε p - bondiDr2 P_bg rV γV_bg p| ≤
              CE * (ε * |p.1| ^ (-4 - 2 * η)) ∧
            |γBarTε p - γBarV_bg p| ≤
              CE * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
            |bondiDr1 PT rTε γBarTε p - bondiDr1 P_bg rV γBarV_bg p| ≤
              CE * (ε * |p.1| ^ (-1 - 2 * η)) ∧
            |bondiDr2 PT rTε γBarTε p - bondiDr2 P_bg rV γBarV_bg p| ≤
              CE * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |bondiDr1 PT rTε φTε p - (1 - ε) * bondiDr1 P_bg rV φV p| ≤
              CE * (ε * |p.1| ^ (-1 - 2 * η)) ∧
            |bondiDr2 PT rTε φTε p - (1 - ε) * bondiDr2 P_bg rV φV p| ≤
              CE * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |partialU PT φTε p - (1 - ε) * partialU P_bg φV p| ≤
              CE * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
            |bondiDr1 PT rTε (partialU PT φTε) p -
                (1 - ε) * bondiDr1 P_bg rV (partialU P_bg φV) p| ≤
              CE * (ε * |p.1| ^ (-2 - 2 * η))) ∧
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let γBarε := lapseGammaBar D1 rε
            let γBar_bg := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ CF * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              CF * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              CF * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |γBarε p - γBar_bg p| ≤ CF * (ε * |p.1| ^ (2 - η)) ∧
            |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              CF * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              CF * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              CF * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              CF * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              CF * (ε * |p.1| ^ (1 - α - η)) ∧
            |bondiDr1 D1 rε (partialU D1 φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              CF * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ))) ∧
          (∀ v, (uIn, v) ∈ RIε → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
          (∀ v v', (uIn, v) ∈ D1 → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 D1 rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 D1 rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) ∧
          (∀ W ∈ Set.Icc tildeVEps VSharp,
            ∃ V', (uIn, V') ∈ regionIIV n c Λ uIn ∪ regionExt uIn V₀ ∧
              rTε (uIn, W) = rV (uIn, V')) ∧
          (∀ W V', W ∈ Set.Icc tildeVEps VSharp → (uIn, V') ∈ regionIIV n c Λ uIn ∪ regionExt uIn V₀ →
            rTε (uIn, W) = rV (uIn, V') →
            |φTε (uIn, W) - φV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr1 PT rTε φTε (uIn, W) -
              bondiDr1 (regionIIV n c Λ uIn ∪ regionExt uIn V₀) rV φV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr2 PT rTε φTε (uIn, W) -
              bondiDr2 (regionIIV n c Λ uIn ∪ regionExt uIn V₀) rV φV (uIn, V')| ≤ C_in * ε) ∧
          ContDiffOn ℝ 3 φdε (Icc 0 rIn) ∧
          (∀ v, (uIn, v) ∈ D1 → rε (uIn, v) ≤ rIn → φε (uIn, v) = φdε (rε (uIn, v))) ∧
          (∀ W ∈ Icc tildeVEps VSharp,
            rTε (uIn, W) ≤ rIn → φTε (uIn, W) = φdε (rTε (uIn, W))) ∧
          (∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
            |iteratedDerivWithin i φdε (Icc 0 rIn) ρ -
              iteratedDerivWithin i φd0 (Icc 0 rIn) ρ| ≤ C_in * ε) ∧
          (∃ (D : Set (ℝ × ℝ)) (Ω2d rd φd : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn φdε D Ω2d rd φd) ∧
          (∀ (D : Set (ℝ × ℝ)) (Ω2d rd φd : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn φdε D Ω2d rd φd → ¬ FormsSingularity rIn D) := by
  have heq : c = b0c n := by
    have h := hcn.trans (b0c_sq_eq n hn).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact h
    · exact (hc.not_ge (h ▸ neg_nonpos.mpr (b0Par_c_pos n hn).le)).elim
  subst c
  intro Cbg hCbg
  obtain ⟨ηR, hηR, hReg⟩ := mainNoncollapsing_regionalFullWidth hExterior hStrip n hn Λ hΛ
  obtain ⟨UB, hUB, hFullBg⟩ := mainNoncollapsing_fullBackground n hn Λ hΛ
  obtain ⟨UD, hUD, hDom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨US, hUS, ES, hES, hES16, hSeam⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UI, hUI, EI, hEI, hInI⟩ := NonColl.mainNoncollapsingProposition_nativeRegionIComparison hn hΛ
  let UG := ((2 : ℝ) ^ (33 / 20 : ℝ) * curveCoeffEps (b0c n) Λ 0) ^ (-4 / 7 : ℝ)
  let EG := min (1 / 16 : ℝ) (1 / (16 * (1 + |Real.log |Λ| / Real.log 4|)))
  have hGeom := BnChainC.bncdThm_order_from_reviewed_curve_cutoff hn hΛ
  change 0 < UG ∧ 0 < EG ∧ _ at hGeom
  obtain ⟨hUG, hEG, hOrder⟩ := hGeom
  obtain ⟨ηF, hηF, hFirstIn⟩ := mainNoncollapsing_firstStripIncoming hFirst n hn Λ hΛ
  refine ⟨min ηR ηF, lt_min hηR hηF, ?_⟩
  intro η hη
  obtain ⟨UR, hUR, VR, hVR, C, hC, CExterior, hCExterior, hBuild⟩ :=
    hReg η ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩ Cbg hCbg
  obtain ⟨UF, hUF, VF, hVF, CFirst, hCFirst, hFirstBuild⟩ :=
    hFirstIn η ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩ Cbg hCbg
  let Within := min (min UR UB) (min UD (min US (min 1 UG)))
  let Ubase := min Within (min UI (1 / 2))
  let U := min Ubase UF
  have hUbase : 0 < Ubase := lt_min (lt_min (lt_min hUR hUB) (lt_min hUD (lt_min hUS (lt_min one_pos hUG))))
    (lt_min hUI (by norm_num))
  refine ⟨U, min VR VF, C, CExterior, CFirst, lt_min hUbase hUF,
    lt_min hVR hVF, zero_lt_one.trans_le hC, hCExterior, hCFirst, ?_⟩
  intro a ha V₀ hV₀ Ω r φ ΩV rV φV hBg
  have hSmall {x : ℝ} (hx : Ubase ≤ x) : a ∈ Ico (-x) 0 :=
    ⟨(neg_le_neg ((min_le_left Ubase UF).trans hx)).trans ha.1,ha.2⟩
  have haF : a ∈ Ico (-UF) 0 :=
    ⟨(neg_le_neg (min_le_right Ubase UF)).trans ha.1,ha.2⟩
  have hV₀R : V₀ ∈ Ioc 0 VR := ⟨hV₀.1,hV₀.2.trans (min_le_left _ _)⟩
  have hV₀F : V₀ ∈ Ioc 0 VF := ⟨hV₀.1,hV₀.2.trans (min_le_right _ _)⟩
  have hInside {x : ℝ} (hx : Within ≤ x) : a ∈ Ico (-x) 0 := hSmall ((min_le_left _ _).trans hx)
  have haR := hInside ((min_le_left _ _).trans (min_le_left _ _))
  have haB := hInside ((min_le_left _ _).trans (min_le_right _ _))
  have haD := hInside ((min_le_right _ _).trans (min_le_left _ _))
  have haS := hInside ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haG : a ∈ Ico (-(min 1 UG)) 0 :=
    hInside ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have haI : a ∈ Ico (-UI) 0 := hSmall ((min_le_right _ _).trans (min_le_left _ _))
  have haHalf : a ∈ Ico (-(1 / 2)) 0 := hSmall ((min_le_right _ _).trans (min_le_right _ _))
  have haOne : -1 < a := (by norm_num : (-1 : ℝ) < -(1 / 2)).trans_le haHalf.1
  obtain ⟨CI, hCI, hCompareI⟩ := hInI a haI
  have haAbs : |a| ≤ US := by rw [abs_of_neg ha.2]; exact neg_le.mp haS.1
  let c := b0c n
  let CE := max Cbg 1
  let VSharp := min (min 1 (kappaLN n c Λ / (2 * CE)) * (4 : ℝ) ^ (-(c ^ 2 + 2)) * V₀ / 2) V₀
  let P := b0P n a V₀
  let Ωb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then
    2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) * Ω (p.1, -|p.2| ^ (2 * (n : ℝ))) else ΩV p
  let rb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then r (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
  let φb : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
  obtain ⟨hB0, hFields, hPaperFields⟩ := hFullBg a haB V₀ hV₀.1 Cbg Ω r φ ΩV rV φV hBg
  have hDP : regionI c Λ a ∪ regionII c Λ a = b0D a := hDom c (b0c_sq_eq n hn) a haD
  have hBgB := mainNoncollapsing_fullBackgroundPredicate hΛ hBg hDP hFields hPaperFields
  have hPaperSlope : ∀ p ∈ b0D a, 0 < partialV (b0D a) (rb ∘ toUV n) p :=
    hDP ▸ hBgB.2.2.2.2.2.1
  have hBgSlope := mainNoncollapsing_fullBackgroundSlope hn ha.2 hV₀.1 hBgB hB0 hPaperSlope
  have hPaper : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ := hDP ▸ hBg.1 3 (by norm_num)
  have hPaperCentre : HasCenterData (b0D a) (phiCenterLog c) Ω r φ := hDP ▸ hBg.2.1
  obtain ⟨φd0, hRadius0, hSmooth0, hPaper0, hChart0⟩ := mainNoncollapsing_backgroundDatum
    (by omega : 1 ≤ n) hΛ ha.2 hV₀.1 hB0 hBgSlope hPaper hPaperCentre
    hPaperFields.2.1 hPaperFields.2.2 hDP hFields.2.1 hFields.2.2
  have hκ : 0 < kappaLN n c Λ := by
    have hAbs := abs_pos.mpr hΛ.ne
    unfold kappaLN
    positivity
  have hSharp : VSharp ∈ Ioc 0 V₀ := by
    refine ⟨lt_min ?_ hV₀.1, min_le_right _ _⟩
    exact div_pos (mul_pos (mul_pos (lt_min one_pos (div_pos hκ (by positivity)))
      (Real.rpow_pos_of_pos (by norm_num) _)) hV₀.1) two_pos
  obtain ⟨ER, hER, CR, _, hFamily⟩ := hBuild a haR V₀ hV₀R Ω r φ ΩV rV φV hBg
  have haHalf' : a / 2 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [haOne], by linarith only [ha.2]⟩
  have hHalfPos : 0 < eps1 (a / 2) := by
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr haHalf'.2.ne), one_mul, abs_of_neg haHalf'.2]
    linarith only [haHalf'.1]
  obtain ⟨EF, hEF, CFIn, hCFIn, hFCompare⟩ := hFirstBuild a haF V₀ hV₀F Ω r φ ΩV rV φV hBg
  let C_in := max (max CI CR) CFIn
  let ε₀ := min (min (min ER EI) (min ES EG)) (eps1 (a / 2))
  have hrIn : 0 < |a| / 16 := div_pos (abs_pos.mpr ha.2.ne) (by norm_num)
  refine ⟨VSharp, hSharp, |a| / 16, hrIn, φd0, hRadius0, hSmooth0, hPaper0, hChart0,
    min ε₀ EF, C_in, lt_min (lt_min (lt_min (lt_min hER hEI) (lt_min hES hEG)) hHalfPos) hEF,
    hCFIn.trans_le (le_max_right _ _), ?_⟩
  intro ε hεAll t cε α N m v L Db Pbg Pfull Ωfull rfull φfull RI S₁ D₁ F₁ S₁V F Wε W₀ S₂ S₂T E PT ESharp
  have hε : ε ∈ Ioo 0 ε₀ := ⟨hεAll.1,hεAll.2.trans_le (min_le_left _ _)⟩
  have hεF : ε ∈ Ioo 0 EF := ⟨hεAll.1,hεAll.2.trans_le (min_le_right _ _)⟩
  change Db = b0D a at hDP
  have hεMain := hε.2.trans_le (min_le_left _ _)
  have hεR : ε ∈ Ioo 0 ER := ⟨hε.1, hεMain.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεS := hεMain.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεG := hεMain.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTimeHalf : a / 2 < t :=
    ((bn01_between_iff haHalf'.2 haHalf'.1 hε.1).mpr (hε.2.trans_le (min_le_right _ _))).1
  have hε16 := hεS.trans hES16
  have hce : cEps c ε ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hce₂ : (cEps c ε) ^ 2 < 1 := by
    have hceNonneg : 0 ≤ cEps c ε := mul_nonneg (by linarith) (b0Par_c_pos n hn).le
    have hcele : cEps c ε ≤ c := mul_le_of_le_one_left (b0Par_c_pos n hn).le (by linarith [hε.1])
    exact (pow_le_pow_left₀ hceNonneg hcele 2).trans_lt (b0Par_c_sq_mem n hn).1.2
  obtain ⟨K, J, XL, d, _, hDomain, hat, htv, hLNeg, hKv, hJ, hK, hKIso, hTerminal,
    hSlope, hT, hSharpPos, _, hWidth, _, _, _, hStripRows, hExtRows, hUpperCompare, φdata, _, hRegularData, hMargin, hRealize, hExists, hEvery⟩ :=
    hFamily ε hεR
  have ht : t < 0 := uEps_neg hε.1
  have hvEq : epsilonSeam c Λ ε = v := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) t
  have hLEq : epsilonVSeam n c Λ ε = L := congrArg (coordV n) hvEq
  rw [hvEq] at htv
  rw [hLEq] at hLNeg hUpperCompare hStripRows hExtRows
  rw [hLEq, hvEq] at hKv
  obtain ⟨_, hvb, hbNeg, hA, hLB⟩ := hSeam a ha.2 haAbs ε hε.1 hεS hat
  rw [hvEq] at hvb
  rw [hLEq] at hA hLB
  have hv : v < 0 := hvb.trans hbNeg
  have hBV : b0VC n Λ t ≤ V₀ := (b0Vchart_neg hbNeg).le.trans hV₀.1.le
  have hKV : L < V₀ := hLNeg.trans hV₀.1
  have hOldSub : Icc L V₀ ⊆ Icc (b0VGamma n t) V₀ := Icc_subset_Icc_left hA.le
  have htB : b0VGamma n t < V₀ := hA.trans hKV
  have hKTop : v ≤ K V₀ := by
    rw [← hKv]
    exact hKIso.strictMonoOn.monotoneOn (hOldSub ⟨le_rfl, hKV.le⟩) ⟨htB.le, le_rfl⟩ hKV.le
  have hKsmall : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀))
      (Icc L V₀) (Icc (K L) (K V₀)) :=
    (bnc01_compact_diffeomorphism hKV (hKIso.contDiffOn.mono hOldSub)
      (fun V hV => by
        rw [(hJ V).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hKV V hV)]
        exact (hJ V).2)).1
  have hTerminalPaper := mainNoncollapsing_firstStripTrace (by omega : 1 ≤ n)
    hat.le htv hv hLB.le hBV hK (fun V => (hJ V).1) hPaperFields.2.1 hPaperFields.2.2
    (fun V hV => ⟨(hTerminal V hV).1, (hTerminal V hV).2.1⟩)
  have hSmallCurve := (hOrder a haG ε ⟨hε.1, hεG⟩ hat.le).1
  obtain ⟨hD₁, hSol₁, hCentre, hTrace₁, hSlope₁, hSol₁V, hFields₁, hPos₁⟩ :=
    mainNoncollapsing_lowerCharts hat ht hΛ hce hce₂ hSmallCurve hKTop d hDomain hSlope hTerminalPaper.1
  change D₁ = kM a t v at hD₁
  have hvRaw : vCurveEps (b0c n) Λ ε (uEps ε) = v := hvEq
  have hLower : D₁ = kM a (uEps ε) (vCurveEps (b0c n) Λ ε (uEps ε)) := hvRaw.symm ▸ hD₁
  have hεI : ε ∈ Ioo (0 : ℝ) (min EI (eps1 a)) := by
    exact ⟨hε.1, lt_min (hεMain.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      ((bn01_between_iff ha.2 haOne hε.1).mp ⟨hat, ht⟩)⟩
  obtain ⟨hPartnersI, hCompare⟩ := hCompareI Ω r φ hPaper hPaperCentre ε hεI
    d.lapse d.radius d.scalar (hLower ▸ hSol₁) (hLower ▸ hCentre) (hLower ▸ hSlope₁)
    (fun w hw => hTerminalPaper.1 w (hvRaw ▸ hw))
  have hRI : regionIEps a t c Λ ε = RI := by
    have hCurve (u : ℝ) := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
    simp only [RI, regionIEps, regionIEpsSet, hCurve, cEps, c, t]
  have hRay : MapsTo (fun V => (t, V)) (Icc (b0VGamma n t) V₀) P :=
    fun _ hV => ⟨hat.le, ht, hV.1, hV.2⟩
  have hIso := mainNoncollapsing_integralChart (c := c) (ε := ε) ht hA hLNeg hV₀.1 hB0 hRay hBgSlope
  obtain ⟨hF, hJ_F, hDer_F, hZero⟩ := hIso
  let H := K ∘ Function.invFunOn F (Icc L V₀)
  let ΩT := outgoingChartLapse (Icc Wε W₀) H d.lapse
  let rT := outgoingChartField H d.radius
  let φT := outgoingChartField H d.scalar
  have hRect : PT = kR a t Wε W₀ := mainNoncollapsing_upperDomain hLNeg hV₀.1 hZero hF
  have hSolT := mainNoncollapsing_upperSolution hat hKV hF hKsmall (hKv.symm ▸ htv) d hDomain hSlope
  have hDataT := mainNoncollapsing_upperTerminalTrace
    (Ωb := Ωb) (rb := rb) (φb := φb) (Ω := d.lapse) (r := d.radius) (φ := d.scalar)
    ht hF (fun V => (hJ V).1)
    (fun V hV => ⟨hB0.2.2.2.2.2.1 _ (hRay (hOldSub hV)), hBgSlope _ (hRay (hOldSub hV))⟩)
    hJ_F (fun V hV => hTerminal V (hOldSub hV))
  have hDerK : HasDerivAt K (2 * (n : ℝ) * |L| ^ (2 * (n : ℝ) - 1)) L :=
    hTerminalPaper.2.2 ▸ (hJ L).1
  have hBoundary := mainNoncollapsing_seamMatching hKV hF hDer_F hKv hDerK d.lapse d.radius d.scalar
  let T := bnTildeV n a V₀ Ωb rb ε
  have hFt : EqOn F T (Icc 0 V₀) := (mainNoncollapsing_fullChart hV₀.1 ⟨hat.le, ht⟩ hB0).2
  have hTop : W₀ = T V₀ := hFt ⟨hV₀.1.le, le_rfl⟩
  have hSharpW : VSharp ≤ W₀ := hTop.symm ▸
    (by linarith only [hSharpPos] : VSharp ≤ 2 * VSharp).trans hWidth
  have hSharpT : VSharp ∈ Icc 0 (T V₀) := ⟨hSharpPos.le, hTop ▸ hSharpW⟩
  let z := Function.invFunOn T (Icc 0 V₀) VSharp
  have hz : z ∈ Icc 0 V₀ := hT.mapsTo_inv hSharpT
  have hFz : F z = VSharp := (hFt hz).trans (hT.rightInvOn hSharpT)
  have hInv : Function.invFunOn F (Icc L V₀) VSharp = z :=
    hFz ▸ hF.leftInvOn ⟨hLNeg.le.trans hz.1, hz.2⟩
  have hMargin' : |a| / 16 < rT (a, VSharp) := by
    change |a| / 16 < d.radius (a, K (Function.invFunOn F (Icc L V₀) VSharp))
    rw [hInv]
    exact hMargin
  have hBondiI (w w' : ℝ) (hw : (a, w) ∈ RI) (hw' : (a, w') ∈ Db)
      (he : d.radius (a, w) = r (a, w')) :
      |d.scalar (a, w) - φ (a, w')| ≤ C_in * ε ∧
      |bondiDr1 D₁ d.radius d.scalar (a, w) - bondiDr1 Db r φ (a, w')| ≤ C_in * ε ∧
      |bondiDr2 D₁ d.radius d.scalar (a, w) - bondiDr2 Db r φ (a, w')| ≤ C_in * ε := by
    obtain ⟨h0, h1, h2⟩ := hCompare w w' (hRI.symm ▸ hw) (hDP ▸ hw') he
    have hMem : (a, w) ∈ D₁ := Or.inl hw
    have hPosB := hBg.2.2.2.2.2.1 _ hw'
    rw [← hLower, ← hDP] at h1 h2
    have h2ε := bondiDr2_eq_quotient (D := D₁) hSol₁.2.1
      (hSol₁.2.2.2.1.of_le (by norm_num)) (hSol₁.2.2.2.2.1.of_le (by norm_num))
      hMem (hSlope₁ _ hMem).ne'
    have h2b := bondiDr2_eq_quotient (D := Db) (hDP.symm ▸ hPaper.2.1)
      (hDP.symm ▸ hPaper.2.2.2.1.of_le (by norm_num))
      (hDP.symm ▸ hPaper.2.2.2.2.1.of_le (by norm_num)) hw' hPosB.ne'
    have hCinc : CI * ε ≤ C_in * ε := mul_le_mul_of_nonneg_right
      ((le_max_left CI CR).trans (le_max_left (max CI CR) CFIn)) hε.1.le
    exact ⟨h0.trans hCinc, h1.trans hCinc, (by rwa [h2ε, h2b] : _ ≤ CI * ε).trans hCinc⟩
  have hHalfCurve : a / 2 ≤ vCurve ((1 - ε) * c) Λ a := by
    have hCurveOrder := (RrChainB.rr64A_sourceCurveCutoff hn hΛ).2 c (b0c_sq_eq n hn)
      a haG ε ⟨hε.1, hεG⟩ a ⟨le_rfl, hat.le⟩
    have hNeg := vCurveEps_neg c Λ ε a hΛ hce ha.2
    have hAbs := hCurveOrder.2
    rw [abs_of_neg hNeg, abs_of_neg ha.2] at hAbs
    change a / 2 ≤ vCurve (cEps c ε) Λ a
    rw [← congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) a]
    linarith only [hAbs]
  have hCover₁ : centreTriangle a (a / 2) ⊆ D₁ := by
    rw [hD₁]
    exact fun _ hp => ⟨hp.1, hp.2.1.trans (hp.2.2.trans hTimeHalf.le),
      hp.2.1, hp.2.2.trans (hTimeHalf.trans htv).le⟩
  have hCoverB : centreTriangle a (a / 2) ⊆ Db := by
    rw [hDP]
    exact fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans_lt haHalf'.2⟩
  have hBsol : IsDoubleNullSolution 3 Λ Db Ω r φ := hDP.symm ▸ hPaper
  have hBcenter : HasCenterData Db (phiCenterLog c) Ω r φ := hDP.symm ▸ hPaperCentre
  have hHalfA : a < a / 2 := by linarith only [ha.2]
  have hHalfSlice (w : ℝ) (hw : w ∈ Icc a (a / 2)) : (a, w) ∈ centreTriangle a (a / 2) :=
    ⟨le_rfl, hw.1, hw.2⟩
  have hHalfIncoming (w : ℝ) (hw : w ∈ Icc a (a / 2)) : (a, w) ∈ RI :=
    ⟨le_rfl, hat.le, hw.1, hw.2.trans hHalfCurve⟩
  have hStart₁ := (hCentre.1 _ (hCover₁ (hHalfSlice a ⟨le_rfl, hHalfA.le⟩))).2.mpr rfl
  have hStartB := (hBcenter.1 _ (hCoverB (hHalfSlice a ⟨le_rfl, hHalfA.le⟩))).2.mpr rfl
  have hJ₁ := mainNoncollapsing_realizedDatumJets hHalfA hrIn hSol₁
    (fun w hw => hCover₁ (hHalfSlice w hw)) hSlope₁ hStart₁
    (mainNoncollapsing_nearCentreRadius hΛ.le ha.2 hSol₁ hCentre hCover₁)
    (fun w hw => hRealize w ⟨hw.1, hw.2.trans (hTimeHalf.trans (htv.trans_le hKTop)).le⟩)
  have hJB := mainNoncollapsing_realizedDatumJets hHalfA hrIn hBsol
    (fun w hw => hCoverB (hHalfSlice w hw)) hBg.2.2.2.2.2.1 hStartB
    (mainNoncollapsing_nearCentreRadius hΛ.le ha.2 hBsol hBcenter hCoverB)
    (fun w hw => hPaper0 w (hCoverB (hHalfSlice w hw)))
  have hDatumCompare (i : ℕ) (hi : i ≤ 2) (ρ : ℝ) (hρ : ρ ∈ Icc 0 (|a| / 16)) :
      |iteratedDerivWithin i φdata (Icc 0 (|a| / 16)) ρ -
        iteratedDerivWithin i φd0 (Icc 0 (|a| / 16)) ρ| ≤ C_in * ε := by
    obtain ⟨w, hw, he, h0, h1, h2⟩ := hJ₁ ρ hρ
    obtain ⟨w', hw', he', h0', h1', h2'⟩ := hJB ρ hρ
    obtain ⟨hs, hFirst, hSecond⟩ :=
      hBondiI w w' (hHalfIncoming w hw) (hCoverB (hHalfSlice w' hw')) (he.trans he'.symm)
    interval_cases i
    · simpa only [iteratedDerivWithin_zero, h0, h0'] using hs
    · simpa only [h1, h1'] using hFirst
    · simpa only [h2, h2'] using hSecond
  have hUpperCompare' (W V : ℝ) (hW : W ∈ Icc Wε VSharp)
      (hV : (a,V) ∈ regionIIV n c Λ a ∪ regionExt a V₀) (he : rT (a,W) = rV (a,V)) :
      |φT (a,W) - φV (a,V)| ≤ C_in * ε ∧
      |bondiDr1 PT rT φT (a,W) -
        bondiDr1 (regionIIV n c Λ a ∪ regionExt a V₀) rV φV (a,V)| ≤ C_in * ε ∧
      |bondiDr2 PT rT φT (a,W) -
        bondiDr2 (regionIIV n c Λ a ∪ regionExt a V₀) rV φV (a,V)| ≤ C_in * ε := by
    rw [hRect]
    obtain ⟨h₀,h₁,h₂⟩ := hUpperCompare.2 W V hW hV he
    have hCinc : CR * ε ≤ C_in * ε := mul_le_mul_of_nonneg_right
      ((le_max_right CI CR).trans (le_max_left (max CI CR) CFIn)) hε.1.le
    exact ⟨h₀.trans hCinc, h₁.trans hCinc, h₂.trans hCinc⟩
  have hS₁ : RrChainC.firstStrip c Λ a ε = S₁ := by
    ext p
    simp only [RrChainC.firstStrip, NCData.regionIIEps, S₁, regionIIEpsS1Set, Set.mem_ofPred_eq,
      Eps290.vCurveEps_eq_vCurve, hvEq]
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩,
      fun hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hv.le⟩,hp.2.2.2⟩⟩
  have hFResult := hFCompare ε hεF (K V₀) (hvEq.symm ▸ hKTop) _ _ _ d hDomain
    (fun w hw => hTerminalPaper.1 w (hvEq ▸ hw)) (hvEq.symm ▸ (hD₁ ▸ hSlope₁))
  have hLowerCompare (w w' : ℝ) (hw : (a,w) ∈ D₁) (hw' : (a,w') ∈ Db)
      (he : d.radius (a,w) = r (a,w')) :
      |d.scalar (a,w) - φ (a,w')| ≤ C_in * ε ∧
      |bondiDr1 D₁ d.radius d.scalar (a,w) - bondiDr1 Db r φ (a,w')| ≤ C_in * ε ∧
      |bondiDr2 D₁ d.radius d.scalar (a,w) - bondiDr2 Db r φ (a,w')| ≤ C_in * ε := by
    rcases hw with hw | hw
    · exact hBondiI w w' hw hw' he
    · have h := hFResult.2 w w' (hS₁.symm ▸ hw) hw' he
      change _ ∧ |bondiDr1 (kM a (uEps ε) (vCurveEps (b0c n) Λ ε (uEps ε))) d.radius d.scalar (a,w) -
        bondiDr1 Db r φ (a,w')| ≤ CFIn * ε ∧
        |bondiDr2 (kM a (uEps ε) (vCurveEps (b0c n) Λ ε (uEps ε))) d.radius d.scalar (a,w) -
        bondiDr2 Db r φ (a,w')| ≤ CFIn * ε at h
      rw [← hLower] at h
      have hCinc := mul_le_mul_of_nonneg_right (le_max_right (max CI CR) CFIn) hε.1.le
      exact ⟨h.1.trans hCinc,h.2.1.trans hCinc,h.2.2.trans hCinc⟩
  let inv := inverseVChart m
  refine ⟨d.lapse, d.radius, d.scalar,
    (fun p => d.lapse (p.1, inv p.2) * derivWithin inv (Iio 0) p.2),
    (fun p => d.radius (p.1, inv p.2)), (fun p => d.scalar (p.1, inv p.2)),
    ΩT, rT, φT, φdata, hat, hSharpW, hMargin'.le, hSol₁, hCentre, hTrace₁, hSlope₁,
    hSol₁V, hFields₁, hPos₁, hRect.symm ▸ hSolT.1, hRect.symm ▸ hSolT.2.1,
    (fun u _ => hBoundary u), hDataT, ?_, ?_, ?_, ?_, ?_, ?_, hLowerCompare, ?_, hUpperCompare', hRegularData, ?_, ?_, hDatumCompare, hExists, hEvery⟩
  · rw [hRect]
    exact hStripRows.1
  · rw [hRect]
    exact hStripRows.2
  · rw [hRect]
    intro p hp
    exact hExtRows.1 p ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
  · rw [hRect]
    exact hExtRows.2
  · rw [hLower, ← hS₁]
    have h := hFResult.1
    exact h
  · intro w hw
    obtain ⟨w', hw', he⟩ := hPartnersI w (hRI.symm ▸ hw)
    exact ⟨w', hDP.symm ▸ hw', he⟩
  · intro W hW
    obtain ⟨V,hV,hEq⟩ := hUpperCompare.1 W hW
    exact ⟨V,hV,hEq⟩
  · intro w hw
    rw [hD₁] at hw
    exact hRealize w ⟨hw.2.2.1, hw.2.2.2.trans hKTop⟩
  · intro W hW
    have hw := hF.mapsTo_inv (show W ∈ Icc Wε W₀ from ⟨hW.1, hW.2.trans hSharpW⟩)
    have hk := hKsmall.mapsTo hw
    exact hRealize _ ⟨hat.le.trans (htv.le.trans (hKv ▸ hk.1)), hk.2⟩

end CriticalCollapse.Cond
