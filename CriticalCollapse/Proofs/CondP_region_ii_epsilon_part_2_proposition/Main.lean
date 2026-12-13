module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.CorrectedFrozenStatement
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SeamToFrozen
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenAllTimeSeam

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- Proposition 6.5 on the corrected full background cone, with the three audited predecessor interfaces. -/
theorem P_region_ii_epsilon_part_2_proposition_of_skel
    (h_P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus :
      CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus)
    (h_P_region_ii_epsilon_part_2_proposition_bondi_differences_strip :
      CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip)
    (h_P_region_ii_epsilon_part_2_proposition_c_in_convergence :
      CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
          -- Bondi `C²` differences on `S₂` (L.2740–2745, `P₅` pairing, `RR-F3` `|Ṽ_ε|^{1/2}` term)
          (∀ p ∈ S2V,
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
          (∀ u ∈ Set.Icc uIn uEps,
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
          (∀ W ∈ Set.Icc tildeVEps 0,
            ∃ V', (uIn, V') ∈ P_full ∧ rTε (uIn, W) = rBgV (uIn, V')) ∧
          (∀ W V', W ∈ Set.Icc tildeVEps 0 → (uIn, V') ∈ P_full →
            rTε (uIn, W) = rBgV (uIn, V') →
            |φTε (uIn, W) - φBgV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr1 S2T rTε φTε (uIn, W) -
              bondiDr1 P_full rBgV φBgV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr2 S2T rTε φTε (uIn, W) -
              bondiDr2 P_full rBgV φBgV (uIn, V')| ≤ C_in * ε) := by
  have hcanon : c = b0c n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcn.trans (b0c_sq_eq n hn).symm) with e | e
    · exact e
    · linarith only [e,hc,b0Par_c_pos n hn]
  subst c
  let c := b0c n
  intro Cbg hCbg
  obtain ⟨ηL,hηL,localSeam⟩ := regionIIEpsilonPart2_frozenAllTimeSeam hn hΛ
  obtain ⟨ηD,hηD,dev⟩ := regionIIEpsilonPart2_frozenOfLocalSeamEstimates n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨min ηL ηD,lt_min hηL hηD,?_⟩
  intro η hη
  obtain ⟨M,hM,UL,hUL,eL,heL,seam⟩ := localSeam η ⟨hη.1,hη.2.le.trans (min_le_left _ _)⟩
  obtain ⟨UD,VStar,C,hUD,hVStar,hC,develop⟩ := dev η ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩ M hM.le
  let U := min (1/2) (min UL UD)
  refine ⟨U,VStar,C,lt_min (by norm_num) (lt_min hUL hUD),hVStar,hC,?_⟩
  intro uIn hu V₀ hV O r f OV rV fV hBg
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  obtain ⟨eD,Cin,heD,hCin,get⟩ := develop uIn (cone (by simp [U,min_le_iff])) V₀ hV O r f OV rV fV hBg
  have he1 : 0 < eps1 uIn := by
    unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne),one_mul,abs_of_neg hu.2]
    linarith only [hu.1,show U ≤ 1/2 from min_le_left _ _]
  refine ⟨min eD (min eL (eps1 uIn)),Cin,lt_min heD (lt_min heL he1),hCin,?_⟩
  intro ε he t ce α N ne v V Pbg Dbg DbgV P OB RB FB RI S1 D1 coord S1V χ W SB E
  obtain ⟨O₁,r₁,f₁,Ov,rv,fv,O₂,r₂,f₂,hut,hs,hc₁,ht,hp,hv,htags,hs₂,hp₂,hmatch,hterm,
    point,bondi,inc,strip,edge,incoming⟩ := get ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have rows := seam uIn (cone (by simp [U,min_le_iff])) V₀ hV.1 Cbg O r f OV rV fV hBg ε
    ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ O₁ r₁ f₁ hs hc₁ ht hp
  refine ⟨O₁,r₁,f₁,Ov,rv,fv,O₂,r₂,f₂,hut,hs,hc₁,ht,hp,hv,htags,hs₂,hp₂,hmatch,hterm,
    point,bondi,inc,?_,?_,?_⟩
  · intro p h
    have H := rows p.1 ⟨h.1,h.2.1⟩
    exact strip p h (fun _ => ⟨H.2,H.1⟩)
  · intro u hu'
    have H := rows u hu'
    exact edge u hu' (fun _ => ⟨H.2,H.1⟩)
  · exact incoming (fun u hu' _ => (rows u hu').2)
      (fun _ j => (rows uIn ⟨le_rfl,hut.le⟩).1 (.scalar j))

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.P_region_ii_epsilon_part_2_proposition_of_skel
