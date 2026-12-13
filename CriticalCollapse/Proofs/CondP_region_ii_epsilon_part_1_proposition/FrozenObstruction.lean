module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenBackground
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section6.RegionIIEpsS1Set
public import CriticalCollapse.Section6.CoordVEpsMap
public import CriticalCollapse.Section6.HHatFn
public import CriticalCollapse.Section6.DVh1
public import CriticalCollapse.Section6.DVh2
public import CriticalCollapse.Section6.DVh3
public import CriticalCollapse.Section6.DVh4
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace CriticalCollapse.Cond

namespace FirstStripFrozen

export CriticalCollapse (regionIIEpsS1Set coordVEpsMap hHatFn dVh1 dVh2 dVh3 dVh4)

end FirstStripFrozen

open FirstStripFrozen Set

set_option autoImplicit false

/-- The verbatim conclusion of the frozen `regionIIEpsilonPart1Proposition`. -/
def FrozenRegionIIEpsilonPart1Conclusion (n : ℕ) (c Λ : ℝ) : Prop :=
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let αε := alphaC cε
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε : ℝ × ℝ → ℝ,
          let Hhat : ℝ → ℝ := hHatFn c Λ uIn ε r
          let VCε : ℝ → ℝ := fun u' => coordV n (vCurve cε Λ u')
          let uCε : ℝ → ℝ := fun V' => uCurve cε Λ (-|V'| ^ (2 * N))
          let uCVε : ℝ → ℝ := fun W => uCurve cε Λ (-|W| ^ (2 * nε))
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v : ℝ, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          (∀ p ∈ S1V, 0 < rVeε p ∧ 0 < partialV S1V rVeε p) ∧
          -- `c_ε`-analogues on `S₁` (Section 4 `A3/A4`, `preliminary bounds II`, `L.1537–1648`)
          (∀ p ∈ S1,
            let γε := lapseGamma D1 Ω2ε rε
            |γε p - gammaA cε Λ p| ≤
              |p.1| ^ ((2 - αε) / 2) * (|p.2| ^ (cε ^ 2) * |p.1| ^ (-cε ^ 2) + |p.1| ^ 2)⁻¹ ∧
            |partialV D1 rε p - dvRA cε Λ p| ≤
              |p.1| ^ ((2 - αε) / 2) * (1 + |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2)) ∧
            C⁻¹ * (|p.2| ^ (cε ^ 2) * |p.1| ^ (-cε ^ 2) + |p.1| ^ 2)⁻¹ ≤ γε p ∧
            γε p ≤ C * (|p.2| ^ (cε ^ 2) * |p.1| ^ (-cε ^ 2) + |p.1| ^ 2)⁻¹ ∧
            C⁻¹ * (1 + |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2)) ≤ partialV D1 rε p ∧
            partialV D1 rε p ≤ C * (1 + |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2)) ∧
            |rε p - -p.1 / 2| ≤ C * |p.1| ^ (cε ^ 2 + 2) ∧
            |partialU D1 rε p + 1 / 2| ≤ C * |p.1| ^ 2) ∧
          -- `C³` estimates in `(u, V^ε)` / `V̂` (`RR-64-B'`, L.1685–1817 with `c → c_ε`)
          (∀ p ∈ S1V,
            let γVeε := lapseGamma S1V Ω2Veε rVeε
            let lΩVeε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Veε q)
            let lΩVh : ℝ × ℝ → ℝ := fun q => lΩVeε q - Hhat q.2
            C⁻¹ * |p.1| ≤ rVeε p ∧ rVeε p ≤ C * |p.1| ∧
            C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ≤ γVeε p ∧
            γVeε p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ∧
            C⁻¹ * (|p.1| ^ (cε ^ 2 + 2) + |p.2| ^ (2 * nε - 1)) ≤ partialV S1V rVeε p ∧
            partialV S1V rVeε p ≤ C * (|p.1| ^ (cε ^ 2 + 2) + |p.2| ^ (2 * nε - 1)) ∧
            C⁻¹ * |p.1| ^ (cε ^ 2) ≤ Ω2Veε p ∧ Ω2Veε p ≤ C * |p.1| ^ (cε ^ 2) ∧
            |partialU S1V φVeε p - (cε / |p.1|)| ≤ C * |p.1| ^ (1 - αε) ∧
            |partialV S1V φVeε p| ≤
              C * (|p.2| ^ (nε - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (cε ^ 2 + 1)) ∧
            |partialU S1V (partialV S1V φVeε) p| ≤
              C * (|p.2| ^ (nε - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (cε ^ 2)) ∧
            |partialU S1V lΩVeε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |partialU S1V (partialU S1V rVeε) p| ≤ C * |p.1| ∧
            (p.2 ≠ coordVε uEps →
              |dVh1 S1V Hhat lΩVh p| + |dVh1 S1V Hhat lΩVh (uCVε p.2, p.2)| ≤
                C * (|p.1| ^ (cε ^ 2 + 1) + |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ)) ∧
              |dVh2 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (2 * cε ^ 2 + 3) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (2 * nε - 2)) ∧
              |Real.sqrt (rVeε p) * dVh2 S1V Hhat φVeε p| ≤
                C * (|p.2| ^ (nε - 2) + |p.1| ^ (2 * cε ^ 2 + (5 / 2 : ℝ))) ∧
              |partialU S1V (dVh2 S1V Hhat φVeε) p| ≤
                C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (nε - 2) + |p.1| ^ (2 * cε ^ 2 + 1)) ∧
              |partialU S1V (dVh1 S1V Hhat lΩVh) p| ≤
                C * (|p.1| ^ (cε ^ 2) + |p.2| ^ (nε - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
              |dVh2 S1V Hhat lΩVh p| ≤
                C * (|p.1| ^ (2 * cε ^ 2 + 2) + |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ)) ∧
              |partialU S1V (partialU S1V (dVh1 S1V Hhat rVeε)) p| ≤ C * |p.1| ^ (cε ^ 2) ∧
              |partialU S1V (dVh2 S1V Hhat rVeε) p| ≤ C * (|p.1| ^ (2 * cε ^ 2 + 2) +
                |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (cε ^ 2 + 1)) ∧
              |dVh3 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 4) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (2 * nε - 3)) ∧
              |Real.sqrt (rVeε p) * dVh3 S1V Hhat φVeε p| ≤
                C * (|p.1| ^ (3 * cε ^ 2 + (7 / 2 : ℝ)) + |p.2| ^ (nε - 3) +
                |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) *
                  |p.1| ^ (cε ^ 2 + (3 / 2 : ℝ))) ∧
              |dVh3 S1V Hhat lΩVh p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 3) +
                |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (nε - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
              |dVh4 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (4 * cε ^ 2 + 5) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (nε - 3)))) ∧
          -- Bondi `C³` estimates (`L.2562`, `RR-64-D1`)
          (∀ p ∈ S1,
            |lapseGammaBar D1 rε p| ≤ C ∧ |partialU D1 φε p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
          (∀ v : ℝ, (uIn, v) ∈ S1 →
            |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 D1 rε φε (uIn, v)| ≤ C_in ∧
            |bondiDr2 D1 rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 D1 rε φε (uIn, v)| ≤ C_in) ∧
          -- Difference bootstrap `(A1 II diffference)`–`(A4 II diffference)` (L.2576–2579)
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let dVφ : ℝ × ℝ → ℝ := fun q =>
              partialV S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
                (1 - ε) * partialV P_bg φV q
            let dUφ : ℝ × ℝ → ℝ := fun q =>
              partialU S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
                (1 - ε) * partialU P_bg φV q
            (∫ V' in VCε p.1..V, dVφ (p.1, V') ^ 2) +
                (∫ u' in p.1..uCε V, ∫ V' in VCε u'..V, |u'|⁻¹ * dVφ (u', V') ^ 2) ≤
              C * (ε ^ 2 * |p.1| ^ (2 - (8 * N - 1) / (2 * N ^ 2) - 2 * η)) ∧
            (∫ u' in p.1..uCε V, |u'| ^ (c ^ 2) * dUφ (u', V) ^ 2) ≤
              C * (ε ^ 2 * |p.1| ^ ((5 * N - 1) / (4 * N ^ 2) - 2 * η)) ∧
            |(γε p)⁻¹ - (γ_bg p)⁻¹| ≤
              C * (ε * (|p.2 / p.1| ^ (c ^ 2 - η) + |p.1| ^ (2 - η))) ∧
            |partialV S1V rVeε (p.1, coordVε p.2) - partialV P_bg rV (p.1, V)| ≤
              C * (ε * (|V| ^ (2 * N - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)))) ∧
          -- `C¹` double-null difference estimates (L.2609–2611)
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γV_bg := lapseGamma P_bg Ω2V rV
            let qε : ℝ × ℝ := (p.1, coordVε p.2)
            let q0 : ℝ × ℝ := (p.1, V)
            |rε p - r p| ≤ C * (ε * |p.1| ^ (c ^ 2 + 2 - η)) ∧
            |partialU D1 rε p - partialU D_bg r p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
            |partialV S1V (partialU S1V rVeε) qε - partialV P_bg (partialU P_bg rV) q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - η) + ε * |V| ^ (2 * N - 1 - η) * |p.1| ^ (-1 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 - α - η)) ∧
            |partialV S1V φVeε qε - (1 - ε) * partialV P_bg φV q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - η) +
                ε * |V| ^ (N - 1 - η) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S1V (lapseGamma S1V Ω2Veε rVeε) qε - partialV P_bg γV_bg q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 - 1 - η) +
                ε * |V| ^ (2 * N - 2 - η) * |p.1| ^ (-c ^ 2 - 4))) ∧
          -- Bondi `C²` difference estimates `(Bondi gamma diff RII)`–`(Bondi drn phi diff RII)`
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let γBarε := lapseGammaBar D1 rε
            let γBar_bg := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
            |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 - α - η)) ∧
            |bondiDr1 D1 rε (partialU D1 φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ))) ∧
          -- `C_in RII difference` (L.2627): equal-radius `C²` convergence on `C_in^+ ∩ S₁`
          (∀ v, (uIn, v) ∈ S1 → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
          (∀ v v', (uIn, v) ∈ S1 → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 D1 rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 D1 rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε)

private theorem firstStrip_curve_at_neg_two {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    vCurve c (-2) u = -((4 : ℝ) ^ (-2 : ℝ) * |u| ^ (c ^ 2 + 2)) := by
  have hpow : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC
    field_simp
    ring
  have hbase : (4 : ℝ) ^ (-(1 / (2 * c ^ 2))) * (2 : ℝ) ^ (1 / c ^ 2) = 1 := by
    have he : (2 : ℝ) * (-(1 / (2 * c ^ 2))) = -(1 / c ^ 2) := by
      field_simp
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      he, ← Real.rpow_add (by norm_num)]
    simp
  unfold vCurve zC
  rw [hpow, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
    show |(-2 : ℝ)| = 2 by norm_num]
  congr 1
  calc
    _ = (4 : ℝ) ^ (-2 : ℝ) *
        ((4 : ℝ) ^ (-(1 / (2 * c ^ 2))) * (2 : ℝ) ^ (1 / c ^ 2)) *
        |u| ^ (c ^ 2 + 2) := by ring
    _ = _ := by rw [hbase, mul_one]

private theorem firstStrip_background_partialV_zero {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε : ℝ} (hc : 0 < c) (hu : uIn < 0) (hu₁ : |uIn| < 1)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (rV : ℝ × ℝ → ℝ) :
    partialV (regionIIV n c (-2) uIn ∪
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}) rV
      (uIn, coordV n (vCurve ((1 - ε) * c) (-2) uIn)) = 0 := by
  let cε := (1 - ε) * c
  let Q : Set (ℝ × ℝ) := {q | coordV n (vCurve c (-2) q.1) ≤ q.2}
  have hcε : 0 < cε := mul_pos (sub_pos.mpr hε.2) hc
  have hcc : cε < c := by
    dsimp [cε]
    nlinarith only [mul_pos hε.1 hc]
  have hPow : cε ^ 2 + 2 < c ^ 2 + 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hcc) (add_pos hc hcε)]
  have hcoef : 0 < (4 : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hcurve : vCurve cε (-2) uIn < vCurve c (-2) uIn := by
    rw [firstStrip_curve_at_neg_two hcε.ne', firstStrip_curve_at_neg_two hc.ne']
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_gt (abs_pos.mpr hu.ne) hu₁ hPow) hcoef)
  have hcNeg (u : ℝ) (hu₀ : u < 0) : vCurve c (-2) u < 0 := by
    rw [firstStrip_curve_at_neg_two hc.ne']
    exact neg_lt_zero.mpr (mul_pos hcoef (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _))
  have he : 0 < (1 / (2 * (n : ℝ))) := by positivity
  have hCoord : StrictMonoOn (coordV n) (Iio 0) := by
    intro v hv w hw hvw
    change -|v| ^ (1 / (2 * (n : ℝ))) < -|w| ^ (1 / (2 * (n : ℝ)))
    rw [abs_of_neg hv, abs_of_neg hw]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hw.le) (neg_lt_neg hvw) he)
  have hC : Continuous (fun q : ℝ × ℝ => coordV n (vCurve c (-2) q.1)) := by
    have hcv : Continuous (coordV n) :=
      ((Real.continuous_rpow_const he.le).comp continuous_abs).neg
    have hvc : Continuous (vCurve c (-2)) := by
      rw [show vCurve c (-2) = fun u => -((4 : ℝ) ^ (-2 : ℝ) * |u| ^ (c ^ 2 + 2)) from
        funext (firstStrip_curve_at_neg_two hc.ne')]
      exact (continuous_const.mul ((Real.continuous_rpow_const
        (by nlinarith only [sq_nonneg c] : 0 ≤ c ^ 2 + 2)).comp continuous_abs)).neg
    exact hcv.comp (hvc.comp continuous_fst)
  have hClosed : IsClosed Q := isClosed_le hC continuous_snd
  have hSub : regionIIV n c (-2) uIn ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀} ⊆ Q := by
    rintro _ (⟨p, hp, rfl⟩ | hp)
    · exact hCoord.monotoneOn (hcNeg _ hp.2.1) hp.2.2.2 hp.2.2.1
    · exact (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)).trans hp.2.2.1
  have hOutside : (uIn, coordV n (vCurve cε (-2) uIn)) ∉ Q :=
    (hCoord (hcurve.trans (hcNeg _ hu)) (hcNeg _ hu) hcurve).not_ge
  rw [partialV, fderivWithin_zero_of_notMem_closure
    (fun h => hOutside (closure_minimal hSub hClosed h)), zero_apply]

/-- On a fixed small incoming cone at `Λ = -2`, the frozen A4 estimate and the
frozen lower bound for the perturbed radius slope cannot hold for all small ε. -/
theorem frozenRegionIIEpsilonPart1_A4_incompatible {n : ℕ} (hn : 4 ≤ n)
    {c : ℝ} (hc : 0 < c) (hcSq : c ^ 2 < 1)
    {a V₀ η C ε₀ : ℝ} (haNeg : a < 0) (haAbs : |a| < 1) (hηOne : η ≤ 1)
    (hC : 0 < C) (hε₀ : 0 < ε₀) (rV : ℝ × ℝ → ℝ) :
    ¬ (∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let P_bg := regionIIV n c (-2) a ∪
          {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let S1 := regionIIEpsS1Set c (-2) a ε
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        ∃ rVeε : ℝ × ℝ → ℝ,
          a < uEps ∧
          (∀ p ∈ S1V,
            C⁻¹ * (|p.1| ^ (cε ^ 2 + 2) + |p.2| ^ (2 * nε - 1)) ≤ partialV S1V rVeε p) ∧
          (∀ p ∈ S1,
            let V := coordV n p.2
            |partialV S1V rVeε (p.1, coordVε p.2) - partialV P_bg rV (p.1, V)| ≤
              C * (ε * (|V| ^ (2 * N - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η))))) := by
  intro hFields
  -- Keep the incoming time fixed while taking epsilon below the slope scale.
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let δ := |a| ^ 3 / (4 * C ^ 2)
  have hδ : 0 < δ := div_pos (pow_pos (abs_pos.mpr haNeg.ne) _) (by positivity)
  let ε := min (min ε₀ 1) δ / 2
  have hMinε : 0 < min (min ε₀ 1) δ := lt_min (lt_min hε₀ one_pos) hδ
  have hεPos : 0 < ε := half_pos hMinε
  have hεLt : ε < min (min ε₀ 1) δ := half_lt_self hMinε
  have hε : ε ∈ Ioo 0 ε₀ :=
    ⟨hεPos, hεLt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨hεPos, hεLt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  let t := uEpsVal ε
  let cε := (1 - ε) * c
  let v := vCurve cε (-2) a
  let V := coordV n v
  let S1 := regionIIEpsS1Set c (-2) a ε
  let S1V := (fun p : ℝ × ℝ => (p.1, coordVEpsMap c ε p.2)) '' S1
  obtain ⟨rVeε, hat, hEst, hDiff⟩ := hFields ε hε
  have ht : t < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hcε : 0 < cε := mul_pos (sub_pos.mpr hε1.2) hc
  have hcεc : cε < c := by dsimp [cε]; nlinarith only [mul_pos hεPos hc]
  have hcεSq : cε ^ 2 < 1 := by
    nlinarith only [hcSq, mul_pos (sub_pos.mpr hcεc) (add_pos hc hcε)]
  have hcoef : 0 < (4 : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have habs : 0 < |a| := abs_pos.mpr haNeg.ne
  have hp : (a, v) ∈ S1 := by
    refine ⟨le_rfl, hat.le, le_rfl, ?_⟩
    change vCurve cε (-2) a ≤ vCurve cε (-2) t
    rw [firstStrip_curve_at_neg_two hcε.ne', firstStrip_curve_at_neg_two hcε.ne']
    apply neg_le_neg (mul_le_mul_of_nonneg_left ?_ hcoef.le)
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_of_neg haNeg, abs_of_neg ht]
      exact neg_le_neg hat.le
    · positivity
  have hq : (a, coordVEpsMap c ε v) ∈ S1V := ⟨(a, v), hp, rfl⟩
  have hVAbs : |V| ≤ 1 := by
    have hvAbs : |v| ≤ 1 := by
      simp only [v, firstStrip_curve_at_neg_two hcε.ne', abs_neg,
        abs_of_pos (mul_pos hcoef (Real.rpow_pos_of_pos habs _))]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))).trans
        (Real.rpow_le_one (abs_nonneg _) haAbs.le (by positivity))
    have he : 0 ≤ (1 / (2 * (n : ℝ))) := by positivity
    simpa only [V, coordV, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _)] using
      Real.rpow_le_one (abs_nonneg v) hvAbs he
  have hZero := firstStrip_background_partialV_zero (n := n) (by omega) (V₀ := V₀)
    hc haNeg haAbs hε1 rV
  let slope := partialV S1V rVeε (a, coordVEpsMap c ε v)
  have hLower := hEst (a, coordVEpsMap c ε v) hq
  have hA4 := hDiff (a, v) hp
  change C⁻¹ * (|a| ^ (cε ^ 2 + 2) +
    |coordVEpsMap c ε v| ^ (2 * (1 / (2 * (1 - cε ^ 2))) - 1)) ≤ slope at hLower
  change |slope - partialV (regionIIV n c (-2) a ∪
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}) rV (a, V)| ≤
    C * (ε * (|V| ^ (2 * (n : ℝ) - 1 - η) + |a| ^ (c ^ 2 + 2 - η))) at hA4
  change partialV (regionIIV n c (-2) a ∪
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}) rV (a, V) = 0 at hZero
  rw [hZero, sub_zero] at hA4
  have hSlopeLower : |a| ^ 3 / C ≤ slope := by
    rw [div_eq_inv_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC.le)) hLower
    have hpow : |a| ^ (3 : ℝ) ≤ |a| ^ (cε ^ 2 + 2) :=
      Real.rpow_le_rpow_of_exponent_ge habs haAbs.le (by linarith only [hcεSq])
    rw [Real.rpow_ofNat] at hpow
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have hSlopeUpper : slope ≤ 2 * C * ε := calc
    slope ≤ |slope| := le_abs_self _
    _ ≤ _ := hA4
    _ ≤ C * (ε * (1 + 1)) := by
      gcongr
      · exact Real.rpow_le_one (abs_nonneg _) hVAbs (by linarith only [hnR, hηOne])
      · exact Real.rpow_le_one habs.le haAbs.le (by linarith only [sq_nonneg c, hηOne])
    _ = 2 * C * ε := by ring
  have hεBound : ε * (4 * C ^ 2) < |a| ^ 3 :=
    (lt_div_iff₀ (by positivity)).mp (hεLt.trans_le (min_le_right _ _))
  have hContra := (div_le_iff₀ hC).mp (hSlopeLower.trans hSlopeUpper)
  nlinarith only [hContra, hεBound, mul_pos hεPos (sq_pos_of_pos hC)]

/-- At `Λ = -2`, the lower radius slope bound and the A4 difference bound
contradict each other on the incoming endpoint of the perturbed matching curve. -/
theorem frozenRegionIIEpsilonPart1_false (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ = -2) :
    ¬ FrozenRegionIIEpsilonPart1Conclusion n c Λ := by
  subst Λ
  have hB := Elem.b0Par_c_pos n hn
  have hSq := Elem.b0c_sq_eq n hn
  have hcc : Elem.b0c n = c := by
    rcases lt_trichotomy (Elem.b0c n) c with hlt | heq | hgt
    · nlinarith only [hcn, hSq, mul_pos (sub_pos.mpr hlt) (add_pos hc hB)]
    · exact heq
    · nlinarith only [hcn, hSq, mul_pos (sub_pos.mpr hgt) (add_pos hB hc)]
  have hcSq : c ^ 2 < 1 := hcc ▸ (Elem.b0Par_c_sq_mem n hn).1.2
  intro hFrozen
  obtain ⟨Cbg, hCbg, UB, hUB, VB, hVB, hBackground⟩ :=
    frozenRegionI_background_exists n hn (-2) (by norm_num)
  obtain ⟨η₀, hη₀, hη⟩ := hFrozen Cbg hCbg
  let η := min η₀ 1 / 2
  have hηPos : 0 < η := half_pos (lt_min hη₀ one_pos)
  have hηLt : η < η₀ := (half_lt_self (lt_min hη₀ one_pos)).trans_le (min_le_left _ _)
  have hηOne : η ≤ 1 := (half_lt_self (lt_min hη₀ one_pos)).le.trans (min_le_right _ _)
  obtain ⟨U, VStar, C, hU, hVStar, hC, hResult⟩ := hη η ⟨hηPos, hηLt⟩
  let a := -(min (min UB U) 1 / 2)
  let W := min VB VStar / 2
  have hMinU : 0 < min (min UB U) 1 := lt_min (lt_min hUB hU) one_pos
  have haNeg : a < 0 := neg_lt_zero.mpr (half_pos hMinU)
  have haAbs : |a| < 1 := by
    rw [abs_of_neg haNeg, show -a = min (min UB U) 1 / 2 by simp [a]]
    linarith only [min_le_right (min UB U) (1 : ℝ)]
  have haB : a ∈ Ico (-UB) 0 := by
    refine ⟨?_, haNeg⟩
    dsimp [a]
    linarith only [(min_le_left (min UB U) (1 : ℝ)).trans (min_le_left UB U), hUB]
  have ha : a ∈ Ico (-U) 0 := by
    refine ⟨?_, haNeg⟩
    dsimp [a]
    linarith only [(min_le_left (min UB U) (1 : ℝ)).trans (min_le_right UB U), hU]
  have hWPos : 0 < W := half_pos (lt_min hVB hVStar)
  have hWB : W ∈ Ioc 0 VB := ⟨hWPos, by dsimp [W]; linarith only [min_le_left VB VStar, hVB]⟩
  have hW : W ∈ Ioc 0 VStar :=
    ⟨hWPos, by dsimp [W]; linarith only [min_le_right VB VStar, hVStar]⟩
  obtain ⟨Ω, r, φ, ΩV, rV, φV, hBg⟩ := hBackground a haB W hWB
  rw [hcc] at hBg
  obtain ⟨ε₀, _, hε₀, _, hFields⟩ := hResult a ha W hW Ω r φ ΩV rV φV hBg
  apply frozenRegionIIEpsilonPart1_A4_incompatible hn hc hcSq haNeg haAbs hηOne hC hε₀ rV
  intro ε hε
  obtain ⟨_, _, _, _, rVeε, _, hTime, _, _, _, _, _, _, _, _, hEst, _, _, hDiff, _⟩ :=
    hFields ε hε
  exact ⟨rVeε, hTime, fun p hp => (hEst p hp).2.2.2.2.1, fun p hp => (hDiff p hp).2.2.2⟩

-- Preserve the names of the frozen proof binders in the quantified type.
set_option linter.unusedVariables false in
/-- The frozen Proposition 6.4 is false, witnessed by n = 4 and Λ = -2. -/
theorem frozenRegionIIEpsilonPart1_not_universal :
    ¬ (∀ (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0),
      FrozenRegionIIEpsilonPart1Conclusion n c Λ) := by
  intro hFrozen
  have hc := Elem.b0Par_c_pos 4 le_rfl
  have hcn := Elem.b0c_sq_eq 4 le_rfl
  exact frozenRegionIIEpsilonPart1_false 4 le_rfl (Elem.b0c 4) hc hcn (-2) rfl
    (hFrozen 4 le_rfl (Elem.b0c 4) hc hcn (-2) (by norm_num))

end CriticalCollapse.Cond
