module

public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0 B0x287 Elem Geom O2Chain
set_option autoImplicit false

/-- The matched-chart logarithmic radius difference and (A4 II difference) through the seam. -/
def O2_M2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ B : ℝ, 0 < B →
    let c := b0c n
    let α := alphaC c
    let κ := (2 - α) / 2
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ CJ : ℝ, 0 < CJ →
    ∃ C > 0,
    ∀ M3 M4 : ℝ, 0 ≤ M3 → 0 ≤ M4 →
    ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let d := NCData.cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      let I := NCData.regionIEps uIn (uEps ε) c Λ ε
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      S ⊆ De → I ⊆ De → IsDoubleNullSolution 3 Λ De Ωe re φe →
      HasCenterData I (phiCenterLog d) Ωe re φe →
      (∀ v ∈ Icc (uEps ε) (NCData.vCurveEps c Λ ε (uEps ε)),
        re (uEps ε, v) = r (uEps ε, v) ∧
        φe (uEps ε, v) = (1 - ε) * φb (toUV n (uEps ε, v))) →
      ∀ T : Set (ℝ × ℝ), IsBPast S T →
      (∀ u ∈ Icc uIn (uEps ε), (u, vCurve d Λ u) ∈ T) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c ^ 2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d ^ 2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let X := fun u : ℝ => |u| ^ (c ^ 2 + 2)
      let Y := fun v : ℝ => |v| ^ (c ^ 2)
      let vc := vCurve d Λ
      let uc := uCurve d Λ
      let J := fun p : ℝ × ℝ => printedJ D Ω r φ c d Λ p.1 p.2
      let Je := fun p : ℝ × ℝ => printedJ De Ωe re φe d d Λ p.1 p.2
      let g := fun s : ℝ => γ (s, vc s)
      let ge := fun s : ℝ => γe (s, vc s)
      let q := fun s : ℝ => |Λ| / 4 * |s| * g s
      let qe := fun s : ℝ => |Λ| / 4 * |s| * ge s
      let Q := fun p : ℝ × ℝ => ∫ s in p.1..uc p.2, q s
      let Qe := fun p : ℝ × ℝ => ∫ s in p.1..uc p.2, qe s
      let F := fun p : ℝ × ℝ => Real.exp (J p - Q p)
      let Fe := fun p : ℝ × ℝ => Real.exp (Je p - Qe p)
      (∀ p ∈ T,
        0 < partialV D r p ∧ 0 < partialV De re p ∧
        dv p ∈ Icc (B⁻¹ * (X p.1 + Y p.2)) (B * (X p.1 + Y p.2)) ∧
        γ p ≤ B * |p.1| ^ (-(2 : ℝ)) ∧
        |Real.log (γe p / γ p)| ≤ M3 * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ M4 * ε * ell p.1) →
      (∀ u ∈ Icc uIn (uEps ε),
        g u ∈ Icc (B⁻¹ * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))))
          (B * |u| ^ (-(c ^ 2 * (d ^ 2 + 1)))) ∧
        partialV D r (u, vc u) ∈ Icc (1 / 4 : ℝ) 1 ∧
        |r (u, vc u) - |u| / 2| ≤ B * (|u| ^ (3 : ℕ) + X u) ∧
        |re (u, vc u) - r (u, vc u)| ≤ B * ε * |u| ^ (3 : ℕ) ∧
        |Real.log (ge u / g u)| ≤ B * ε * ell u ∧
        |Real.log (partialV De re (u, vc u)) - Real.log (partialV D r (u, vc u))| ≤
          B * ε * ell u) →
      (∀ p ∈ T, |J p| + |Q p| ≤ B * |p.1| ^ (2 - α)) →
      (∀ p ∈ T,
        |Je p - J p| ≤ CJ * ε * |p.1| ^ κ ∧
        |Real.log (Fe p / F p)| ≤ CJ * ε * |p.1| ^ κ) →
      let k := c ^ 2 * (d ^ 2 + 2)
      let ke := d ^ 2 * (d ^ 2 + 2)
      let L := fun v : ℝ => ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|)
      let w := fun s v : ℝ => q s * |s| ^ k / F (s, v)
      let we := fun s v : ℝ => qe s * |s| ^ ke / Fe (s, v)
      let x := fun p : ℝ × ℝ => |uc p.2| ^ (-k) * (∫ s in p.1..uc p.2, w s p.2)
      let xe := fun p : ℝ × ℝ => |uc p.2| ^ (-ke) * (∫ s in p.1..uc p.2, we s p.2)
      (∀ p ∈ T,
        Real.log (dve p) - Real.log (dv p) =
          Real.log (RrChainC.firstStripIndex c ε / (n : ℝ)) + L p.2 +
          (Real.log (partialV De re p) - Real.log (partialV D r p))) →
      (∀ p ∈ T,
        let b := uc p.2
        Real.log (partialV De re p) = Real.log (partialV De re (b, p.2)) +
          (∫ s in p.1..b, (|Λ| / 2) * γe (s, p.2) * (re (s, p.2) - |s| / 2)) +
          Real.log (1 + xe p) ∧
        Real.log (partialV D r p) = Real.log (partialV D r (b, p.2)) +
          (∫ s in p.1..b, (|Λ| / 2) * γ (s, p.2) * (r (s, p.2) - |s| / 2)) +
          Real.log (1 + x p)) →
      let rho := fun p : ℝ × ℝ =>
        if p.1 < uc p.2 then
          Real.log ((∫ s in p.1..uc p.2, we s p.2) / (∫ s in p.1..uc p.2, w s p.2)) +
            (d ^ 2 - c ^ 2) * Real.log (NCData.curveCoeffEps c Λ ε)
        else Real.log (qe (uc p.2) / q (uc p.2)) + L p.2
      ∀ p ∈ T,
        let δm' := Real.log (dve p) - Real.log (dv p)
        let V := b0Vchart n p.2
        xe p = x p * Real.exp (-L p.2 + rho p) ∧
        |rho p| ≤ C * ε * ell p.1 ∧
        L p.2 + Real.log ((1 + xe p) / (1 + x p)) =
          rho p + Real.log ((x p + Real.exp (L p.2 - rho p)) / (1 + x p)) ∧
        |δm'| ≤ C * ε * ell p.1 ∧
        C * ε * ell p.1 ≤ C * θ⁻¹ * ε * |p.1| ^ (-θ) ∧
        |dve p - dv p| ≤ C * ε *
          (|V| ^ (2 * (n : ℝ) - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)) ∧
        |NCData.differenceV (EpsChainB.firstStripV n c Λ uIn ε) n ε
          (fun z => re (z.1, b0vOfV n z.2)) rb (toUV n p)| ≤
            C * ε * (|V| ^ (2 * (n : ℝ) - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η))

end CriticalCollapse.Skel
