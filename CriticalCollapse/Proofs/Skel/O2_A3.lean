module

public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0 B0x287 Elem Geom O2Chain
set_option autoImplicit false

/-- The reciprocal-lapse difference and its logarithmic bootstrap improvement. -/
def O2_A3 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ B : ℝ, 0 < B →
    let c := b0c n
    let α := alphaC c
    ∀ K : ℝ, 0 ≤ K →
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∃ C > 0,
    ∀ M1 M2 M3 M4 : ℝ, 0 ≤ M1 → 0 ≤ M2 → 0 ≤ M3 → 0 ≤ M4 →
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
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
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
        dv p ≤ B * (X p.1 + Y p.2) ∧ γ p ≤ B * |p.1| ^ (-(2 : ℝ)) ∧
        Ω p ≤ B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) ∧
        |partialU D φ p| ≤ B / |p.1| ∧
        |chartVPartial n (c ^ 2) D φ p| ≤
          B * (|b0Vchart n p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2 : ℝ)) +
            |p.1| ^ (c ^ 2 + 1))) →
      (∀ u ∈ Icc uIn (uEps ε),
        |re (u, vc u) - r (u, vc u)| ≤ B * ε * |u| ^ (3 : ℕ) ∧
        |r (u, vc u) - |u| / 2| ≤ B * (|u| ^ (3 : ℕ) + X u) ∧
        g u ≤ B * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))) ∧
        |Real.log (ge u / g u)| ≤ B * ε * ell u) →
      let Bbg := fun u : ℝ =>
        partialV D (fun p => Real.log (γ p)) (u, vc u) - c ^ 2 / |vc u|
      let δℓ := fun p : ℝ × ℝ =>
        Real.log (γe p) - (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ p))
      (∀ u ∈ Icc uIn (uEps ε),
        |Bbg u| ≤ B * |u| ^ (2 - α) / |vc u| ∧
        B⁻¹ * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))) ≤ g u ∧
        partialV D r (u, vc u) ∈ Icc (1 / 4 : ℝ) 1 ∧
        |partialV De δℓ (u, vc u)| ≤ B * ε * |u| ^ (2 - α - K * θ) / |vc u|) →
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      (∀ p ∈ T,
        EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb (toUV n p) ≤
          M1 * ε ^ 2 * |p.1| ^ (α + c ^ 2 - 1 - 2 * η) ∧
        EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb (toUV n p) ≤
          M2 * ε ^ 2 * |p.1| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * η) ∧
        |Real.log (γe p / γ p)| ≤ M3 * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ M4 * ε * ell p.1) →
      (∀ p ∈ T, |J p| + |Q p| ≤ B * |p.1| ^ (2 - α)) →
      let k := c ^ 2 * (d ^ 2 + 2)
      let ke := d ^ 2 * (d ^ 2 + 2)
      (∀ p ∈ T,
        let b := uc p.2
        (γe p)⁻¹ = (|b| / |p.1|) ^ ke * Fe p / ge p.1 +
          (∫ s in p.1..b, qe s * (|s| / |p.1|) ^ ke * (Fe p / Fe (s, p.2))) / ge p.1 ∧
        (γ p)⁻¹ = (|b| / |p.1|) ^ k * F p / g p.1 +
          (∫ s in p.1..b, q s * (|s| / |p.1|) ^ k * (F p / F (s, p.2))) / g p.1) →
      ∀ p ∈ T,
        |(γe p)⁻¹ - (γ p)⁻¹| ≤ C * ε *
          (|p.2 / p.1| ^ (c ^ 2 - η) + |p.1| ^ (2 - η)) ∧
        |Real.log (γe p / γ p)| ≤ C * ε * ell p.1 ∧
        (2 - d ^ 2 * (d ^ 2 + 1) + ke) / (2 - c ^ 2 * (d ^ 2 + 1) + k) - 1 =
          -ε * (2 - ε) * c ^ 2 / (c ^ 2 + 2)

end CriticalCollapse.Skel
