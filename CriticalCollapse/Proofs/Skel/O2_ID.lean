module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.O2Chain.IntegratingFactor
public import CriticalCollapse.Proofs.O2Chain.MatchingPrefactor

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0 B0x287 Elem Geom NCData Rrx294 O2Chain

set_option autoImplicit false

/-- The two exact characteristic representations relative to the perturbed matching curve. -/
def O2_ID : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    ∃ η₀ > 0, η₀ ≤ (2 - alphaC c) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let cε := cEps c ε
      let m := RrChainC.firstStripIndex c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let DB := b0D uIn
      let vc := vCurve cε Λ
      let uc := uCurve cε Λ
      let kε := cε^2 * (cε^2 + 2)
      let kb := c^2 * (cε^2 + 2)
      let K := curveCoeffEps c Λ ε
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 2 Λ D Ωε rε φε →
      ∀ S' : Set (ℝ × ℝ),
        IsBPast S S' →
        (∀ u ∈ Icc uIn (uEps ε), (u, vc u) ∈ S') →
        (∀ p ∈ S', 0 < partialV D rε p ∧ 0 < partialV DB r p) →
      ∀ p ∈ S',
        let u := p.1
        let v := p.2
        let b := uc v
        let L := ε * (2 - ε) * c^2 * Real.log (1 / |v|)
        let δm := Real.log (partialV D rε p) - Real.log (partialV DB r p)
        let δm' := Real.log (chartVPartial m (cε^2) D rε p) -
          Real.log (chartVPartial (n : ℝ) (c^2) DB r p)
        let γC := fun (D' : Set (ℝ × ℝ)) O R s =>
          Model2.renormLapse D' O R (s, vc s)
        let q := fun D' O R s => (|Λ| / 4) * |s| * γC D' O R s
        let E := fun D' O R Φ d (s : ℝ) =>
          Real.exp (printedJ D' O R Φ d cε Λ s v - ∫ t in s..b, q D' O R t)
        let integral := fun D' O R Φ d =>
          ∫ s in u..b, q D' O R s * |s|^(d^2 * (cε^2 + 2)) / E D' O R Φ d s
        let x := fun D' O R Φ d => |b|^(-(d^2 * (cε^2 + 2))) * integral D' O R Φ d
        let A := (4 : ℝ)^(2 * cε^2 - 1 / 2) * (4 / |Λ|)
        let B := (4 : ℝ)^(-2 * cε^2 - 1 / 2) * |Λ|
        0 ≤ L ∧ δm' = Real.log (m / (n : ℝ)) + L + δm ∧
        kb = (cε^2 + alphaC cε) / (1 - ε)^2 ∧
        |b|^kε = A * |v|^(cε^2) ∧
        |b|^kb = A^(1 / (1 - ε)^2) * |v|^(c^2) ∧
        |b|^(-kε) = B * |v|^(-cε^2) ∧
        |b|^(-kb) = B^(1 / (1 - ε)^2) * |v|^(-c^2) ∧
        |Real.log (K^(cε^2 - c^2))| ≤ C * ε ∧
        (u < b →
          let ratio := K^(cε^2 - c^2) * (integral D Ωε rε φε cε / integral DB Ω r φ c)
          x D Ωε rε φε cε / x DB Ω r φ c = Real.exp (-L + Real.log ratio)) ∧
        ∀ (D' : Set (ℝ × ℝ)) (O R Φ : ℝ × ℝ → ℝ) (d : ℝ),
          (D' = D ∧ O = Ωε ∧ R = rε ∧ Φ = φε ∧ d = cε) ∨
          (D' = DB ∧ O = Ω ∧ R = r ∧ Φ = φ ∧ d = c) →
          let k := d^2 * (cε^2 + 2)
          let γ := Model2.renormLapse D' O R
          let ξ := fun z : ℝ × ℝ => γ z / γC D' O R z.1
          let y := fun s => (ξ (s, v))⁻¹
          let f := fun s => k / |s| - printedIPrime D' O R Φ d cε Λ (s, v) + q D' O R s
          let P := fun s => ∫ t in b..s, f t
          let Y := fun s => y s * Real.exp (-P s)
          ξ (b, v) = 1 ∧
          HasDerivWithinAt (fun s : ℝ => ξ (s, v))
            (ξ (u, v) * (-k / |u| + q D' O R u * (ξ (u, v) - 1) +
              printedIPrime D' O R Φ d cε Λ (u, v))) (Icc u b) u ∧
          (∀ s ∈ Icc u b,
            HasDerivWithinAt y (f s * y s - q D' O R s) (Icc u b) s ∧
            HasDerivWithinAt Y (-(q D' O R s) * Real.exp (-P s)) (Icc u b) s) ∧
          (γ p)⁻¹ =
            (|b| / |u|)^k * E D' O R Φ d u / γC D' O R u +
            (∫ s in u..b, q D' O R s * (|s| / |u|)^k *
              (E D' O R Φ d u / E D' O R Φ d s)) / γC D' O R u ∧
          (∫ s in u..b, q D' O R s * ξ (s, v)) = Real.log (1 + x D' O R Φ d) ∧
          Real.log (partialV D' R p) = Real.log (partialV D' R (b, v)) +
            (∫ s in u..b, (|Λ| / 2) * γ (s, v) * (R (s, v) - |s| / 2)) +
            Real.log (1 + x D' O R Φ d)

end CriticalCollapse.Skel
