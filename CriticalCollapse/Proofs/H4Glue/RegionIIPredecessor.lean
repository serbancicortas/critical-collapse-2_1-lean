module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData

public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-R4II (arXiv v1 L.1875, H4-CHECK L104–106).
Conditional actual-family export using the complete direct predecessor
P:main-proposition-region-ii, including its shared centre-data solution,
chart identities, A1–A4, all preliminary and pointwise bounds and the closed
C3 solution (hence continuous extensions of its coordinate jets). The predecessor is written directly, with no result
bundle. Its common U and C are chosen before the initial cone and fields.
This is the parent-proposition route; the independent seven-product
re-derivation remains in DomainRadius. No parent proof is asserted. -/
theorem h4R4II_from_full_regionII_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (Λ : ℝ) (hΛ : Λ < 0)
    (hPMainRegionII :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∃ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      let D := regionI c Λ uIn ∪ regionII c Λ uIn
      let R := regionII c Λ uIn
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let α := alphaC c
      let κ := kappaLN n c Λ
      let N : ℝ := n
      let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV D r q
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1, vCurve c Λ q.1)
      let lr : ℝ × ℝ → ℝ := fun q => Real.log (partialV D r q)
      let γB : ℝ × ℝ → ℝ := fun q =>
        ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) +
          |Λ| / (4 * (c ^ 2 + 2)) * |q.1| ^ 2)⁻¹
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
      let VC : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      HasCenterData D (phiCenterLog c) Ω2 r φ ∧
      HasCurveCData c Λ uIn D C Ω2 r φ ∧
      IsDoubleNullSolution 3 Λ P Ω2V rV φV ∧
      (∀ p ∈ R, rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
        Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω2 p) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n c Λ uIn p.1 p.2
        let eU := partialU E ψ
        let eV := partialV E ψ
        -- (A1 II), with delta_1 fixed at L.1654
        (∫ W in VC p.1..p.2, eV (p.1, W) ^ 2) +
            (∫ u' in p.1..uCV p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * eV (u', W) ^ 2) ≤
          |p.1| ^ (2 + (4 * N - 1) / (8 * N ^ 2)) ∧
        -- (A2 II), with delta_2 fixed at L.1677
        (∫ u' in p.1..uCV p.2, |u'| ^ (c ^ 2) * eU (u', p.2) ^ 2) ≤
          |p.1| ^ ((5 * N - 1) / (4 * N ^ 2))) ∧
      (∀ p ∈ R,
        -- (A3 II)
        |γ p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        -- (A4 II)
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) ∧
      (∀ p ∈ R,
        -- `preliminary bounds II`
        C⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        C⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ C * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        C⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        -- `preliminary bounds r II`
        |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
        -- `preliminary bounds du r II`
        |partialU D r p + 1 / 2| ≤ C * |p.1| ^ 2 ∧
        -- `approx formula for gamma in RII`
        |γ p - γB p| ≤ C * (|γB p| * |p.1| ^ (2 - α)) ∧
        |γ p - gammaA c Λ p| ≤ C * (|gammaA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- `du log dv r using xi approx`
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤
          C * (|(|p.1| ^ (1 - α) * ξ p)| * |p.1| ^ (2 - α)) ∧
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `improved A4 II`
        |partialV D r p - dvRA c Λ p| ≤ C * (|dvRA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- L.1645
        |(r p)⁻¹ * partialU D r p - (-p.1 / 2)⁻¹ * (-(1 / 2))| ≤ C * |p.1| ^ (c ^ 2) ∧
        -- L.1648
        |(r p)⁻¹ * partialV D r p - (-p.1 / 2)⁻¹ * dvRA c Λ p| ≤
          C * (|p.1| ^ (1 - α) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))) ∧
      (∀ p ∈ RV,
        -- `C0 estimates II`
        C⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ C * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ C * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ C * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ C * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ C * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          C * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ C * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) ) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) Ω r φ ∧
        ∀ p ∈ regionIIV n c Λ uIn,
          |((partialV (regionIIV n c Λ uIn ∪ coneC0Minus uIn))^[4] r) p| ≤
            C * (|p.1| ^ (4 * c ^ 2 + 5) +
              |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n:ℝ) - 2) *
                |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-(1/2):ℝ) +
              |p.2| ^ ((n:ℝ) - 3)) := by
  obtain ⟨U,hU,C,hC,hfamily⟩ := hPMainRegionII
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn
  obtain ⟨Ω2,r,φ,Ω2V,rV,φV,hdata⟩ := hfamily uIn huIn
  dsimp only at hdata
  have hsol := hdata.2.2.2.1
  have hrows := hdata.2.2.2.2.2.2.2.2
  refine ⟨Ω2V,rV,φV,hsol,?_⟩
  intro p hp
  have h := hrows p hp
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CriticalCollapse.H4Glue
