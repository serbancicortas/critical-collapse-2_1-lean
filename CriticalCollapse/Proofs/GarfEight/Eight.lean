module

public import CriticalCollapse.Proofs.GarfEight.Explicit
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Proofs.GarfEight.Size
public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives
public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact Set

/-- Graph node GARF-EIGHT (GARF-CLOSE Scope L41-L57 and Proof L270-L374):
the eight exact weighted derivative bounds for every real c, together with the
auxiliary u lapse bound, lapse size, parameter scaling, fixed-u cancellation and
third lapse derivative. All spacetime derivatives use the frozen within-domain
operators; V derivatives are within V<0 at fixed u, before curve evaluation.
Parameter-uniform and source constant-one corollaries are exported separately as
`garfEight_uniformBounds`, `garfEight_sourceBounds`, and `garfEight_gammaSize_uniform`. -/
theorem garfEight (c : ℝ) :
    (∀ p ∈ D0, WeightedBounds c |c| (c^2) p) ∧
    (∀ p ∈ D0,
      |partialU D0 (fun q => Real.log (lapse c q)) p| ≤ c^2*|p.1|^(-1:ℝ) ∧
      lapse c p/(scaleRatio p)^(c^2) =
        (((1+rootRatio p)^2/4):ℝ)^(2*c^2) ∧
      (4:ℝ)^(-2*c^2)*(scaleRatio p)^(c^2) ≤ lapse c p ∧
      lapse c p ≤ (scaleRatio p)^(c^2) ∧ 1 ≤ lapse c p ∧
      2*(4:ℝ)^(-2*c^2) ≤ gamma c p/(scaleRatio p)^(c^2) ∧
      gamma c p/(scaleRatio p)^(c^2) ≤ 2 ∧
      logLapse c p+2*c*phi c p = -2*c^2*Real.log (a p*b p) ∧
      logLapse c p+c^2*Real.log (-p.2)+2*c*phi c p = -c^2*Real.log (-p.1) ∧
      |partialV D0 (partialV D0 (partialV D0 (fun q => Real.log (lapse c q)))) p| ≤
        (2*c^2)*|p.2|^(-3:ℝ)) ∧
    (∀ ε : ℝ, ∀ p : ℝ × ℝ,
      radius p = radius p ∧
      phi ((1-ε)*c) p = (1-ε)*phi c p ∧
      lapse ((1-ε)*c) p = (lapse c p)^((1-ε)^2) ∧
      gamma ((1-ε)*c) p = (2:ℝ)^(ε*(2-ε))*(gamma c p)^((1-ε)^2)) ∧
    (∀ n : ℝ, 0 < n → 2*n*c^2 = 2*n-1 →
      ∀ u V : ℝ, u < 0 → V < 0 →
      Real.log (chartLapse c n u V)+2*c*chartPhi c n u V =
        Real.log (2*n)-c^2*Real.log (-u) ∧
      ∀ k : ℕ, 0 < k →
        iteratedDerivWithin k (fun W => Real.log (chartLapse c n u W)) (Iio 0) V +
          2*c*iteratedDerivWithin k (chartPhi c n u) (Iio 0) V = 0) := by
  refine ⟨fun _ hp => garfEight_weightedBounds c hp, ?_, garfEight_parameterScaling c, ?_⟩
  · intro p hp
    obtain ⟨he, hlo, hhi, h1⟩ := garfEight_lapseSize c hp
    obtain ⟨hglo, hghi⟩ := garfEight_gammaSize c hp
    obtain ⟨hc1, hc2⟩ := garfEight_cancellation c hp
    exact ⟨garfEight_lapseU c hp, he, hlo, hhi, h1, hglo, hghi, hc1, hc2,
      garfEight_lapseThird c hp⟩
  · intro n hn hcn u V hu hV
    exact ⟨garfEight_chartCancellation c n hn hcn hu hV,
      fun k hk => garfEight_chartDerivativeCancellation c n hn hcn hu hV k hk⟩

end CriticalCollapse.GarfEight
