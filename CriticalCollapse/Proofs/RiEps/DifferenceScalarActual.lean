module

public import CriticalCollapse.Proofs.RiEps.DifferenceSourceBounds
public import CriticalCollapse.Proofs.RiEps.DifferenceWeighted

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2, D-uu): the actual scalar
second-u difference has the explicit epsilon/theta U^-2 X^(1/2+theta)
weight. The forcing and commutation are derived from both primitive
wave equations. The eight numerical source products are proved from
the stated jet rows, retaining the background radius gain. This is a
component awaiting full named source instantiation and node assembly. -/
theorem scalarDifference_secondU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r rE phi phiE : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
      ContDiffOn ℝ 2 r D → ContDiffOn ℝ 2 rE D →
      ContDiffOn ℝ 3 phi D → ContDiffOn ℝ 3 phiE D →
      (∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
        partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0) →
      (∀ q ∈ D, 2*rE q*partialU D (partialV D phiE) q+
        partialU D rE q*partialV D phiE q+partialV D rE q*partialU D phiE q = 0) →
      ∀ {u v U X eps theta : ℝ}, u ≤ v → 0 < U → U ≤ 1 → 1 ≤ X →
      0 < eps → 0 < theta → theta ≤ 1 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) → rE (u,u) = 0 →
      let dr := radiusDifference r rE
      let ps := fun q => (1-eps)*phi q
      let dp := scalarDifference phi phiE eps
      (∀ t ∈ Icc u v,
        1/4 ≤ partialV D rE (u,t) ∧ 0 ≤ r (u,t) ∧ r (u,t) ≤ U ∧
        ∃ A : ℝ, 0 ≤ A ∧ r (u,t)*U*A ≤ B ∧
          |dr (u,t)| ≤ B*eps*(r (u,t))^2*U ∧
          |partialU D dr (u,t)| ≤ B*eps*r (u,t)*U ∧
          |partialV D dr (u,t)| ≤ B*eps*(r (u,t))^2*A*X^theta ∧
          |partialU D (partialU D dr) (u,t)| ≤ B*(eps/theta)*U ∧
          |partialU D (partialV D dr) (u,t)| ≤ B*(eps/theta)*r (u,t)*A*X^theta ∧
          |partialU D rE (u,t)| ≤ B ∧
          |partialU D (partialU D rE) (u,t)| ≤ B*U ∧
          |partialU D (partialV D rE) (u,t)| ≤ B*r (u,t)*A ∧
          |partialU D ps (u,t)| ≤ B/U ∧
          |partialV D ps (u,t)| ≤ B/U*X^(1/2:ℝ) ∧
          |partialU D (partialV D ps) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
          |partialU D (partialU D ps) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
          r (u,t)*|partialU D (partialU D (partialV D ps)) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
          |partialU D dp (u,t)| ≤ B*eps ∧
          |partialV D dp (u,t)| ≤ B*(eps/theta)*(r (u,t))^2/U*A*X^(1/2:ℝ)*X^theta ∧
          |partialU D (partialV D dp) (u,t)| ≤
            B*(eps/theta)*r (u,t)/U*A*X^(1/2:ℝ)*X^theta) →
      |partialU D (partialU D dp) (u,v)| ≤ C*eps*theta⁻¹/U^2*X^((1/2:ℝ)+theta) := by
  let K := 6*B^2+7*B^3
  let C := 1+4*K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D r rE phi phiE hD hclosure hr hrE hf hfE heq heqE u v U X eps theta
    huv hU hU1 hX heps ht ht1 hsegment hr0 dr ps dp hrows
  have heE : eps ≤ eps/theta := (le_div_iff₀ ht).2
    (by nlinarith only [mul_nonneg heps.le (sub_nonneg.mpr ht1)])
  have hW : 1 ≤ X^(1/2:ℝ) := Real.one_le_rpow hX (by norm_num)
  have hT : 1 ≤ X^theta := Real.one_le_rpow hX ht.le
  have hsource (t : ℝ) (htm : t ∈ Icc u v) :
      |partialU D (scalarDifferenceForcing D r rE phi eps) (u,t)-
        3*partialU D rE (u,t)*partialU D (partialV D dp) (u,t)-
        partialU D (partialU D rE) (u,t)*partialV D dp (u,t)-
        partialU D (partialV D rE) (u,t)*partialU D dp (u,t)| ≤
        K*(eps/theta)/U^2*X^(1/2:ℝ)*X^theta := by
    obtain ⟨_,hr0,hrU,A,hA,hscale,hdr,hdru,hdrv,hdruu,hdruv,hq,hruu,hruv,
      hpu,hpv,hpuv,hpuu,hpuuv,hdu,hdv,hduv⟩ := hrows t htm
    rw [scalarDifferenceForcing_partialU hD hr hrE hf (hsegment t htm)]
    exact scalarDifference_secondU_source_algebra hB hU hU1 hW hT hA heps.le heE
      hr0 hrU hscale hdr hdru hdrv hdruu hdruv hq hruu hruv hpu hpv hpuv hpuu hpuuv hdu hdv hduv
  have hdp : ContDiffOn ℝ 3 dp D := hfE.sub (contDiffOn_const.mul hf)
  have H := scalarWave_secondU_forced_transport hD hclosure hrE hdp
    (fun q hq => scalarDifference_waveEquation hD hr hrE (hf.of_le (by norm_num))
      (hfE.of_le (by norm_num)) heq heqE hq)
    huv hsegment hr0 (fun t ht => (hrows t ht).1) hsource
  calc
    _ ≤ 4*(K*(eps/theta)/U^2*X^(1/2:ℝ)*X^theta) := H
    _ = (4*K)*eps*theta⁻¹/U^2*X^((1/2:ℝ)+theta) := by
      rw [Real.rpow_add (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hX)]
      ring
    _ ≤ C*eps*theta⁻¹/U^2*X^((1/2:ℝ)+theta) := by
      gcongr
      dsimp [C]
      linarith only []

end CriticalCollapse.RiEps
