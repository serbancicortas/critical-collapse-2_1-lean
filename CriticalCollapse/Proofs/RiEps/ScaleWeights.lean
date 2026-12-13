module

public import CriticalCollapse.Proofs.Ri211.Region

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Ri211

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4, X-max): the radius-weighted
power loss is uniformly bounded on the actual enlarged background region.
This is obtained from the landed geometric Region I weight, without an
extra assumption bounding a power of X. -/
theorem regionK_radiusScale {s theta K uIn r : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ theta) (ht1 : theta ≤ 1/4)
    (hexp : 0 ≤ 2-s*(s+1)-4*theta) (hK : 0 < K)
    {p : ℝ × ℝ} (hp : p ∈ regionK s K uIn)
    (hU1 : |p.1| ≤ 1) (hr : 0 ≤ r) (hrU : r ≤ |p.1|) :
    r^2*|p.1/p.2|^(s+theta) ≤ K^(-(s+theta)) := by
  have hu : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hs2 : 0 ≤ s+theta := add_nonneg hs ht
  have he : 0 ≤ 2-(s+theta)*(s+theta+1) := by
    have hh : 2*s+1+theta ≤ 4 := by linarith only [hs1,ht1]
    have hm := mul_le_mul_of_nonneg_left hh ht
    nlinarith only [hm,hexp]
  have hp2 : p ∈ regionK (s+theta) K uIn := by
    refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
    have hh : |p.1|^(s+theta+2) ≤ |p.1|^(s+2) :=
      Real.rpow_le_rpow_of_exponent_ge hu hU1 (by linarith only [ht])
    have hm := mul_le_mul_of_nonneg_left hh hK.le
    linarith only [hm,hp.2.2.2]
  have hw := riaEs_region_weight hs2 hK hp2
  have hr2 : r^2 ≤ |p.1|^2 := pow_le_pow_left₀ hr hrU 2
  have hpow := Real.rpow_le_one hu.le hU1 he
  calc
    _ ≤ |p.1|^2*(|p.1|/|p.2|)^(s+theta) := by rw [abs_div]; gcongr
    _ ≤ epsilonK (s+theta) K p.1 := hw
    _ ≤ K^(-(s+theta)) := by
      unfold epsilonK
      have hh := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hK.le (-(s+theta)))
      simpa only [mul_one] using hh

/-- RIEPS-CLOSE §5.4 and RR-63D-C2 §2: the source improved-energy
weight Z is exactly the product weight used by the scalar quotient estimate. -/
theorem improvedZ_identity {U V s theta : ℝ} (hU : 0 < U) (hV : 0 < V) :
    U^(s-1/2+theta)*V^(-s-1/2-theta) =
      U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*(U/V)^(s+theta) := by
  rw [Real.div_rpow hU.le hV.le]
  have hUa : U^(-(1:ℝ)/2)*U^(s+theta) = U^(s-1/2+theta) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hVa : V^(-(1:ℝ)/2)*(V^(s+theta))⁻¹ = V^(-s-1/2-theta) := by
    rw [← Real.rpow_neg hV.le (s+theta),← Real.rpow_add hV]
    congr 1
    ring
  calc
    _ = (U^(-(1:ℝ)/2)*U^(s+theta))*(V^(-(1:ℝ)/2)*(V^(s+theta))⁻¹) := by rw [hUa,hVa]
    _ = _ := by ring

end CriticalCollapse.RiEps
