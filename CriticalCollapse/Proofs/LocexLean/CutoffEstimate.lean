module

public import CriticalCollapse.Proofs.LocexLean.MovingIntegrals
public import CriticalCollapse.Proofs.LocexLean.EnergyCutoff

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Loc4 Loc4b

/-- Nonnegative absorption density in. -/
noncomputable def absorptionDensity (K : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ := partialU K r q/r q*partialU K φ q^2

/-- Nonnegative forcing density in. -/
noncomputable def forcingDensity (K : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ := partialV K r q^2/(r q*partialU K r q)*partialV K φ q^2

/-- Scalar multiplier source in and L.253. -/
noncomputable def multiplierSource (K : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  2*(partialV K r q/r q)*partialV K φ q*partialU K φ q - 2*absorptionDensity K r φ q

/-- Graph node LOCEX-E: the exact energy estimate
on every positive-radius cutoff trapezoid. All integrability and positivity used
in Young absorption are derived from within-domain C¹/C² and r,r_ρ>0. -/
theorem locexE_cutoff_estimate {K : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {u v ε s : ℝ} (hεs : ε < s) (hs : s ≤ (v-u)/2)
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hK : UniqueDiffOn ℝ K) (hcl : K ⊆ closure (interior K))
    (hr : ContDiffOn ℝ 1 r K) (hφ : ContDiffOn ℝ 2 φ K)
    (hrpos : ∀ q ∈ K, 0 < r q) (hrρ : ∀ q ∈ K, 0 < partialU K r q)
    (heq : ∀ p ∈ K, partialU K (partialU K φ) p - partialV K (partialV K φ) p +
      partialU K r p/r p*partialU K φ p = partialV K r p/r p*partialV K φ p) :
    (∫ t in (u+s)..(v-s), energyDensity K φ (s,t)) +
      cutoffBulk (absorptionDensity K r φ) u v ε s +
      (∫ ρ in ε..s, (partialV K φ (ρ,u+ρ)+partialU K φ (ρ,u+ρ))^2) +
      (∫ ρ in ε..s, (partialV K φ (ρ,v-ρ)-partialU K φ (ρ,v-ρ))^2) ≤
      (∫ t in (u+ε)..(v-ε), energyDensity K φ (ε,t)) +
      cutoffBulk (forcingDensity K r φ) u v ε s := by
  have hru : ContinuousOn (partialU K r) K :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hK hr).continuousOn
  have hrv : ContinuousOn (partialV K r) K :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hK hr).continuousOn
  have hφu : ContinuousOn (partialU K φ) K :=
    (contDiffOn_dirD (e := (1,0)) (n := 1) hK hφ).continuousOn
  have hφv : ContinuousOn (partialV K φ) K :=
    (contDiffOn_dirD (e := (0,1)) (n := 1) hK hφ).continuousOn
  have hB : ContinuousOn (absorptionDensity K r φ) K :=
    (hru.div hr.continuousOn (fun q hq => (hrpos q hq).ne')).mul (hφu.pow 2)
  have hF : ContinuousOn (forcingDensity K r φ) K :=
    ((hrv.pow 2).div (hr.continuousOn.mul hru)
      (fun q hq => (mul_pos (hrpos q hq) (hrρ q hq)).ne')).mul (hφv.pow 2)
  have hC : ContinuousOn (multiplierSource K r φ) K :=
    ((continuousOn_const.mul (hrv.div hr.continuousOn
      (fun q hq => (hrpos q hq).ne'))).mul hφv |>.mul hφu).sub (continuousOn_const.mul hB)
  have hle : ∀ q ∈ K, multiplierSource K r φ q+absorptionDensity K r φ q ≤ forcingDensity K r φ q := by
    intro q hq
    have ha := locexE_absorption (rt := partialV K r q) (φρ := partialU K φ q)
      (φt := partialV K φ q) (hrpos q hq) (hrρ q hq)
    unfold multiplierSource absorptionDensity forcingDensity
    linarith
  have hi := locexE_cutoffBulk_mono hεs.le hs hm (hC.add hB) hF hle
  change cutoffBulk (fun q => multiplierSource K r φ q+absorptionDensity K r φ q) u v ε s ≤
    cutoffBulk (forcingDensity K r φ) u v ε s at hi
  rw [locexE_cutoffBulk_add hεs.le hm hC hB] at hi
  have he := locexE_cutoff_scalar_identity hεs hm hK hcl hφ heq
  have hsource : cutoffBulk (multiplierSource K r φ) u v ε s =
      ∫ ρ in ε..s, ∫ t in (u+ρ)..(v-ρ),
        2*(partialV K r (ρ,t)/r (ρ,t))*partialV K φ (ρ,t)*partialU K φ (ρ,t) -
        2*(partialU K r (ρ,t)/r (ρ,t))*partialU K φ (ρ,t)^2 := by
    unfold cutoffBulk multiplierSource absorptionDensity
    simp only [mul_assoc]
  rw [← hsource] at he
  linarith

end CriticalCollapse.LocexLean
