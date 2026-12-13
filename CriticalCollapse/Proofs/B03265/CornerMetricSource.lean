module

public import CriticalCollapse.Proofs.GtCore148.LapseFirst
public import CriticalCollapse.Proofs.CtxHol.System
public import CriticalCollapse.Proofs.B03265.CornerWave

@[expose] public section
namespace CriticalCollapse.B03265
open Set DoubleNull CtxHol

/-- Graph node BNC09-03, metric wave source:
the actual log-lapse source is C¹ on the closed solution domain,
using only the source C² scalar and lapse regularity. -/
theorem bnc0903_omegaSource_regular {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) :
    ContDiffOn ℝ 1 (omegaForcing Λ D Ω2 φ) D := by
  have hφ := hX.2.2.2.2.1
  exact ((contDiffOn_partialU (n := 1) hφ hX.2.1).mul
    (contDiffOn_partialV (n := 1) hφ hX.2.1)).neg.add
      (contDiffOn_const.mul (hX.2.2.1.of_le (by norm_num)))

/-- Graph node BNC09-03, differentiated metric source: both source derivatives involve only second scalar jets,
first logarithmic-lapse jets, and the lapse value. -/
theorem bnc0903_omegaSource_derivatives {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (omegaForcing Λ D Ω2 φ) p =
      -(partialU D (partialU D φ) p*partialV D φ p+
        partialU D φ p*partialU D (partialV D φ) p)+
        Λ/2*Ω2 p*partialU D (fun q => Real.log (Ω2 q)) p ∧
    partialV D (omegaForcing Λ D Ω2 φ) p =
      -(partialV D (partialU D φ) p*partialV D φ p+
        partialU D φ p*partialV D (partialV D φ) p)+
        Λ/2*Ω2 p*partialV D (fun q => Real.log (Ω2 q)) p := by
  have hφ2 := hX.2.2.2.2.1
  have dU := differentiableWithinAt_partialU hφ2 hX.2.1 hp
  have dV := differentiableWithinAt_partialV hφ2 hX.2.1 hp
  have dΩ := hX.2.2.1.differentiableOn (by norm_num) p hp
  have hd := (dU.hasFDerivWithinAt.mul dV.hasFDerivWithinAt).neg.add
    (dΩ.hasFDerivWithinAt.const_mul (Λ/2))
  have hu := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
    (hd.fderivWithin (hX.2.1 p hp))
  have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
    (hd.fderivWithin (hX.2.1 p hp))
  change partialU D (omegaForcing Λ D Ω2 φ) p =
    -(partialU D φ p*partialU D (partialV D φ) p+
      partialV D φ p*partialU D (partialU D φ) p)+Λ/2*partialU D Ω2 p at hu
  change partialV D (omegaForcing Λ D Ω2 φ) p =
    -(partialU D φ p*partialV D (partialV D φ) p+
      partialV D φ p*partialV D (partialU D φ) p)+Λ/2*partialV D Ω2 p at hv
  rw [(GtCore148.gt22_lapse_derivatives hX hp).1] at hu
  rw [(GtCore148.gt22_lapse_derivatives hX hp).2] at hv
  constructor <;> linarith

/-- Graph node BNC09-03, metric source bound:
second scalar bound T and first scalar/lapse bounds F,W give the
uniform first-source bound 2FT+(L/2)OW. -/
theorem bnc0903_omegaSource_gradient_bound {Λ L O W F T : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hL : 0 ≤ L) (hO : 0 ≤ O) (_hW : 0 ≤ W) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hΛ : |Λ| ≤ L) (hΩ : |Ω2 p| ≤ O)
    (hwU : |partialU D (fun q => Real.log (Ω2 q)) p| ≤ W)
    (hwV : |partialV D (fun q => Real.log (Ω2 q)) p| ≤ W)
    (hfU : |partialU D φ p| ≤ F) (hfV : |partialV D φ p| ≤ F)
    (hfUU : |partialU D (partialU D φ) p| ≤ T)
    (hfUV : |partialU D (partialV D φ) p| ≤ T)
    (hfVU : |partialV D (partialU D φ) p| ≤ T)
    (hfVV : |partialV D (partialV D φ) p| ≤ T) :
    |partialU D (omegaForcing Λ D Ω2 φ) p| ≤ 2*F*T+L/2*O*W ∧
      |partialV D (omegaForcing Λ D Ω2 φ) p| ≤ 2*F*T+L/2*O*W := by
  have he := bnc0903_omegaSource_derivatives hX hp
  have halg (a b c d w : ℝ) (ha : |a| ≤ T) (hb : |b| ≤ F)
      (hc : |c| ≤ F) (hd : |d| ≤ T) (hw : |w| ≤ W) :
      |-(a*b+c*d)+Λ/2*Ω2 p*w| ≤ 2*F*T+L/2*O*W := by
    calc
      _ ≤ |a| * |b|+|c| * |d|+|Λ|/2*|Ω2 p| *|w| := by
        have h1 := abs_add_le (-(a*b+c*d)) (Λ/2*Ω2 p*w)
        have h2 := abs_add_le (a*b) (c*d)
        simp only [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1 h2
        linarith only [h1,h2]
      _ ≤ T*F+F*T+L/2*O*W := by gcongr
      _ = _ := by ring
  constructor
  · rw [he.1]
    exact halg _ _ _ _ _ hfUU hfV hfU hfUV hwU
  · rw [he.2]
    have hh := halg (partialV D (partialV D φ) p) (partialU D φ p)
      (partialV D φ p) (partialV D (partialU D φ) p)
      (partialV D (fun q => Real.log (Ω2 q)) p) hfVV hfU hfV hfVU hwV
    convert hh using 1
    ring

end CriticalCollapse.B03265
