module

public import CriticalCollapse.Proofs.CtxSmall3.Step0
public import CriticalCollapse.Proofs.SmallSet2.CtxRepr

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4 SmallSet2 CtxSmall2

/-- Graph node CTX-L1: the first
derivatives of the actual averaged radius R are bounded by the second
derivatives of r. This uses only within-triangle differentiability. -/
theorem ctxL1_avgRadius_first {t₀ δ k : ℝ} (hδ : 0 < δ)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (deltaJ t₀ δ))
    (hb : ∀ j₁ j₂ : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j₂ r) p| ≤ k) :
    ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j (loc4R t₀ δ r) p| ≤ k := by
  let E := deltaJ t₀ δ
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_deltaJ t₀ hδ
  have hder : ContDiffOn ℝ 1 (partialU E r) E := by
    rw [partialU_eq_dirD]
    exact contDiffOn_dirD hE hr
  intro j p hp
  rw [loc4R_eq_avgI]
  cases j
  · change |partialV E (avgI 0 (partialU E r)) p| ≤ k
    rw [partialV_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
      (rhoStar_deltaJ t₀ δ) hE 0 hder hp]
    exact abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 (fun q hq => hb false true q hq) hp
  · change |partialU E (avgI 0 (partialU E r)) p| ≤ k
    rw [partialU_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
      (rhoStar_deltaJ t₀ δ) hE 0 hder hp]
    exact abs_avgI_le (rhoStar_deltaJ t₀ δ) 1 (fun q hq => hb true true q hq) hp

/-- Graph node CTX-L1: the radial average R
inherits the first-radius sup bound, also at the centre. -/
theorem ctxL1_avgRadius_value {t₀ δ k : ℝ}
    {r : ℝ × ℝ → ℝ}
    (hb : ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) r p| ≤ k) :
    ∀ p ∈ deltaJ t₀ δ, |loc4R t₀ δ r p| ≤ k := by
  intro p hp
  rw [loc4R_eq_avgI]
  exact abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hb hp

/-- Graph node CTX-L1: on width at most one,
the centre condition `r=ρR` and the averaged-radius bound give `|r|≤k`. -/
theorem ctxL1_radius_value {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ p ∈ deltaJ t₀ δ, |X.1 p| ≤ k := by
  have hr1 := hκ.2.2.2.2.1
  have hRv := ctxL1_avgRadius_value (fun p hp => by
    have h := hr1 true p hp
    change |partialU (deltaJ t₀ δ) X.1 p| ≤ k at h
    exact h)
  have hfac := (ctxRepr_radiusFactor hδ hX).2.1
  intro p hp
  have hρ : 0 ≤ p.1 ∧ p.1 ≤ 1 := ⟨hp.1,by linarith [hp.2.1]⟩
  rw [hfac hp,abs_mul,abs_of_nonneg hρ.1]
  have hh := mul_le_mul_of_nonneg_left (hRv p hp) hρ.1
  have hk : 0 ≤ k := by linarith [hκ.1]
  have hh2 := mul_le_mul_of_nonneg_right hρ.2 hk
  nlinarith

/-- Graph node CTX-L1: the actual scalar source
N=Q(-R_ρ φ_ρ+R_t φ_t) has the stated pointwise bound 2k³ under the
source κ lower-order bound. The averaged-radius derivatives are supplied
by `ctxL1_avgRadius_first`, not taken as a new assumption. -/
theorem ctxL1_scalarSource_sup {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ p ∈ deltaJ t₀ δ, |scalarSource t₀ δ X p| ≤ 2*k^3 := by
  rcases hκ with ⟨hk,_hΛ,_hω0,_hexp,_hr1,hr2,_hω1,hφ1,hQ0,_hQ1⟩
  have hk0 : 0 ≤ k := by linarith
  have hR1 := ctxL1_avgRadius_first hδ (hX.1.of_le (by norm_num)) hr2
  intro p hp
  have hru := hR1 true p hp
  have hrv := hR1 false p hp
  have hφu := hφ1 true p hp
  have hφv := hφ1 false p hp
  have hQ := hQ0 p hp
  change |partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p| ≤ k at hru
  change |partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p| ≤ k at hrv
  change |partialU (deltaJ t₀ δ) X.2.2 p| ≤ k at hφu
  change |partialV (deltaJ t₀ δ) X.2.2 p| ≤ k at hφv
  change |(loc4R t₀ δ X.1 p)⁻¹ *
    (-partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p *
      partialU (deltaJ t₀ δ) X.2.2 p +
      partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p *
      partialV (deltaJ t₀ δ) X.2.2 p)| ≤ _
  rw [abs_mul]
  have hterm : |(-partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p) *
      partialU (deltaJ t₀ δ) X.2.2 p +
      partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p *
      partialV (deltaJ t₀ δ) X.2.2 p| ≤ 2*k^2 := by
    have hu := mul_le_mul hru hφu (abs_nonneg _) hk0
    have hv := mul_le_mul hrv hφv (abs_nonneg _) hk0
    have htri := abs_add_le
      (-partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p *
        partialU (deltaJ t₀ δ) X.2.2 p)
      (partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p *
        partialV (deltaJ t₀ δ) X.2.2 p)
    rw [abs_mul, abs_mul, abs_neg] at htri
    nlinarith
  have hm := mul_le_mul hQ hterm (abs_nonneg _) hk0
  nlinarith

/-- Graph node CTX-L1: the actual lapse source
H_ω=φ_t²−φ_ρ²+2|Λ|e^ω has the source pointwise bound 4k².
The exponential is controlled by the κ entry `e^{|ω|}`. -/
theorem ctxL1_lapseSource_sup {Λ t₀ δ k : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ p ∈ deltaJ t₀ δ, |lapseSource Λ t₀ δ X p| ≤ 4*k^2 := by
  rcases hκ with ⟨hk,hΛ,_hω0,hexp,_hr1,_hr2,_hω1,hφ1,_hQ0,_hQ1⟩
  intro p hp
  have hu := hφ1 true p hp
  have hv := hφ1 false p hp
  change |partialU (deltaJ t₀ δ) X.2.2 p| ≤ k at hu
  change |partialV (deltaJ t₀ δ) X.2.2 p| ≤ k at hv
  have he : Real.exp (X.2.1 p) ≤ k := by
    have h := hexp p hp
    simp only [Real.log_exp] at h
    exact (Real.exp_le_exp.mpr (le_abs_self _)).trans h
  have hΛe : 2 * |Λ| * Real.exp (X.2.1 p) ≤ 2*k^2 := by
    have hh := mul_le_mul hΛ he (Real.exp_nonneg _) (by linarith)
    nlinarith
  have hu2 : (partialU (deltaJ t₀ δ) X.2.2 p)^2 ≤ k^2 := by
    have hh : 0 ≤ (k - |partialU (deltaJ t₀ δ) X.2.2 p|) *
        (k + |partialU (deltaJ t₀ δ) X.2.2 p|) :=
      mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    nlinarith [sq_abs (partialU (deltaJ t₀ δ) X.2.2 p)]
  have hv2 : (partialV (deltaJ t₀ δ) X.2.2 p)^2 ≤ k^2 := by
    have hh : 0 ≤ (k - |partialV (deltaJ t₀ δ) X.2.2 p|) *
        (k + |partialV (deltaJ t₀ δ) X.2.2 p|) :=
      mul_nonneg (sub_nonneg.mpr hv) (by positivity)
    nlinarith [sq_abs (partialV (deltaJ t₀ δ) X.2.2 p)]
  change |(partialV (deltaJ t₀ δ) X.2.2 p)^2 -
    (partialU (deltaJ t₀ δ) X.2.2 p)^2 +
    2 * |Λ| * Real.exp (X.2.1 p)| ≤ _
  have htri := abs_add_le
    ((partialV (deltaJ t₀ δ) X.2.2 p)^2 -
      (partialU (deltaJ t₀ δ) X.2.2 p)^2)
    (2 * |Λ| * Real.exp (X.2.1 p))
  have hsub := abs_sub_le
    ((partialV (deltaJ t₀ δ) X.2.2 p)^2)
    0
    ((partialU (deltaJ t₀ δ) X.2.2 p)^2)
  have hU0 : 0 ≤ (partialU (deltaJ t₀ δ) X.2.2 p)^2 := sq_nonneg _
  have hV0 : 0 ≤ (partialV (deltaJ t₀ δ) X.2.2 p)^2 := sq_nonneg _
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hU0,
    abs_of_nonneg hV0] at hsub
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg _),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_abs] at htri
  nlinarith [sq_nonneg (partialU (deltaJ t₀ δ) X.2.2 p),
    sq_nonneg (partialV (deltaJ t₀ δ) X.2.2 p)]

/-- Graph node CTX-L1: the actual radius
source H_r=2|Λ|e^ωr has the pointwise bound 2k³ on a width at most one.
The r bound follows from its centre condition and the averaged radius. -/
theorem ctxL1_radiusSource_sup {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ p ∈ deltaJ t₀ δ, |radiusSource Λ X p| ≤ 2*k^3 := by
  have hrval := ctxL1_radius_value hδ hδ1 hX hκ
  rcases hκ with ⟨hk,hΛ,_hω0,hexp,_hr1,_hr2,_hω1,_hφ1,_hQ0,_hQ1⟩
  intro p hp
  have hrp := hrval p hp
  have he : Real.exp (X.2.1 p) ≤ k := by
    have h := hexp p hp
    simp only [Real.log_exp] at h
    exact (Real.exp_le_exp.mpr (le_abs_self _)).trans h
  change |2 * |Λ| * Real.exp (X.2.1 p) * X.1 p| ≤ _
  simp only [abs_mul,abs_abs,abs_of_pos (Real.exp_pos _),
    show |(2:ℝ)| = 2 by norm_num]
  have hfirst := mul_le_mul hΛ he (Real.exp_nonneg _) (by linarith : 0 ≤ k)
  have hsecond := mul_le_mul hfirst hrp (abs_nonneg _) (by positivity : 0 ≤ k*k)
  nlinarith

end CriticalCollapse.CtxSmall3
