module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeRhoSecond
public import CriticalCollapse.Proofs.CtxSmall2.GaugeQuotient

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4

/-- Graph node CTX-PERS#step0: changing from null
coordinates to `(ρ,t)` multiplies a uniform first partial bound by at most two. -/
theorem ctxPersStep0_rhoT_first_bound {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {B : ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : DifferentiableOn ℝ f D)
    (hb : ∀ b : Bool, ∀ p ∈ D, |pd D b f p| ≤ B) :
    ∀ b : Bool, ∀ q ∈ rhoTDomain D,
      |pd (rhoTDomain D) b (pullbackRhoT f) q| ≤ 2*B := by
  intro b q hq
  have hu : |partialU D f (rhoTInv q)| ≤ B := hb true _ hq
  have hv : |partialV D f (rhoTInv q)| ≤ B := hb false _ hq
  cases b
  · change |partialV (rhoTDomain D) (pullbackRhoT f) q| ≤ _
    rw [partialV_pullbackRhoT (uniqueDiffOn_rhoTDomain hD q hq) (hf _ hq)]
    exact (abs_add_le _ _).trans (by linarith)
  · change |partialU (rhoTDomain D) (pullbackRhoT f) q| ≤ _
    rw [partialU_pullbackRhoT (uniqueDiffOn_rhoTDomain hD q hq) (hf _ hq)]
    exact (abs_sub _ _).trans (by linarith)

/-- Graph node CTX-PERS#step0: all four ordered
second partials in `(ρ,t)` are bounded by four times the null-coordinate bound.
The mixed derivative is computed within the closed domain. -/
theorem ctxPersStep0_rhoT_second_bound {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {B : ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 2 f D)
    (hb : ∀ b₁ b₂ : Bool, ∀ p ∈ D, |pd D b₁ (pd D b₂ f) p| ≤ B) :
    ∀ b₁ b₂ : Bool, ∀ q ∈ rhoTDomain D,
      |pd (rhoTDomain D) b₁ (pd (rhoTDomain D) b₂ (pullbackRhoT f)) q| ≤ 4*B := by
  intro b₁ b₂ q hq
  have hE := uniqueDiffOn_rhoTDomain hD
  have hp : rhoTInv q ∈ D := hq
  have hUU : |partialU D (partialU D f) (rhoTInv q)| ≤ B := hb true true _ hp
  have hUV : |partialU D (partialV D f) (rhoTInv q)| ≤ B := hb true false _ hp
  have hVU : |partialV D (partialU D f) (rhoTInv q)| ≤ B := hb false true _ hp
  have hVV : |partialV D (partialV D f) (rhoTInv q)| ≤ B := hb false false _ hp
  have hdU := DoubleNull.differentiableWithinAt_partialU hf hD hp
  have hdV := DoubleNull.differentiableWithinAt_partialV hf hD hp
  have hdf := hf.differentiableOn (by norm_num)
  cases b₁ <;> cases b₂
  · change |partialV (rhoTDomain D) (partialV (rhoTDomain D) (pullbackRhoT f)) q| ≤ _
    rw [partialV_partialV_pullbackRhoT hD hf hq]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hUU,abs_le.mp hUV, abs_le.mp hVU,abs_le.mp hVV])
  · change |partialV (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT f)) q| ≤ _
    have hdg : DifferentiableWithinAt ℝ (fun p => partialV D f p - partialU D f p) D (rhoTInv q) := hdV.sub hdU
    rw [DoubleNull.partialV_congr (eqOn_partialU_pullbackRhoT hD hdf) hq,
      partialV_pullbackRhoT (hE q hq) hdg,
      DoubleNull.partialU_sub (hD _ hp) hdV hdU,
      DoubleNull.partialV_sub (hD _ hp) hdV hdU]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hUU,abs_le.mp hUV, abs_le.mp hVU,abs_le.mp hVV])
  · change |partialU (rhoTDomain D) (partialV (rhoTDomain D) (pullbackRhoT f)) q| ≤ _
    have hdg : DifferentiableWithinAt ℝ (fun p => partialU D f p + partialV D f p) D (rhoTInv q) := hdU.add hdV
    rw [DoubleNull.partialU_congr (eqOn_partialV_pullbackRhoT hD hdf) hq,
      partialU_pullbackRhoT (hE q hq) hdg,
      DoubleNull.partialV_add (hD _ hp) hdU hdV,
      DoubleNull.partialU_add (hD _ hp) hdU hdV]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hUU,abs_le.mp hUV, abs_le.mp hVU,abs_le.mp hVV])
  · change |partialU (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT f)) q| ≤ _
    rw [partialU_partialU_pullbackRhoT hD hf hq]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hUU,abs_le.mp hUV, abs_le.mp hVU,abs_le.mp hVV])

end CriticalCollapse.CtxSmall3
