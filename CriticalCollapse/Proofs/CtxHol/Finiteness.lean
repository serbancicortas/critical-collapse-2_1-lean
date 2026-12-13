module

public import CriticalCollapse.Proofs.CtxHol.Contract
public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass
open scoped ENNReal

/-- Graph node CTX-HOL: each coordinate word
uses precisely its length in classical within-domain differentiability. -/
theorem ctxHol_word_regular {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (j n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + j : ℕ) f D) :
    ∀ d : Fin j → Bool,
      ContDiffOn ℝ n ((List.ofFn d).foldr (fun b g => pd D b g) f) D := by
  induction j generalizing f with
  | zero => intro d; simpa using hf
  | succ j ih =>
    intro d
    rw [GC3.foldr_ofFn_succ]
    apply ih
    apply GC3.pd_contDiffOn hD
    simpa only [Nat.add_assoc] using hf

/-- Graph node CTX-HOL: the top-order sup is
finite on a compact rectangle by classical regularity, before proving its uniform
linear estimate in the edge sup. This lemma only asserts finiteness. -/
theorem ctxHol_derivativeSup_finite {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcpt : IsCompact D) (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D) :
    derivativeSup j D f < ⊤ := by
  have hterm : ∀ d : Fin j → Bool,
      supNorm D ((List.ofFn d).foldr (fun b g => pd D b g) f) < ⊤ := by
    intro d
    have hc := (ctxHol_word_regular hD j 0 (by simpa using hf) d).continuousOn
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hc
    refine lt_of_le_of_lt (supNorm_le_ofReal (C := B) ?_) ENNReal.ofReal_lt_top
    intro p hp
    simpa only [Real.norm_eq_abs] using hB p hp
  have hbound : derivativeSup j D f ≤
      ⨆ d : Fin j → Bool, supNorm D ((List.ofFn d).foldr (fun b g => pd D b g) f) := by
    apply iSup₂_le
    intro p hp
    apply iSup_le
    intro d
    exact le_iSup_of_le d (le_iSup₂_of_le p hp le_rfl)
  apply lt_of_le_of_lt hbound
  exact lt_top_iff_ne_top.mpr (iSup_ne_top fun d => (hterm d).ne)

/-- Graph node CTX-HOL: one spare classical
order gives finite Holder seminorms on every compact convex closed domain. This
is a finiteness lemma and does not assert the node's uniform edge-data estimate. -/
theorem ctxHol_holderDerivative_finite {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcpt : IsCompact D) (hconv : Convex ℝ D) (j : ℕ) {γ : ℝ} (hγ : γ ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (j + 1 : ℕ) f D) :
    c3xHolderDerivativeSize j γ D f < ⊤ := by
  apply (GC3.holderSize_lt_top_iff j γ D f).mpr
  intro d
  have hreg : ContDiffOn ℝ 1 ((List.ofFn d).foldr (fun b g => pd D b g) f) D :=
    ctxHol_word_regular hD j 1 (by simpa only [Nat.add_comm] using hf) d
  obtain ⟨L, hL⟩ := GC3.lipschitz_of_contDiffOn_one hD hconv hcpt hreg
  exact (GC3.goodPred_holder hcpt hγ).lip _ L hL

/-- Graph node CTX-HOL: every source solution
has finite level-one interior Holder size on a closed rectangle. No interior
Holder finiteness assumption or additional differentiability is imposed. -/
theorem ctxHol_levelOne_finite {Λ α u₀ u₁ v₀ v₁ : ℝ} (hα : α ≤ 1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    interiorHolder 1 α (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ < ⊤ := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let D := rhoTDomain Q
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_rhoTDomain hsol.2.1
  have hcpt : IsCompact D := GC3.rhoTDomain_compact (isCompact_Icc.prod isCompact_Icc)
  have hconv : Convex ℝ D := GC3.rhoTDomain_convex ((convex_Icc _ _).prod (convex_Icc _ _))
  have hω : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) Q :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hφ := ctxHol_holderDerivative_finite hD hcpt hconv 1 hα
    (contDiffOn_pullbackRhoT hsol.2.2.2.2.1)
  have hω' := ctxHol_holderDerivative_finite hD hcpt hconv 1 (by linarith : α - 1 / 2 ≤ 1)
    (contDiffOn_pullbackRhoT hω)
  have hr := ctxHol_holderDerivative_finite hD hcpt hconv 2 (by linarith : α - 1 / 2 ≤ 1)
    (contDiffOn_pullbackRhoT hsol.2.2.2.1)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hφ, hω'⟩, hr⟩

/-- Graph node CTX-HOL: `T_Q` is finite for
every classical source solution on a closed rectangle, using exactly `C²,C³,C²`.
The uniform bound in `1+S_2` is a separate quantitative obligation. -/
theorem ctxHol_levelTwoSup_finite {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    interiorTwoSup (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ < ⊤ := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let D := rhoTDomain Q
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_rhoTDomain hsol.2.1
  have hcpt : IsCompact D := GC3.rhoTDomain_compact (isCompact_Icc.prod isCompact_Icc)
  have hω : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) Q :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hφ := ctxHol_derivativeSup_finite hD hcpt 2 (contDiffOn_pullbackRhoT hsol.2.2.2.2.1)
  have hω' := ctxHol_derivativeSup_finite hD hcpt 2 (contDiffOn_pullbackRhoT hω)
  have hr := ctxHol_derivativeSup_finite hD hcpt 3 (contDiffOn_pullbackRhoT hsol.2.2.2.1)
  have hbound : interiorTwoSup Q Ω2 r φ ≤ derivativeSup 2 D (pullbackRhoT φ) +
      derivativeSup 2 D (pullbackRhoT (fun p => Real.log (Ω2 p))) +
      derivativeSup 3 D (pullbackRhoT r) := by
    apply iSup₂_le
    intro p hp
    exact add_le_add (add_le_add (le_iSup₂_of_le p hp le_rfl) (le_iSup₂_of_le p hp le_rfl))
      (le_iSup₂_of_le p hp le_rfl)
  exact lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hφ, hω'⟩, hr⟩)

end CriticalCollapse.CtxHol
