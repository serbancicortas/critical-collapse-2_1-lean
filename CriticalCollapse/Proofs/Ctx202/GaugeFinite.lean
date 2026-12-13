module

public import CriticalCollapse.Proofs.Ctx202.GaugeClass
public import CriticalCollapse.Proofs.Ctx202.GaugeRegularity
public import CriticalCollapse.Proofs.CtxGs187.OneTools
public import CriticalCollapse.Proofs.CtxSmall.Levels
public import CriticalCollapse.Proofs.CtxSmall3.L1AvgSemi

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull ZClass
open scoped ENNReal

/-- Graph node CTX-GC(d) (694): one spare
classical derivative on a compact nondegenerate interval gives finite
beta-Holder size of the top jet, including within-domain endpoint jets. -/
theorem interval_jet_holder_finite {a b β : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hab : a < b) (hβ : β ≤ 1) (hf : ContDiffOn ℝ (n+1 : ℕ) f (Icc a b)) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n f (Icc a b)) < ⊤ := by
  have hu := uniqueDiffOn_Icc hab
  have hd := hf.differentiableOn_iteratedDerivWithin (m := n)
    (by exact_mod_cast Nat.lt_succ_self n) hu
  have hc := hf.continuousOn_iteratedDerivWithin (m := n+1) (by norm_num) hu
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt (iteratedDerivWithin n f (Icc a b))
      (iteratedDerivWithin (n+1) f (Icc a b) t) (Icc a b) t := by
    intro t ht
    rw [iteratedDerivWithin_succ]
    exact (hd t ht).hasDerivWithinAt
  have hb : ∀ t ∈ Icc a b, |iteratedDerivWithin (n+1) f (Icc a b) t| ≤ max B 0 := by
    intro t ht
    have hh : |iteratedDerivWithin (n+1) f (Icc a b) t| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB t ht
    exact hh.trans (le_max_left _ _)
  exact (holderSemi1_le_of_deriv_bound hβ (le_max_right B 0) hder hb).trans_lt ENNReal.ofReal_lt_top

/-- Graph node CTX-GC(d), level one: the
normalized Z1 size and first centre-trace Holder size are finite directly
from their classical regularity, without a quantitative conversion premise. -/
theorem ctxGc_normalized_levelOne_finite {Λ R a α u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα1 : α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    zOneCn α Ω r φ u₁ ℓ < ⊤ ∧
    holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 1 (cnCentreTrace r φ u₁ ℓ) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) < ⊤ := by
  obtain ⟨hlen,htri,htrace,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  refine ⟨?_,interval_jet_holder_finite (by linarith) (by linarith) htrace⟩
  unfold zOneCn
  rw [hE]
  exact ctxL1_finite hlen hα1 hclass

/-- Graph node CTX-GC(d), model level one: the
model top1 size is finite from the spare classical derivatives on the
source triangle; no normalized-gauge estimate is used. -/
theorem ctxGc_model_levelOne_finite {Λ R a α u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα1 : α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    modelTopOne α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤ := by
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
  have hr := contDiffOn_pullbackRhoT hs.2.2.2.1
  have hφ := contDiffOn_pullbackRhoT hs.2.2.2.2.1
  have hω := contDiffOn_pullbackRhoT (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne'))
  rw [C3Gauge.loc4Gauge_deltaJ] at hr hφ hω
  have hfin := ctxL1_derivativeSize_finite (uniqueDiffOn_deltaJ u₁ hℓ)
    (convex_deltaJ u₁ ℓ) (isCompact_deltaJ u₁ ℓ) hα1.le
  have hrfin := hfin 2 hr
  have hφfin := hfin 1 hφ
  have hωfin := hfin 1 hω
  have hφs (j : Bool) := (ctxL1_firstSemi_le_size (f := pullbackRhoT φ) j).trans_lt hφfin
  have hωs (j : Bool) : holderSemi (α-1/2) (deltaJ u₁ ℓ)
      (pd (deltaJ u₁ ℓ) j (pullbackRhoT (fun p => Real.log (Ω p)))) < ⊤ :=
    le_self_add.trans_lt ((ctxL1_firstSemi_le_size j).trans_lt hωfin)
  have hrs (i j : Bool) : holderSemi (α-1/2) (deltaJ u₁ ℓ)
      (pd (deltaJ u₁ ℓ) i (pd (deltaJ u₁ ℓ) j (pullbackRhoT r))) < ⊤ :=
    le_self_add.trans_lt ((ctxL1_secondSemi_le_size i j).trans_lt hrfin)
  unfold modelTopOne topOne
  rw [C3Gauge.loc4Gauge_deltaJ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨max_lt (hφs true) (hφs false),max_lt (hωs true) (hωs false)⟩,
      max_lt (max_lt (hrs true true) (hrs true false)) (hrs false false)⟩

/-- Graph node CTX-GC(d), full level-one qualitative clause
: finiteness of model top1 is equivalent to
finiteness of normalized Z1 and first centre-trace Holder data.
The source's assumption on Psi-second is unnecessary for this qualitative
level, because both sides follow from the given C2 development. -/
theorem ctxGc_levelOne_equivalence {Λ R a α u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα1 : α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    (modelTopOne α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤ ↔
      zOneCn α Ω r φ u₁ ℓ < ⊤ ∧
      holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
        (iteratedDerivWithin 1 (cnCentreTrace r φ u₁ ℓ) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) < ⊤) := by
  exact ⟨fun _ => ctxGc_normalized_levelOne_finite hΛ hα1 hdev hℓ hsub,
    fun _ => ctxGc_model_levelOne_finite hα1 hdev hℓ hsub⟩

/-- Graph node CTX-GC(d), level-one gauge condition (694): Psi-second has finite beta-Holder size automatically from
the source development. This is qualitative and introduces no C(K)
bound depending on an untracked third-jet supremum. -/
theorem ctxGc_second_holder_finite {Λ R a K α u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα1 : α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤ := by
  exact interval_jet_holder_finite (by linarith) (by linarith)
    (ctxGc_third_model_formula hdev hb hℓ hsub).1

end CriticalCollapse.Ctx202
