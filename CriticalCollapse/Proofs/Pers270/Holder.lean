module

public import CriticalCollapse.Proofs.Pers270.Endpoint
public import CriticalCollapse.Proofs.Cext206.TopWords

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node CTX-PERS-CT, lower Holder norms:
classical regularity one order above an ordered derivative gives finite
Holder seminorm on a compact convex carrier. -/
theorem holderDerivativeSize_finite {S : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hconv : Convex ℝ S) (hcpt : IsCompact S)
    {β : ℝ} (hβ : β ≤ 1) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1 : ℕ) f S) :
    c3xHolderDerivativeSize n β S f < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  apply iSup_ne_top
  intro d
  have hreg := CtxSmall.ctxL1_word_regular hS n 1 hf d
  obtain ⟨L,hL⟩ := GC3.lipschitz_of_contDiffOn_one hS hconv hcpt hreg
  exact ((GC3.goodPred_holder hcpt hβ).lip _ L hL).ne

/-- Graph node CTX-PERS-CT, final finiteness clause: all orders of the classical C2 scalar/log-lapse and C3 radius
have finite beta Holder norms on the closed triangle. -/
theorem ctxPersCt_holder_finite {Λ R a α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hD : centreTriangle 0 a ⊆ D) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) (hTop : truncatedTopTwo α a Ω r φ < ⊤) :
    (∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ) < ⊤) ∧
    (∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) ∧
    (∀ j ≤ 3, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤) := by
  let S := rhoTDomain (centreTriangle 0 a)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ha)
  have he := C3Gauge.loc4Gauge_deltaJ 0 a
  simp only [zero_add] at he
  have hconv : Convex ℝ S := by rw [show S = rhoTDomain (centreTriangle 0 a) from rfl,he]; exact Loc4.convex_deltaJ 0 a
  have hcpt : IsCompact S := by rw [show S = rhoTDomain (centreTriangle 0 a) from rfl,he]; exact Loc4b.isCompact_deltaJ 0 a
  have hacc : S ⊆ closure (interior S) := by
    rw [show S = rhoTDomain (centreTriangle 0 a) from rfl,he]
    exact Loc4b.subset_closure_interior_deltaJ 0 ha
  have hs := hdev.2.2.2.2.2.1
  have hf : ContDiffOn ℝ 2 (pullbackRhoT φ) S := contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hD)
  have hw : ContDiffOn ℝ 2 (pullbackRhoT (fun p => Real.log (Ω p))) S :=
    contDiffOn_pullbackRhoT ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hD)
  have hr : ContDiffOn ℝ 3 (pullbackRhoT r) S := contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hD)
  have hβ : α-1/2 ≤ 1 := by linarith only [hα.2]
  have ht := topTwo_unweighted_components hTop
  have htwo {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f S)
      (ht : ∀ i : Fin 3, holderSemi (α-1/2) S (secondPartials S f i) < ⊤) :
      ∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) S f < ⊤ := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact holderDerivativeSize_finite hS hconv hcpt hβ j
        (hf.of_le (by exact_mod_cast Nat.succ_le_of_lt hj))
    · exact (Cext206.canonicalTwo_holderSize_le hS hacc hf).trans_lt
        (lt_top_iff_ne_top.mpr (iSup_ne_top (fun i => (ht i).ne)))
  refine ⟨htwo hf ht.1,htwo hw ht.2.1,?_⟩
  intro j hj
  rcases hj.lt_or_eq with hj | rfl
  · exact holderDerivativeSize_finite hS hconv hcpt hβ j
      (hr.of_le (by exact_mod_cast Nat.succ_le_of_lt hj))
  · exact (Cext206.canonicalThree_holderSize_le hS hacc hr).trans_lt
      (lt_top_iff_ne_top.mpr (iSup_ne_top (fun i => (ht.2.2 i).ne)))

end CriticalCollapse.Pers270
