module

public import CriticalCollapse.Proofs.CtxHol3.Full
public import CriticalCollapse.Proofs.CextO.WithinRestrict

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt Loc4b CtxHol

/-- Graph node GT-CT-CEXT-O/route-pers-extension, domain bridge
(714–716): finite words of within-domain derivatives
restrict to a smaller uniquely differentiable carrier at their classical order. -/
theorem word_subset {Q D : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D)
    (d : Fin j → Bool) :
    EqOn ((List.ofFn d).foldr (fun b g => pd Q b g) f)
      ((List.ofFn d).foldr (fun b g => pd D b g) f) Q := by
  induction j generalizing f with
  | zero => intro p hp; simp
  | succ j ih =>
    intro p hp
    rw [GC3.foldr_ofFn_succ, GC3.foldr_ofFn_succ]
    have he : EqOn (pd Q (d (Fin.last j)) f) (pd D (d (Fin.last j)) f) Q := by
      intro q hq
      cases d (Fin.last j)
      · exact Model2.partialV_subset hQD hQ hq (GC3.differentiableOn_of_succ hf _ (hQD hq))
      · exact Model2.partialU_subset hQD hQ hq (GC3.differentiableOn_of_succ hf _ (hQD hq))
    exact (ctxHol_word_congr he _ hp).trans
      (ih (GC3.pd_contDiffOn hD hf _) (fun i => d i.castSucc) hp)

/-- Graph node CTX-PERS#step0, coordinate bridge to CTX-HOL
(666,714–716): null word bounds yield the source
rho-t derivative supremum with the explicit factor 2^j. -/
theorem derivativeSup_of_null_bounds {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) (j : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f Q) {B : ℝ}
    (hb : ∀ d : Fin j → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p| ≤ B) :
    derivativeSup j (rhoTDomain Q) (pullbackRhoT f) ≤ ENNReal.ofReal (2^j*B) := by
  apply iSup₂_le
  intro q hq
  apply iSup_le
  intro d
  exact ENNReal.ofReal_le_ofReal (ctxHol_pullback_word_bound hQ j hf hb d q hq)

end CriticalCollapse.CextO2
