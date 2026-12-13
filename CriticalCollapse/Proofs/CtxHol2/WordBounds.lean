module

public import CriticalCollapse.Proofs.CtxHol.Finiteness
public import CriticalCollapse.Proofs.CtxHol.BaseBridge

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b

/-- Graph node CTX-HOL: equality on a domain
is preserved by every finite word of within-domain coordinate derivatives. -/
theorem ctxHol_word_congr {Q : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g Q) (l : List Bool) :
    EqOn (l.foldr (fun b g => pd Q b g) f) (l.foldr (fun b g => pd Q b g) g) Q := by
  induction l with
  | nil => exact h
  | cons b l ih => exact GC3.pd_congr ih b

/-- Graph node CTX-HOL: finite coordinate
words distribute over a sum at precisely their available classical order. -/
theorem ctxHol_word_add {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f Q) (hg : ContDiffOn ℝ j g Q)
    (d : Fin j → Bool) :
    EqOn ((List.ofFn d).foldr (fun b g => pd Q b g) (f+g))
      (((List.ofFn d).foldr (fun b g => pd Q b g) f) +
       ((List.ofFn d).foldr (fun b g => pd Q b g) g)) Q := by
  induction j generalizing f g with
  | zero => intro p hp; simp
  | succ j ih =>
    intro p hp
    rw [GC3.foldr_ofFn_succ,GC3.foldr_ofFn_succ,GC3.foldr_ofFn_succ]
    have he := GC3.pd_add hQ (GC3.differentiableOn_of_succ hf)
      (GC3.differentiableOn_of_succ hg) (d (Fin.last j))
    exact ((ctxHol_word_congr he _ hp).trans
      (ih (GC3.pd_contDiffOn hQ hf _) (GC3.pd_contDiffOn hQ hg _) _ hp))

/-- Graph node CTX-HOL: finite coordinate
words distribute over a difference, with no derivative outside the domain. -/
theorem ctxHol_word_sub {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f Q) (hg : ContDiffOn ℝ j g Q)
    (d : Fin j → Bool) :
    EqOn ((List.ofFn d).foldr (fun b g => pd Q b g) (f-g))
      (((List.ofFn d).foldr (fun b g => pd Q b g) f) -
       ((List.ofFn d).foldr (fun b g => pd Q b g) g)) Q := by
  induction j generalizing f g with
  | zero => intro p hp; simp
  | succ j ih =>
    intro p hp
    rw [GC3.foldr_ofFn_succ,GC3.foldr_ofFn_succ,GC3.foldr_ofFn_succ]
    have he : EqOn (pd Q (d (Fin.last j)) (f-g))
        (pd Q (d (Fin.last j)) f - pd Q (d (Fin.last j)) g) Q := by
      intro p hp
      cases d (Fin.last j)
      · exact DoubleNull.partialV_sub (hQ p hp)
          (GC3.differentiableOn_of_succ hf p hp) (GC3.differentiableOn_of_succ hg p hp)
      · exact DoubleNull.partialU_sub (hQ p hp)
          (GC3.differentiableOn_of_succ hf p hp) (GC3.differentiableOn_of_succ hg p hp)
    exact ((ctxHol_word_congr he _ hp).trans
      (ih (GC3.pd_contDiffOn hQ hf _) (GC3.pd_contDiffOn hQ hg _) _ hp))

/-- Graph node CTX-HOL: a uniform bound
for every null-coordinate word gives the source (rho,t) word bound with factor
2^j, uniformly in the rectangle and field. -/
theorem ctxHol_pullback_word_bound {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f Q) {B : ℝ}
    (hb : ∀ d : Fin j → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p| ≤ B) :
    ∀ d : Fin j → Bool, ∀ q ∈ rhoTDomain Q,
      |((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT f)) q| ≤ 2^j*B := by
  induction j generalizing f with
  | zero => intro d q hq; simpa [pullbackRhoT] using hb (fun i => Fin.elim0 i) _ hq
  | succ j ih =>
    have htail (b : Bool) : ∀ d : Fin j → Bool, ∀ p ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) (pd Q b f)) p| ≤ B := by
      intro d p hp
      have hh := hb (Fin.lastCases b d) p hp
      rw [GC3.foldr_ofFn_succ] at hh
      simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using hh
    have hU := ih (GC3.pd_contDiffOn hQ hf true) (htail true)
    have hV := ih (GC3.pd_contDiffOn hQ hf false) (htail false)
    have hcU := contDiffOn_pullbackRhoT (GC3.pd_contDiffOn hQ hf true)
    have hcV := contDiffOn_pullbackRhoT (GC3.pd_contDiffOn hQ hf false)
    intro d q hq
    rw [GC3.foldr_ofFn_succ]
    cases d (Fin.last j)
    · have heq := eqOn_partialV_pullbackRhoT hQ (GC3.differentiableOn_of_succ hf)
      change |((List.ofFn fun i : Fin j => d i.castSucc).foldr
        (fun b g => pd (rhoTDomain Q) b g) (partialV (rhoTDomain Q) (pullbackRhoT f))) q| ≤ _
      rw [ctxHol_word_congr heq _ hq]
      change |((List.ofFn fun i : Fin j => d i.castSucc).foldr
        (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT (pd Q true f) + pullbackRhoT (pd Q false f))) q| ≤ _
      rw [ctxHol_word_add (uniqueDiffOn_rhoTDomain hQ) j hcU hcV _ hq]
      exact (abs_add_le _ _).trans (by
        have hh := add_le_add (hU (fun i => d i.castSucc) q hq) (hV (fun i => d i.castSucc) q hq)
        convert hh using 1
        simp only [pow_succ]
        ring)
    · have heq := eqOn_partialU_pullbackRhoT hQ (GC3.differentiableOn_of_succ hf)
      change |((List.ofFn fun i : Fin j => d i.castSucc).foldr
        (fun b g => pd (rhoTDomain Q) b g) (partialU (rhoTDomain Q) (pullbackRhoT f))) q| ≤ _
      rw [ctxHol_word_congr heq _ hq]
      change |((List.ofFn fun i : Fin j => d i.castSucc).foldr
        (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT (pd Q false f) - pullbackRhoT (pd Q true f))) q| ≤ _
      rw [ctxHol_word_sub (uniqueDiffOn_rhoTDomain hQ) j hcV hcU _ hq]
      exact (abs_sub _ _).trans (by
        have hh := add_le_add (hV (fun i => d i.castSucc) q hq) (hU (fun i => d i.castSucc) q hq)
        convert hh using 1
        simp only [pow_succ]
        ring)

end CriticalCollapse.CtxHol
