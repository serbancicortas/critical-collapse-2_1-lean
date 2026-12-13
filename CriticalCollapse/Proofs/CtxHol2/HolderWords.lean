module

public import CriticalCollapse.Proofs.CtxHol2.WordBounds

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass

/-- Graph node CTX-HOL: the coordinate
inverse has an absolute Euclidean Lipschitz bound, independent of the domain. -/
theorem ctxHol_rhoTInv_distance (x y : ℝ × ℝ) :
    zDist (rhoTInv x) (rhoTInv y) ≤ 2*zDist x y := by
  have he : zDist (rhoTInv x) (rhoTInv y)^2 = 2*(zDist x y)^2 := by
    rw [zDist_sq,zDist_sq]
    simp only [rhoTInv]
    ring
  nlinarith [zDist_nonneg (rhoTInv x) (rhoTInv y),zDist_nonneg x y,sq_nonneg (zDist x y)]

/-- Graph node CTX-HOL: pairwise Holder
bounds for every null-coordinate word give the actual source (rho,t) Holder
bounds, with the exponent-uniform factor 2^(j+1). No seminorm finiteness is assumed. -/
theorem ctxHol_pullback_word_pair_bound {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f Q) {B γ : ℝ}
    (hB : 0 ≤ B) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hb : ∀ d : Fin j → Bool, ∀ p ∈ Q, ∀ p' ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p -
        ((List.ofFn d).foldr (fun b g => pd Q b g) f) p'| ≤ B*zDist p p'^γ) :
    ∀ d : Fin j → Bool, ∀ q ∈ rhoTDomain Q, ∀ q' ∈ rhoTDomain Q,
      |((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT f)) q -
        ((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT f)) q'| ≤
        2^(j+1)*B*zDist q q'^γ := by
  induction j generalizing f with
  | zero =>
    intro d q hq q' hq'
    have hh := hb (fun i => Fin.elim0 i) (rhoTInv q) hq (rhoTInv q') hq'
    have hp : (2:ℝ)^γ ≤ 2 := by
      calc (2:ℝ)^γ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
           _ = 2 := Real.rpow_one _
    change |f (rhoTInv q)-f (rhoTInv q')| ≤ _
    calc |f (rhoTInv q)-f (rhoTInv q')| ≤ B*zDist (rhoTInv q) (rhoTInv q')^γ := by simpa using hh
         _ ≤ B*(2*zDist q q')^γ := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow (zDist_nonneg _ _) (ctxHol_rhoTInv_distance q q') hγ0) hB
         _ = B*(2^γ*zDist q q'^γ) := by rw [Real.mul_rpow (by norm_num) (zDist_nonneg _ _)]
         _ ≤ B*(2*zDist q q'^γ) := mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (zDist_nonneg _ _) _)) hB
         _ = _ := by norm_num; ring
  | succ j ih =>
    have htail (b : Bool) : ∀ d : Fin j → Bool, ∀ p ∈ Q, ∀ p' ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) (pd Q b f)) p -
          ((List.ofFn d).foldr (fun b g => pd Q b g) (pd Q b f)) p'| ≤ B*zDist p p'^γ := by
      intro d p hp p' hp'
      have hh := hb (Fin.lastCases b d) p hp p' hp'
      rw [GC3.foldr_ofFn_succ] at hh
      simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using hh
    have hU := ih (GC3.pd_contDiffOn hQ hf true) (htail true)
    have hV := ih (GC3.pd_contDiffOn hQ hf false) (htail false)
    have hcU := contDiffOn_pullbackRhoT (GC3.pd_contDiffOn hQ hf true)
    have hcV := contDiffOn_pullbackRhoT (GC3.pd_contDiffOn hQ hf false)
    intro d q hq q' hq'
    rw [GC3.foldr_ofFn_succ]
    let e := fun i : Fin j => d i.castSucc
    have hsum {a b c d : ℝ} : |(a+b)-(c+d)| ≤ |a-c|+|b-d| := by
      rw [show (a+b)-(c+d)=(a-c)+(b-d) by ring]
      exact abs_add_le _ _
    have hsub {a b c d : ℝ} : |(a-b)-(c-d)| ≤ |a-c|+|b-d| := by
      rw [show (a-b)-(c-d)=(a-c)-(b-d) by ring]
      exact abs_sub _ _
    cases d (Fin.last j)
    · have heq := eqOn_partialV_pullbackRhoT hQ (GC3.differentiableOn_of_succ hf)
      change |((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (partialV (rhoTDomain Q) (pullbackRhoT f))) q -
        ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (partialV (rhoTDomain Q) (pullbackRhoT f))) q'| ≤ _
      rw [ctxHol_word_congr heq _ hq,ctxHol_word_congr heq _ hq']
      change |((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (pullbackRhoT (pd Q true f)+pullbackRhoT (pd Q false f))) q -
        ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (pullbackRhoT (pd Q true f)+pullbackRhoT (pd Q false f))) q'| ≤ _
      rw [ctxHol_word_add (uniqueDiffOn_rhoTDomain hQ) j hcU hcV e hq,
        ctxHol_word_add (uniqueDiffOn_rhoTDomain hQ) j hcU hcV e hq']
      apply hsum.trans
      have hh := add_le_add (hU e q hq q' hq') (hV e q hq q' hq')
      convert hh using 1
      simp only [pow_succ]
      ring
    · have heq := eqOn_partialU_pullbackRhoT hQ (GC3.differentiableOn_of_succ hf)
      change |((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (partialU (rhoTDomain Q) (pullbackRhoT f))) q -
        ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (partialU (rhoTDomain Q) (pullbackRhoT f))) q'| ≤ _
      rw [ctxHol_word_congr heq _ hq,ctxHol_word_congr heq _ hq']
      change |((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (pullbackRhoT (pd Q false f)-pullbackRhoT (pd Q true f))) q -
        ((List.ofFn e).foldr (fun b g => pd (rhoTDomain Q) b g)
        (pullbackRhoT (pd Q false f)-pullbackRhoT (pd Q true f))) q'| ≤ _
      rw [ctxHol_word_sub (uniqueDiffOn_rhoTDomain hQ) j hcV hcU e hq,
        ctxHol_word_sub (uniqueDiffOn_rhoTDomain hQ) j hcV hcU e hq']
      apply hsub.trans
      have hh := add_le_add (hV e q hq q' hq') (hU e q hq q' hq')
      convert hh using 1
      simp only [pow_succ]
      ring

/-- Graph node CTX-HOL: a uniform null
word pair bound yields the source finite maximum Holder size, with no finiteness
assumption on an interior seminorm. -/
theorem ctxHol_holderSize_of_null_pairs {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f Q) {B γ : ℝ}
    (hB : 0 ≤ B) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hb : ∀ d : Fin j → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p-
        ((List.ofFn d).foldr (fun b g => pd Q b g) f) q| ≤ B*zDist p q^γ) :
    c3xHolderDerivativeSize j γ (rhoTDomain Q) (pullbackRhoT f) ≤ ENNReal.ofReal (2^(j+1)*B) := by
  have hh := ctxHol_pullback_word_pair_bound hQ j hf hB hγ0 hγ1 hb
  apply iSup_le
  intro d
  apply holderSemi_le_ofReal
  intro p hp q hq _
  exact hh d p hp q hq

end CriticalCollapse.CtxHol
