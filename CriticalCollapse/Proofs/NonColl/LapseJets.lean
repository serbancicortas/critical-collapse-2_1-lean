module

public import CriticalCollapse.Proofs.NonColl.JetTable

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Finset

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(iii), Leibniz step): finite within-domain jets of products agree
when the jets of both factors agree. The two closed-side domains may
differ; only their unique within-domain derivatives are used. -/
theorem nonCollapsingData_cornerProductJets
    {S T : Set ℝ} {p : ℝ} {k : ℕ} {f g F G : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hpS : p ∈ S) (hpT : p ∈ T)
    (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g S)
    (hF : ContDiffOn ℝ k F T) (hG : ContDiffOn ℝ k G T)
    (heF : ∀ j ≤ k, iteratedDerivWithin j f S p = iteratedDerivWithin j F T p)
    (heG : ∀ j ≤ k, iteratedDerivWithin j g S p = iteratedDerivWithin j G T p) :
    ∀ j ≤ k, iteratedDerivWithin j (f*g) S p =
      iteratedDerivWithin j (F*G) T p := by
  intro j hj
  have hjk : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [iteratedDerivWithin_mul hpS hS ((hf.of_le hjk) p hpS) ((hg.of_le hjk) p hpS),
    iteratedDerivWithin_mul hpT hT ((hF.of_le hjk) p hpT) ((hG.of_le hjk) p hpT)]
  apply sum_congr rfl
  intro i hi
  rw [heF i (by have := mem_range.mp hi; omega),heG (j-i) (by omega)]

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(source L.2380, BN-06(iii)): Ray v determines the actual log-lapse
jets through order three from radius jets through four, scalar jets
through three, and the normalized lapse value. In particular, lapse
jet agreement is derived, not added as an independent compatibility
hypothesis. The nonzero outgoing radius derivative is the source
vertex normalization. -/
theorem nonCollapsingDataDefinition_lapseJets_of_ray
    {S T : Set ℝ} {p : ℝ} {r φ L R Φ M : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hpS : p ∈ S) (hpT : p ∈ T)
    (hr : ContDiffOn ℝ 4 r S) (hφ : ContDiffOn ℝ 3 φ S)
    (hL : ContDiffOn ℝ 3 L S)
    (hR : ContDiffOn ℝ 4 R T) (hΦ : ContDiffOn ℝ 3 Φ T)
    (hM : ContDiffOn ℝ 3 M T)
    (hRayS : ∀ v ∈ S, derivWithin (derivWithin r S) S v =
      derivWithin L S v * derivWithin r S v - r v * (derivWithin φ S v)^2)
    (hRayT : ∀ v ∈ T, derivWithin (derivWithin R T) T v =
      derivWithin M T v * derivWithin R T v - R v * (derivWithin Φ T v)^2)
    (hrjets : ∀ j ≤ 4, iteratedDerivWithin j r S p = iteratedDerivWithin j R T p)
    (hφjets : ∀ j ≤ 3, iteratedDerivWithin j φ S p = iteratedDerivWithin j Φ T p)
    (hzero : L p = M p) (hrone : derivWithin R T p ≠ 0) :
    ∀ j ≤ 3, iteratedDerivWithin j L S p = iteratedDerivWithin j M T p := by
  have hr1 := hr.derivWithin hS (m := 3) (by norm_num)
  have hR1 := hR.derivWithin hT (m := 3) (by norm_num)
  have hr2 := hr1.derivWithin hS (m := 2) (by norm_num)
  have hR2 := hR1.derivWithin hT (m := 2) (by norm_num)
  have hφ1 := hφ.derivWithin hS (m := 2) (by norm_num)
  have hΦ1 := hΦ.derivWithin hT (m := 2) (by norm_num)
  have hL1 := hL.derivWithin hS (m := 2) (by norm_num)
  have hM1 := hM.derivWithin hT (m := 2) (by norm_num)
  have hdr : ∀ j ≤ 3, iteratedDerivWithin j (derivWithin r S) S p =
      iteratedDerivWithin j (derivWithin R T) T p := by
    intro j hj
    simpa only [← iteratedDerivWithin_succ'] using hrjets (j+1) (by omega)
  have hdφ : ∀ j ≤ 2, iteratedDerivWithin j (derivWithin φ S) S p =
      iteratedDerivWithin j (derivWithin Φ T) T p := by
    intro j hj
    simpa only [← iteratedDerivWithin_succ'] using hφjets (j+1) (by omega)
  have hsquare := nonCollapsingData_cornerProductJets hS hT hpS hpT
    hφ1 hφ1 hΦ1 hΦ1 hdφ hdφ
  have hsource := nonCollapsingData_cornerProductJets hS hT hpS hpT
    (hr.of_le (by norm_num) : ContDiffOn ℝ 2 r S) (hφ1.mul hφ1)
    (hR.of_le (by norm_num) : ContDiffOn ℝ 2 R T) (hΦ1.mul hΦ1)
    (fun j (hj : j ≤ 2) => hrjets j (by omega)) hsquare
  have heS : EqOn (derivWithin L S * derivWithin r S)
      (derivWithin (derivWithin r S) S + r * (derivWithin φ S * derivWithin φ S)) S := by
    intro v hv
    have hh := hRayS v hv
    dsimp only [Pi.mul_apply,Pi.add_apply]
    nlinarith
  have heT : EqOn (derivWithin M T * derivWithin R T)
      (derivWithin (derivWithin R T) T + R * (derivWithin Φ T * derivWithin Φ T)) T := by
    intro v hv
    have hh := hRayT v hv
    dsimp only [Pi.mul_apply,Pi.add_apply]
    nlinarith
  have heq : ∀ j ≤ 2,
      iteratedDerivWithin j (derivWithin L S * derivWithin r S) S p =
      iteratedDerivWithin j (derivWithin M T * derivWithin R T) T p := by
    intro j hj
    rw [iteratedDerivWithin_congr heS hpS,iteratedDerivWithin_congr heT hpT]
    have hrprod : ContDiffOn ℝ 2 (r * (derivWithin φ S * derivWithin φ S)) S :=
      (hr.of_le (by norm_num)).mul (hφ1.mul hφ1)
    have hRprod : ContDiffOn ℝ 2 (R * (derivWithin Φ T * derivWithin Φ T)) T :=
      (hR.of_le (by norm_num)).mul (hΦ1.mul hΦ1)
    rw [iteratedDerivWithin_add hpS hS
        ((hr2.of_le (by exact_mod_cast hj)) p hpS)
        ((hrprod.of_le (by exact_mod_cast hj)) p hpS),
      iteratedDerivWithin_add hpT hT
        ((hR2.of_le (by exact_mod_cast hj)) p hpT)
        ((hRprod.of_le (by exact_mod_cast hj)) p hpT)]
    apply congrArg₂ (fun x y : ℝ => x+y)
    · simpa only [← iteratedDerivWithin_succ'] using hrjets (j+1+1) (by omega)
    · simpa only [Pi.mul_def] using hsource j hj
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact hzero
    | succ k =>
      have hk : k ≤ 2 := by omega
      have hh := heq k hk
      rw [iteratedDerivWithin_mul hpS hS
          ((hL1.of_le (by exact_mod_cast hk)) p hpS)
          ((hr1.of_le (by exact_mod_cast (show k ≤ 3 by omega))) p hpS),
        iteratedDerivWithin_mul hpT hT
          ((hM1.of_le (by exact_mod_cast hk)) p hpT)
          ((hR1.of_le (by exact_mod_cast (show k ≤ 3 by omega))) p hpT),
        sum_range_succ,sum_range_succ] at hh
      have hsum : (∑ i ∈ range k, (k.choose i : ℝ) *
          iteratedDerivWithin i (derivWithin L S) S p *
          iteratedDerivWithin (k-i) (derivWithin r S) S p) =
        ∑ i ∈ range k, (k.choose i : ℝ) *
          iteratedDerivWithin i (derivWithin M T) T p *
          iteratedDerivWithin (k-i) (derivWithin R T) T p := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        simp only [← iteratedDerivWithin_succ']
        rw [ih (i+1) (by omega) (by omega),hrjets (k-i+1) (by omega)]
      rw [hsum] at hh
      simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self] at hh
      have hcancel := add_left_cancel hh
      simp only [← iteratedDerivWithin_succ'] at hcancel
      have hrp := hrjets 1 (by omega)
      rw [hrp] at hcancel
      apply mul_right_cancel₀ hrone
      simpa only [Nat.zero_add,iteratedDerivWithin_one] using hcancel

end CriticalCollapse.NonColl
