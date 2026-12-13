module

public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.BnChainB

open Set

/-- Graph node BNCD-W, elementary weight bound (BNCD-CLOSE §3.1).
The same bound permits either sign of a fixed paper exponent. -/
theorem bncdW_rpow {l b x p : ℝ} (hl : 0 < l) (hx : x ∈ Icc l b) :
    0 ≤ x^p ∧ x^p ≤ max (l^p) (b^p) := by
  refine ⟨Real.rpow_nonneg (hl.le.trans hx.1) _, ?_⟩
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (hl.le.trans hx.1) hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hl hx.1 hp).trans (le_max_left _ _)

/-- Graph node BNCD-W, all finite products of paper weights
(BNCD-CLOSE §3.1 W1/W2). Constants precede all values of the bases and
of the exponents in their fixed compact ranges. Zero bases are allowed
exactly for factors whose exponent ranges are nonnegative. This covers
radius factors on the centre and arbitrary radius powers off the centre. -/
theorem bncdW_compact_powers {ι : Type*} [Fintype ι]
    (l b pLo pHi : ι → ℝ)
    (hb : ∀ i, l i ≤ b i) (hp : ∀ i, pLo i ≤ pHi i)
    (hl : ∀ i, 0 ≤ l i)
    (hallowed : ∀ i, 0 < l i ∨ 0 ≤ pLo i) :
    ∃ C > 0, ∀ x p : ι → ℝ,
      (∀ i, x i ∈ Icc (l i) (b i)) →
      (∀ i, p i ∈ Icc (pLo i) (pHi i)) →
      0 ≤ ∏ i, (x i)^(p i) ∧ (∏ i, (x i)^(p i)) ≤ C := by
  have hfactor (i : ι) : ∃ C > 0, ∀ x ∈ Icc (l i) (b i),
      ∀ p ∈ Icc (pLo i) (pHi i), x^p ≤ C := by
    rcases hallowed i with hi | hi
    · let K := Icc (l i) (b i) ×ˢ Icc (pLo i) (pHi i)
      have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hc : ContinuousOn (fun q : ℝ × ℝ => q.1^q.2) K := by
        apply continuousOn_fst.rpow continuousOn_snd
        intro q hq
        exact Or.inl (ne_of_gt (hi.trans_le hq.1.1))
      obtain ⟨q,_hq,hmax⟩ := hK.exists_isMaxOn
        ⟨(l i,pLo i),⟨le_rfl,hb i⟩,⟨le_rfl,hp i⟩⟩ hc
      refine ⟨max 1 (q.1^q.2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      intro x hx p hxp
      have hm := hmax (show (x,p) ∈ K from ⟨hx,hxp⟩)
      change x^p ≤ q.1^q.2 at hm
      exact hm.trans (le_max_right _ _)
    · refine ⟨(max 1 (b i))^(pHi i),
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _, ?_⟩
      intro x hx p hxp
      exact (Real.rpow_le_rpow ((hl i).trans hx.1)
        (hx.2.trans (le_max_right _ _)) (hi.trans hxp.1)).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hxp.2)
  choose C hC hbound using hfactor
  refine ⟨∏ i, C i, Finset.prod_pos (fun i _ => hC i), ?_⟩
  intro x p hx hxp
  exact ⟨Finset.prod_nonneg (fun i _ => Real.rpow_nonneg ((hl i).trans (hx i).1) _),
    Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg ((hl i).trans (hx i).1) _)
      (fun i _ => hbound i (x i) (hx i) (p i) (hxp i))⟩

/-- Graph node BNCD-W, W4 (BNCD-CLOSE §3.1).
The fixed-epsilon factors have explicit compact-parameter constants.
The exponent `20` is the paper's exterior factor, and `1/2` is the
second-strip factor; neither constant is asserted uniform at zero. -/
theorem bncdW_fixed_epsilon {εa εb ε U : ℝ}
    (hεa : 0 < εa) (hε : ε ∈ Icc εa εb)
    (hU : |Elem.uEps ε| ≤ U) :
    |Elem.uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
    U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)) := by
  have ht := Elem.bn01_lower_bound (e2 := εb) hεa
  have hu := ht.2 ε hε
  constructor
  · calc
      |Elem.uEps ε|^(-20 : ℝ) ≤ ((2 : ℝ)^(-(1/εa)))^(-20 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht.1 hu (by norm_num)
      _ = (2 : ℝ)^(20/εa) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  · calc
      U^(-(1/2 : ℝ)) ≤ ((2 : ℝ)^(-(1/εa)))^(-(1/2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht.1 (hu.trans hU) (by norm_num)
      _ = (2 : ℝ)^(1/(2*εa)) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        ring

end CriticalCollapse.BnChainB
