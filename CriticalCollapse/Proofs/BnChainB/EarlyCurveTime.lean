module

public import CriticalCollapse.Proofs.BnChainB.EarlyWeightDomains

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Elem NCData RrChainC Rrx294

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W1/W2). The inverse matching
curve has a compact negative time range on both actual early pieces.
In Region I this time can precede the incoming edge, so the bound is
taken on the compact outgoing band rather than on the time interval of
the solution. The first-strip bound uses its actual matching segment. -/
theorem bncdW_early_matching_curve_time {c Λ uIn εa εb : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (ha : 0 < εa) (hb : εb < 1) :
    ∃ l > 0, ∃ L > 0, ∀ ε ∈ Icc εa εb,
      ∀ p ∈ regionIEps uIn (uEps ε) c Λ ε ∪ firstStrip c Λ uIn ε,
        |inverseEpsilonCurve c Λ ε p.2| ∈ Icc l L := by
  obtain ⟨b,hbpos,hband⟩ :=
    bncdW_early_coordinate_bands (n := 1) (uIn := uIn) hΛ hc ha hb
  obtain ⟨_,_,_,_,hstrip⟩ :=
    bncdW_first_strip_coordinate_ranges (n := 1) (uIn := uIn) hΛ hc ha hb
  let E := Icc εa εb ×ˢ Icc (-|uIn|) (-b)
  let f := fun q : ℝ × ℝ => inverseEpsilonCurve c Λ q.1 q.2
  have hE : IsCompact E := isCompact_Icc.prod isCompact_Icc
  have hce (ε : ℝ) (hε : ε ∈ Icc εa εb) : cEps c ε ≠ 0 :=
    mul_ne_zero (sub_pos.mpr (hε.2.trans_lt hb)).ne' hc
  have hCoeffPos (ε : ℝ) : 0 < curveCoeffEps c Λ ε := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hsq : Continuous (fun q : ℝ × ℝ => (cEps c q.1)^2) := by
    unfold cEps
    fun_prop
  have hz : ContinuousOn (fun q : ℝ × ℝ => zEps c q.1) E := by
    unfold zEps
    exact continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul hsq.continuousOn)
      (fun q hq => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hce _ hq.1))))
  have hExponent : ContinuousOn (fun q : ℝ × ℝ => 1/(cEps c q.1)^2) E :=
    continuousOn_const.div hsq.continuousOn (fun q hq => pow_ne_zero 2 (hce _ hq.1))
  have hCoeff : ContinuousOn (fun q : ℝ × ℝ => curveCoeffEps c Λ q.1) E := by
    unfold curveCoeffEps
    exact (continuousOn_const.rpow hz (fun _ _ => Or.inl (by norm_num))).mul
      (continuousOn_const.rpow hExponent (fun _ _ => Or.inl (abs_ne_zero.mpr hΛ.ne)))
  have hneg (q : ℝ × ℝ) (hq : q ∈ E) : q.2 < 0 :=
    hq.2.2.trans_lt (neg_lt_zero.mpr hbpos)
  have hf : ContinuousOn f E := by
    unfold f inverseEpsilonCurve
    exact (((continuousOn_snd.neg.div hCoeff
      (fun q _ => (hCoeffPos q.1).ne')).rpow
      (continuousOn_const.div (hsq.continuousOn.add continuousOn_const)
        (fun q _ => (add_pos_of_nonneg_of_pos (sq_nonneg (cEps c q.1)) (by norm_num : (0 : ℝ) < 2)).ne'))
      (fun q hq => Or.inl (div_pos (neg_pos.mpr (hneg q hq)) (hCoeffPos q.1)).ne'))).neg
  have hLower : ∃ l > 0, ∀ q ∈ E, l ≤ |f q| := by
    by_cases hne : E.Nonempty
    · obtain ⟨q,hq,hmin⟩ := hE.exists_isMinOn hne hf.abs
      exact ⟨|f q|,abs_pos.mpr
        (rr64bW_inverseCurve hΛ (hce q.1 hq.1) (hneg q hq)).1.ne, hmin⟩
    · exact ⟨1,by norm_num,fun q hq => (hne ⟨q,hq⟩).elim⟩
  obtain ⟨l,hl,hmin⟩ := hLower
  obtain ⟨L,hL⟩ := hE.bddAbove_image hf.abs
  let t₀ : ℝ := (2 : ℝ)^(-(1/εa))
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min l t₀, lt_min hl ht₀, max 1 (max L |uIn|),
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ε hε p hp
  rcases hp with hp | hp
  · have hv : p.2 < 0 := hp.2.2.2.trans_lt
      (vCurveEps_neg c Λ ε p.1 hΛ (hce ε hε)
        (hp.2.1.trans_lt (uEps_neg (ha.trans_le hε.1))))
    have hbandv := ((hband ε hε).1 p hp).2.1
    have hq : (ε,p.2) ∈ E := by
      refine ⟨hε, ?_⟩
      rw [abs_of_neg hv] at hbandv
      exact ⟨neg_le.mp hbandv.2, le_neg.mp hbandv.1⟩
    exact ⟨(min_le_left _ _).trans (hmin (ε,p.2) hq),
      (hL (mem_image_of_mem _ hq)).trans
        ((le_max_left L |uIn|).trans (le_max_right 1 _))⟩
  · have h := (hstrip ε hε p hp).2.2.2
    exact ⟨(min_le_right _ _).trans h.1,h.2.trans
      ((le_max_right L |uIn|).trans (le_max_right 1 _))⟩

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W1/W2). Every fixed
coordinate monomial in the early weight has one bound on both closed
pieces. The factors are the actual paper time, negative outgoing
coordinate, physical outgoing coordinate, and inverse matching time. -/
theorem bncdW_early_coordinate_monomials {n : ℕ} {c Λ uIn εa εb : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (ha : 0 < εa) (hb : εb < 1)
    (a₁ a₂ a₃ a₄ : ℝ) :
    ∃ C > 0, ∀ ε ∈ Icc εa εb,
      ∀ p ∈ regionIEps uIn (uEps ε) c Λ ε ∪ firstStrip c Λ uIn ε,
        |p.1|^a₁ * |p.2|^a₂ * |coordV n p.2|^a₃ *
          |inverseEpsilonCurve c Λ ε p.2|^a₄ ≤ C := by
  obtain ⟨d,hd,hI⟩ :=
    bncdW_early_coordinate_bands (n := n) (uIn := uIn) hΛ hc ha hb
  obtain ⟨b,hbpos,B,_,hS⟩ :=
    bncdW_first_strip_coordinate_ranges (n := n) (uIn := uIn) hΛ hc ha hb
  obtain ⟨l,hl,L,_,hT⟩ :=
    bncdW_early_matching_curve_time (uIn := uIn) hΛ hc ha hb
  let e : ℝ := 1/(2*(n:ℝ))
  let t₀ : ℝ := (2 : ℝ)^(-(1/εa))
  let lo := min (min t₀ l) (min (min d b) (min (d^e) (b^e)))
  let hi := max (max |uIn| L) (max B (max (|uIn|^e) (B^e)))
  have hlo : 0 < lo :=
    lt_min (lt_min (Real.rpow_pos_of_pos (by norm_num) _) hl)
      (lt_min (lt_min hd hbpos)
        (lt_min (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hbpos _)))
  have ht₀ : lo ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hl' : lo ≤ l := (min_le_left _ _).trans (min_le_right _ _)
  have hd' : lo ≤ d := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb' : lo ≤ b := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdV : lo ≤ d^e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbV : lo ≤ b^e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huIn : |uIn| ≤ hi := (le_max_left _ _).trans (le_max_left _ _)
  have hL : L ≤ hi := (le_max_right _ _).trans (le_max_left _ _)
  have hB : B ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  have huV : |uIn|^e ≤ hi := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBV : B^e ≤ hi := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let bound := fun a : ℝ => max (lo^a) (hi^a)
  have hbound (a : ℝ) : 0 < bound a :=
    (Real.rpow_pos_of_pos hlo a).trans_le (le_max_left _ _)
  refine ⟨bound a₁*bound a₂*bound a₃*bound a₄,?_,?_⟩
  · exact mul_pos (mul_pos (mul_pos (hbound _) (hbound _)) (hbound _)) (hbound _)
  intro ε hε p hp
  have ht := hT ε hε p hp
  have ht' : |inverseEpsilonCurve c Λ ε p.2| ∈ Icc lo hi :=
    ⟨hl'.trans ht.1, ht.2.trans hL⟩
  have hxyz : |p.1| ∈ Icc lo hi ∧ |p.2| ∈ Icc lo hi ∧ |coordV n p.2| ∈ Icc lo hi := by
    rcases hp with hp | hp
    · obtain ⟨hu,hv,hV⟩ := (hI ε hε).1 p hp
      exact ⟨⟨ht₀.trans hu.1,hu.2.trans huIn⟩,
        ⟨hd'.trans hv.1,hv.2.trans huIn⟩,⟨hdV.trans hV.1,hV.2.trans huV⟩⟩
    · obtain ⟨hu,hv,hV,_⟩ := hS ε hε p hp
      exact ⟨⟨ht₀.trans hu.1,hu.2.trans huIn⟩,
        ⟨hb'.trans hv.1,hv.2.trans hB⟩,⟨hbV.trans hV.1,hV.2.trans hBV⟩⟩
  have h₁ := bncdW_rpow (p := a₁) hlo hxyz.1
  have h₂ := bncdW_rpow (p := a₂) hlo hxyz.2.1
  have h₃ := bncdW_rpow (p := a₃) hlo hxyz.2.2
  have h₄ := bncdW_rpow (p := a₄) hlo ht'
  exact mul_le_mul
    (mul_le_mul (mul_le_mul h₁.2 h₂.2 h₂.1 (hbound a₁).le) h₃.2 h₃.1
      (mul_nonneg (hbound a₁).le (hbound a₂).le))
    h₄.2 h₄.1 (mul_nonneg (mul_nonneg (hbound a₁).le (hbound a₂).le) (hbound a₃).le)

end CriticalCollapse.BnChainB
