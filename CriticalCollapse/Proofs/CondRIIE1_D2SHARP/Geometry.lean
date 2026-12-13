module

public import CriticalCollapse.Proofs.O2Chain.D2BackgroundSegment
public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RiiEps.RetainedCharacteristic

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData B0 O2Chain

private theorem d2sharp_strip_eq {c L uIn e : ℝ}
    (hL : L < 0) (he : 0 < e) (hc : cEps c e ≠ 0) :
    RrChainC.firstStrip c L uIn e = O2Chain.firstStrip c L uIn e := by
  have hcurve (u : ℝ) : vCurveEps c L e u = vCurve ((1-e)*c) L u := by
    simp only [vCurveEps, zEps, alphaEps, cEps, vCurve, zC, alphaC, neg_mul,
      Real.rpow_eq_pow]
  have hcap : vCurveEps c L e (uEps e) < 0 :=
    vCurveEps_neg c L e _ hL hc (uEps_neg he)
  ext p
  change (uIn ≤ p.1 ∧ p.1 ≤ uEps e ∧ vCurveEps c L e p.1 ≤ p.2 ∧ p.2 ≤ 0) ∧
      p.2 ≤ vCurveEps c L e (uEps e) ↔ _
  constructor
  · rintro ⟨⟨hIn, hu, hlo, _⟩, hhi⟩
    exact ⟨hIn, hu.trans_lt (uEps_neg he),
      by simpa only [hcurve] using hlo, by simpa only [hcurve] using hhi⟩
  · rintro ⟨hIn, hu, hlo, hhi⟩
    rw [← hcurve] at hlo hhi
    have hce : 0 < ((1-e)*c)^2 := sq_pos_of_ne_zero hc
    have hEnd : p.1 ≤ uEps e := by
      by_contra! hlt
      have hh := o2Mj_curveMonotone hce hL (uEps_neg he).le hu.le hlt
      change vCurve ((1-e)*c) L (uEps e) < vCurve ((1-e)*c) L p.1 at hh
      rw [← hcurve, ← hcurve] at hh
      exact hh.not_ge (hlo.trans hhi)
    exact ⟨⟨hIn,hEnd,hlo,(hhi.trans_lt hcap).le⟩,hhi⟩

/-- Fixed characteristic, endpoint power comparisons, and interior approximation on
the same first strip that occurs in the D2SHARP contract. -/
theorem d2sharp_characteristic {n : ℕ} (hn : 4 ≤ n) {L : ℝ} (hL : L < 0) :
    ∃ U > 0, ∃ K > 0, ∃ k > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ e ∈ Ioo 0 (min (1/2 : ℝ) (eps1 uIn)),
      let c := b0c n
      let S := RrChainC.firstStrip c L uIn e
      let β := (c^2+2)/(2*(n : ℝ))
      S ⊆ closure (interior S) ∧
      ∀ p ∈ S,
        let b := uCurve (cEps c e) L p.2
        let W := |b0Vchart n p.2|
        p ∈ b0D uIn ∧ p.1 < 0 ∧ |p.1| ≤ 1 ∧
        b ∈ Icc p.1 (uEps e) ∧ b < 0 ∧
        vCurve (cEps c e) L b = p.2 ∧
        (∀ t ∈ Icc p.1 b, (t,p.2) ∈ S) ∧ 0 < W ∧ W ≤ 1 ∧
        W ≤ K*|b|^β ∧ W ≤ K*|p.1|^β ∧
        k*W^(2*(n : ℝ)/(c^2+2)) ≤ |b| := by
  let c := b0c n
  have hc := b0Par_c_sq n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨UG,hUG,HG⟩ := o2C2w_stripGeometry n hn c L hL hc
  obtain ⟨US,hUS,k,hk,HS⟩ := o2D2_matchingSegment n hn c L hL hc
  obtain ⟨UI,hUI,_,HI⟩ := o2D2_firstStripClosure n hn c L hL hc
  obtain ⟨_,_,C,hC,HC⟩ := o2RiL1_matchingComparability n hn c L hL hc
  let U := min UG (min US UI)
  let K := C^(1/(2*(n : ℝ)))
  refine ⟨U,lt_min hUG (lt_min hUS hUI),K,Real.rpow_pos_of_pos hC _,k,hk,?_⟩
  intro uIn huIn e he c' S β
  have cone {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg hZ).trans huIn.1,huIn.2⟩
  have heHalf : e ∈ Ioc 0 (1/2 : ℝ) := ⟨he.1,
    (he.2.trans_le (min_le_left _ _)).le⟩
  have hcE : cEps c e ≠ 0 :=
    mul_ne_zero (by linarith only [heHalf.2]) (b0Par_c_pos n hn).ne'
  have hS : S = O2Chain.firstStrip c L uIn e := d2sharp_strip_eq hL he.1 hcE
  refine ⟨by rw [hS]; exact HI uIn (cone (by dsimp [U]; simp)) e he,?_⟩
  intro p hp b W
  have hp' := hS ▸ hp
  obtain ⟨hu,hv,hvu,hx⟩ := HG uIn (cone (min_le_left _ _)) e heHalf p hp'
  obtain ⟨hb,hb0,hInv,hSeg,hW,hW1,hLower⟩ :=
    HS uIn (cone (by dsimp [U]; simp)) e heHalf p hp'
  change b ∈ Icc p.1 (uEps e) at hb
  change b < 0 at hb0
  change vCurve ((1-e)*c) L b = p.2 at hInv
  have hu0 : p.1 < 0 := hu.2.trans_lt (uEps_neg he.1)
  have hb1 : |b| ≤ |p.1| := by
    rw [abs_of_neg hb0,abs_of_neg hu0]
    exact neg_le_neg hb.1
  have hvu' : p.1 ≤ p.2 := by
    rw [abs_of_neg hv, abs_of_neg hu0] at hvu
    linarith only [hvu]
  have hComp := (HC e heHalf b hb0 hb.2 (hb1.trans hx)).2
  change |vCurve ((1-e)*c) L b| ≤ _ at hComp
  rw [hInv] at hComp
  have hWb : W ≤ K*|b|^β := by
    change |- |p.2|^(1/(2*(n : ℝ)))| ≤ _
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hh := Real.rpow_le_rpow (abs_nonneg _) hComp
      (by positivity : 0 ≤ 1/(2*(n : ℝ)))
    rwa [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (abs_nonneg b),
      mul_one_div] at hh
  exact ⟨⟨hu.1,hvu',hv⟩,hu0,hx,hb,hb0,hInv,
    fun t ht => hS.symm ▸ hSeg t ht,hW,hW1,hWb,
    hWb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg b) hb1 (by dsimp [β]; positivity))
      (Real.rpow_nonneg hC.le _)),hLower⟩

end CriticalCollapse.Cond
