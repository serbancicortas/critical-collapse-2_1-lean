module

public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem Geom

/-- RR-64-B1, mixed continuation domains of GT-CONT §2.9. Below the
first-strip cap, the exact union of the physical epsilon Region I and
first strip is the mixed triangle. Both the known Region I part and
the enlarged triangle are compact backward-past domains in any larger
mixed carrier with the same incoming endpoints. -/
theorem firstStrip_compactPastCover {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ (c eps : ℝ), 0 < eps → 3/4 ≤ (cEps c eps)^2 →
      ∀ uIn ∈ Ico (-U) 0, ∀ X : ℝ,
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let RI := regionIEps uIn t c Λ eps
      let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCap}
      vCap ≤ X →
      RI ∪ S = kM uIn t vCap ∧ RI ∩ S = curveEps uIn t c Λ eps ∧
      IsCompact RI ∧ IsCompact (RI ∪ S) ∧
      IsBPast (kM uIn t X) RI ∧ IsBPast (kM uIn t X) (RI ∪ S) := by
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ := one_pos.trans_le hH
  let U := H⁻¹
  refine ⟨U,inv_pos.mpr hH₀,?_⟩
  intro c eps he ha uIn hu X t vCap RI S hX
  let d := cEps c eps
  let vC := vCurveEps c Λ eps
  let K := Riid288.curveK d Λ
  have ht := uEps_neg he
  have ha₀ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hKH : K ≤ H := (firstStrip_curveCoefficient_uniform (eps := eps) hΛ ha).2
  have hvC (x : ℝ) : vC x = -(K*|x|^(d^2+2)) := by
    change vCurveEps c Λ eps x = _
    rw [Eps290.vCurveEps_eq_vCurve,Riid288.vCurve_eq ha₀]
  have hCap : vCap < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hCont : Continuous vC := by
    have Hc : Continuous (fun u : ℝ => -(K*|u|^(d^2+2))) :=
      (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
    exact Hc.congr (fun x => (hvC x).symm)
  have hMono : MonotoneOn vC (Iio 0) := by
    intro x hx y hy hxy
    rw [hvC x,hvC y]
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    rw [abs_of_neg hx,abs_of_neg hy]
    exact neg_le_neg hxy
  have hAbove {x : ℝ} (hx : x ∈ Icc uIn t) : x ≤ vC x := by
    have hx₀ := hx.2.trans_lt ht
    have hSize : |x| ≤ U := by
      rw [abs_of_neg hx₀]
      exact neg_le.mp (hu.1.trans hx.1)
    have hUnit : |x| ≤ 1 := hSize.trans (inv_le_one_of_one_le₀ hH)
    have hPow : |x|^(d^2+1) ≤ |x| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr hx₀.ne) hUnit (show 1 ≤ d^2+1 by linarith)
    have hSmall : K*|x|^(d^2+1) ≤ 1 := calc
      _ ≤ H*H⁻¹ := mul_le_mul hKH (hPow.trans hSize) (by positivity) hH₀.le
      _ = 1 := mul_inv_cancel₀ hH₀.ne'
    rw [hvC,show d^2+2 = (d^2+1)+1 by ring,Real.rpow_add_one (abs_pos.mpr hx₀.ne).ne']
    rw [abs_of_neg hx₀] at hSmall ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hSmall (neg_nonneg.mpr hx₀.le)]
  have hRIcap (p : ℝ × ℝ) (hp : p ∈ RI) : p.2 ≤ vCap :=
    hp.2.2.2.trans (hMono (hp.2.1.trans_lt ht) ht hp.2.1)
  have hCover : RI ∪ S = kM uIn t vCap := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1,hp.2.1,hp.2.2.1,hRIcap p hp⟩
      · exact ⟨hp.1.1,hp.1.2.1,(hAbove ⟨hp.1.1,hp.1.2.1⟩).trans hp.1.2.2.1,hp.2⟩
    · intro hp
      rcases le_total p.2 (vC p.1) with hpI | hpII
      · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,hpI⟩
      · exact Or.inr ⟨⟨hp.1,hp.2.1,hpII,hp.2.2.2.trans hCap.le⟩,hp.2.2.2⟩
  have hMatch : RI ∩ S = curveEps uIn t c Λ eps := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1.1,hp.1.2.1,le_antisymm hp.1.2.2.2 hp.2.1.2.2.1⟩
    · intro hp
      have hle : p.2 ≤ vCap :=
        hp.2.2 ▸ hMono (hp.2.1.trans_lt ht) ht hp.2.1
      exact ⟨⟨hp.1,hp.2.1,hp.2.2 ▸ hAbove ⟨hp.1,hp.2.1⟩,hp.2.2.le⟩,
        ⟨⟨hp.1,hp.2.1,hp.2.2.ge,hle.trans hCap.le⟩,hle⟩⟩
  have hRIclosed : IsClosed RI := by
    change IsClosed {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧ p.1 ≤ p.2 ∧ p.2 ≤ vC p.1}
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd (hCont.comp continuous_fst))))
  have hRIcompact := (isCompact_kM uIn t vCap).of_isClosed_subset hRIclosed
    (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hRIcap p hp⟩)
  refine ⟨hCover,hMatch,hRIcompact,hCover.symm ▸ isCompact_kM uIn t vCap,?_,?_⟩
  · refine ⟨fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,(hRIcap p hp).trans hX⟩,?_⟩
    intro p hp q hq hpq
    exact ⟨hq.1,hq.2.1,hq.2.2.1,hpq.2.trans (hp.2.2.2.trans
      (hMono (hp.2.1.trans_lt ht) (hq.2.1.trans_lt ht) hpq.1))⟩
  · rw [hCover]
    exact ⟨fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩,
      fun p hp q hq hpq => ⟨hq.1,hq.2.1,hq.2.2.1,hpq.2.trans hp.2.2.2⟩⟩

/-- RR-64-B1, source L.1534–1537. A backward-past physical test set,
intersected with the actual first strip, is closed under all the curved
energy regions in the power chart. -/
theorem firstStrip_powerPastStable {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (ha : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    {P G : Set (ℝ × ℝ)} (hG : IsBPast P G) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := F '' (S ∩ G)
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    S ⊆ P →
    ∀ p ∈ T, {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2} ⊆ T := by
  intro t d b β K S F T VC uC hSP p hp q hq
  have hdn := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have ht := uEps_neg he
  have hb : 0 < b := sub_pos.mpr ha₁
  have hn (z : ℝ × ℝ) (hz : z ∈ S) : z.2 < 0 :=
    hz.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hdn ht)
  have hMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha₁
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha₁).2.1
  let Q := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ t ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC t}
  have hEQ : F '' S = Q := firstStripPower_eq_realFirstStrip hΛ hdn ha₁ ht
  obtain ⟨z,hz,rfl⟩ := hp
  have hzF : F z ∈ Q := hEQ ▸ mem_image_of_mem F hz.1
  obtain ⟨x,⟨hx,hxV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hzF
  have hEnd : uC (F z).2 = x :=
    Prio12.strip2B_realFirstStripMatchingTime hK hβ (hx.2.trans_lt ht) hxV
  have hqX : q.1 ∈ Icc (F z).1 x := hEnd ▸ hq.1
  have hqQ : q ∈ Q := ⟨hzF.1.trans hqX.1,hqX.2.trans hx.2,hq.2.1,hq.2.2.trans hzF.2.2.2⟩
  obtain ⟨y,hy,rfl⟩ := hEQ.symm ▸ hqQ
  have hyz : bLe y z := ⟨hqX.1,(hMono.le_iff_le (hn y hy) (hn z hz.1)).mp hq.2.2⟩
  exact mem_image_of_mem F ⟨hy,hG.2 z hz.2 y (hSP hy) hyz⟩

/-- RR-64-B1, GT-CONT §2.9 BS3. The preliminary radius and lapse
estimates imply the mixed continuation majorants on every test subset
of the physical first strip. The lapse majorant is finite because the
first-strip cap is strictly negative. -/
theorem firstStrip_mixedContinuationMajorants {c Λ eps uIn G : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) (hG : 0 ≤ G)
    {T : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ} :
    let a := (cEps c eps)^2
    let t := uEps eps
    let vCap := vCurveEps c Λ eps t
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCap}
    T ⊆ S →
    (∀ p ∈ T, |p.1|/4 ≤ r p ∧ Ω p ≤ G*|p.1|^a*|p.2|^(-a)) →
    ∀ p ∈ T, (p.2-p.1)/4 ≤ r p ∧ Ω p ≤ G*|uIn|^a*|vCap|^(-a) := by
  intro a t vCap S hTS hApprox p hp
  have hStrip := hTS hp
  have ht := uEps_neg he
  have hCap := vCurveEps_neg c Λ eps t hΛ hd ht
  have hu := hStrip.1.2.1.trans_lt ht
  have hv := hStrip.2.trans_lt hCap
  have hU : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg (hStrip.1.1.trans_lt hu)]
    exact neg_le_neg hStrip.1.1
  have hV : |vCap| ≤ |p.2| := by
    rw [abs_of_neg hCap,abs_of_neg hv]
    exact neg_le_neg hStrip.2
  refine ⟨?_,(hApprox p hp).2.trans ?_⟩
  · have H := (hApprox p hp).1
    rw [abs_of_neg hu] at H
    linarith only [H,hv.le]
  · have huPow := Real.rpow_le_rpow (abs_nonneg p.1) hU (sq_nonneg (cEps c eps))
    have hvPow := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hCap.ne) hV
      (neg_nonpos.mpr (sq_nonneg (cEps c eps)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left huPow hG) hvPow (by positivity) (by positivity)

end CriticalCollapse.EpsChainB
