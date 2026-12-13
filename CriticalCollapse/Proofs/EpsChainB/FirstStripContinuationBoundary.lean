module

public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem

/-- RR-64-B1, mixed bootstrap boundary (GT-CONT §2.9). For a nondegenerate
incoming interval, the closure of the enlarged physical region minus the
known Region I part is the closed first strip. Its points lie strictly above
the centre, so initial bootstrap values there are needed only on the
matching curve. -/
theorem firstStrip_continuationBoundary {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ (c eps : ℝ), 0 < eps → 3/4 ≤ (cEps c eps)^2 →
      ∀ uIn ∈ Ico (-U) 0,
      let t := uEps eps
      let RI := regionIEps uIn t c Λ eps
      let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
      uIn < t →
      closure ((RI ∪ S) \ RI) = S ∧
      (∀ p ∈ S, p.1 < p.2) := by
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ := one_pos.trans_le hH
  let U := (2*H)⁻¹
  refine ⟨U,inv_pos.mpr (by positivity),?_⟩
  intro c eps he ha uIn hu t RI S hIn
  let d := cEps c eps
  let vC := vCurveEps c Λ eps
  let K := Riid288.curveK d Λ
  have ht := uEps_neg he
  have ha₀ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hKH : K ≤ H := (firstStrip_curveCoefficient_uniform (eps := eps) hΛ ha).2
  have hvC (x : ℝ) : vC x = -(K*|x|^(d^2+2)) := by
    change vCurveEps c Λ eps x = _
    rw [Eps290.vCurveEps_eq_vCurve,Riid288.vCurve_eq ha₀]
  have hCap : vC t < 0 := vCurveEps_neg c Λ eps t hΛ (sq_pos_iff.mp ha₀) ht
  have hCont : Continuous vC :=
    ((continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d^2+2 by positivity)))).neg).congr (fun x => (hvC x).symm)
  have hMono : StrictMonoOn vC (Iio (0:ℝ)) := by
    intro x hx y hy hxy
    rw [hvC x,hvC y]
    apply neg_lt_neg
    apply mul_lt_mul_of_pos_left _ hK
    apply Real.rpow_lt_rpow (abs_nonneg _) _ (by positivity)
    rw [abs_of_neg (show y < 0 from hy),abs_of_neg (show x < 0 from hx)]
    exact neg_lt_neg hxy
  have hAbove {x : ℝ} (hx : x ∈ Icc uIn t) : x < vC x := by
    have hx₀ := hx.2.trans_lt ht
    have hSize : |x| ≤ U := by
      rw [abs_of_neg hx₀]
      exact neg_le.mp (hu.1.trans hx.1)
    have hUnit : |x| ≤ 1 :=
      hSize.trans (inv_le_one_of_one_le₀ (by linarith only [hH] : 1 ≤ 2*H))
    have hPow : |x|^(d^2+1) ≤ |x| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr hx₀.ne) hUnit (show 1 ≤ d^2+1 by linarith)
    have hSmall : K*|x|^(d^2+1) < 1 := calc
      _ ≤ H*U := mul_le_mul hKH (hPow.trans hSize) (by positivity) hH₀.le
      _ = 1/2 := by dsimp only [U]; field_simp [hH₀.ne']
      _ < _ := by norm_num
    rw [hvC,show d^2+2 = (d^2+1)+1 by ring,Real.rpow_add_one (abs_pos.mpr hx₀.ne).ne']
    have hs := mul_lt_mul_of_pos_right hSmall (abs_pos.mpr hx₀.ne)
    rw [abs_of_neg hx₀] at hs ⊢
    nlinarith only [hs]
  have hForm : S = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧ vC p.1 ≤ p.2 ∧ p.2 ≤ vC t} := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩,
      fun hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hCap.le⟩,hp.2.2.2⟩⟩
  have hClosed : IsClosed S := by
    rw [hForm]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (hCont.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hOutside (p : ℝ × ℝ) (hp : p ∈ S) (hStrict : vC p.1 < p.2) :
      p ∈ (RI ∪ S) \ RI :=
    ⟨Or.inr hp,fun h => (not_le_of_gt hStrict) h.2.2.2⟩
  refine ⟨le_antisymm (closure_minimal (fun p hp => hp.1.resolve_left hp.2) hClosed) ?_,
    fun p hp => (hAbove ⟨hp.1.1,hp.1.2.1⟩).trans_le hp.1.2.2.1⟩
  intro p hp
  have hp' := hForm ▸ hp
  have hp₀ := hp'.2.1.trans_lt ht
  by_cases hStrict : vC p.1 < p.2
  · exact subset_closure (hOutside p hp hStrict)
  rw [Metric.mem_closure_iff]
  intro δ hδ
  by_cases hLeft : uIn < p.1
  · let e := min (δ/2) ((p.1-uIn)/2)
    have he₀ : 0 < e := lt_min (by positivity) (by linarith)
    have heδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
    have heu : e ≤ (p.1-uIn)/2 := min_le_right _ _
    have hlt : vC (p.1-e) < p.2 :=
      (hMono (show p.1-e < 0 by linarith) hp₀ (by linarith)).trans_le hp'.2.2.1
    refine ⟨(p.1-e,p.2),hOutside _ (hForm.symm ▸
      ⟨by linarith,by linarith [hp'.2.1],hlt.le,hp'.2.2.2⟩) hlt,?_⟩
    rw [dist_comm,Prod.dist_eq]
    simp only [Real.dist_eq,sub_self,abs_zero]
    rw [show p.1-e-p.1 = -e by ring,abs_neg,abs_of_pos he₀,max_eq_left he₀.le]
    exact heδ
  · have hEq : p.1 = uIn := le_antisymm (le_of_not_gt hLeft) hp'.1
    have hOn : p.2 = vC p.1 := le_antisymm (le_of_not_gt hStrict) hp'.2.2.1
    have hRoom : p.2 < vC t := by
      rw [hOn,hEq]
      exact hMono (hIn.trans ht) ht hIn
    let e := min (δ/2) ((vC t-p.2)/2)
    have he₀ : 0 < e := lt_min (by positivity) (by linarith)
    have heδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
    have hev : e ≤ (vC t-p.2)/2 := min_le_right _ _
    have hlt : vC p.1 < p.2+e := by linarith
    refine ⟨(p.1,p.2+e),hOutside _ (hForm.symm ▸
      ⟨hp'.1,hp'.2.1,hlt.le,by linarith⟩) hlt,?_⟩
    rw [dist_comm,Prod.dist_eq]
    simp only [Real.dist_eq,sub_self,abs_zero]
    rw [show p.2+e-p.2 = e by ring,abs_of_pos he₀,max_eq_right he₀.le]
    exact heδ

end CriticalCollapse.EpsChainB
