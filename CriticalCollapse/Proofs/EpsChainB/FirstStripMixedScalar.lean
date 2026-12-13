module

public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.RiiOwnerB.MixedScalarBound

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 4.2 (WM): the scalar matching-curve weight has a
Lambda-only bound on the literal real-power first strip. This comparison
uses the actual strip image and does not assume an extra curve relation. -/
theorem firstStripPower_scalarCurveWeight_uniform {c Λ eps uIn uE : ℝ}
    (hΛ : Λ < 0) (ha : 3/4 ≤ (cEps c eps)^2) (ha1 : (cEps c eps)^2 < 1)
    (huIn : -1 ≤ uIn) (huE : uE < 0) {q : ℝ × ℝ}
    (hq : q ∈ (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-(cEps c eps)^2) z.2)) ''
      {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}) :
    |q.2|^(1/(2*(1-(cEps c eps)^2)))*|q.1|^(-(1/2):ℝ) ≤ (max 1 (|Λ|^2))^2 := by
  have hw := firstStripPower_scalarWeight_uniform hΛ ha ha1 huIn huE hq
  have hc : cEps c eps ≠ 0 := by
    intro hh
    have : 3/4 ≤ (0:ℝ) := by simpa only [hh,zero_pow (by norm_num : 2 ≠ 0)] using ha
    norm_num at this
  rw [firstStripPower_eq_realFirstStrip hΛ hc ha1 huE] at hq
  let a := (cEps c eps)^2
  let m := 1/(2*(1-a))
  let K := (curveCoeffEps c Λ eps)^(1-a)
  let H := max 1 (|Λ|^2)
  obtain ⟨hK,hKH⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  have hu0 : q.1 < 0 := hq.2.1.trans_lt huE
  have hx : 0 < |q.1| := abs_pos.mpr hu0.ne
  have hx1 : |q.1| ≤ 1 := by rw [abs_of_neg hu0]; linarith [hq.1]
  have hβ : 0 ≤ 2-alphaEps c eps := by
    have hh := mul_pos (sub_pos.mpr ha1) (show 0 < (cEps c eps)^2+2 by positivity)
    unfold alphaEps
    nlinarith only [hh]
  have hv0 : q.2 < 0 := hq.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) _)))
  have hvH : |q.2| ≤ H := by
    have hv : |q.2| ≤ K*|q.1|^(2-alphaEps c eps) := by
      rw [abs_of_neg hv0]
      linarith [hq.2.2.1]
    apply hv.trans
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.le hx1 hβ) hK.le).trans
      (by simpa only [mul_one] using hKH)
  have he : |q.2|^m*|q.1|^(-(1/2):ℝ) =
      |q.2| * (|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)) := by
    calc
      _ = |q.2|^(1+(m-1))*|q.1|^(-(1/2):ℝ) := by congr 2; ring
      _ = (|q.2|^(1:ℝ)*|q.2|^(m-1))*|q.1|^(-(1/2):ℝ) := by
        rw [Real.rpow_add (abs_pos.mpr hv0.ne)]
      _ = _ := by rw [Real.rpow_one]; ring
  rw [he]
  exact (mul_le_mul hvH hw (by positivity) (show 0 ≤ H by positivity)).trans_eq
    (by ring)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1 (B1-phi), RR64B-CLOSE section 4.2: the mixed scalar row follows
from the actual primitive scalar equation, the two first scalar rows and
the C0 radius rows, uniformly for real n_epsilon. Its curve-power input
is derived internally on the literal source image. Actual existence and
the numerical first-order inputs remain obligations of the full node. -/
theorem firstStripPower_mixedScalar_uniform
    (c Λ M P Q : ℝ) (hΛ : Λ < 0)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      let m := 1/(2*(1-a))
      3/4 ≤ a → a < 1 → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uE < 0 → ∀ O R Φ : ℝ × ℝ → ℝ,
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) ''
        {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      IsDoubleNullSolution 2 Λ E O R Φ →
      (∀ q ∈ E, |q.1|/4 ≤ R q ∧ |partialU E R q| ≤ M ∧
        |partialV E R q| ≤ M*(|q.1|^(a+2)+|q.2|^(2*m-1)) ∧
        |partialU E Φ q-cEps c eps/(|q.1|)| ≤ P*|q.1|^(1-a*(a+1)) ∧
        |partialV E Φ q| ≤ Q*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1))) →
      ∀ q ∈ E, |partialU E (partialV E Φ) q| ≤
        B*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) := by
  let H := max 1 (|Λ|^2)
  let B := 2*M*(Q+(1+P)*(1+H^2))+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro eps a m ha ha1 uIn uE huIn huE O R Φ E hsol hrows q hq
  have hc : cEps c eps ≠ 0 := by
    intro hh
    have : 3/4 ≤ (0:ℝ) := by simpa only [a,hh,zero_pow (by norm_num : 2 ≠ 0)] using ha
    norm_num at this
  have hg := hq
  dsimp only [E,a] at hg
  rw [firstStripPower_eq_realFirstStrip hΛ hc ha1 huE] at hg
  have hu0 : q.1 < 0 := hg.2.1.trans_lt huE
  have hx : 0 < |q.1| := abs_pos.mpr hu0.ne
  have hx1 : |q.1| ≤ 1 := by rw [abs_of_neg hu0]; linarith [hg.1]
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  have hv0 : q.2 < 0 := hg.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) _)))
  have hα : a*(a+1) ≤ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ a+2 by linarith)
    nlinarith only [hh]
  have hce : |cEps c eps| ≤ 1 := abs_le.mpr ⟨by dsimp [a] at ha1; nlinarith,
    by dsimp [a] at ha1; nlinarith⟩
  have hpu := RiiOwnerB.duPhi_bound_of_asymptotic hx hx1 hce hα hP
    (hrows q hq).2.2.2.1
  have hcurve := firstStripPower_scalarCurveWeight_uniform hΛ ha ha1 huIn huE hq
  have hw := (hsol.2.2.2.2.2.2 q hq).1
  have hmix := RiiOwnerB.mixedScalar_pointwise_bound hx (abs_pos.mpr hv0.ne)
    hM (show 0 ≤ 1+P by positivity) (sq_nonneg H) (hrows q hq).1
    (hrows q hq).2.1 (hrows q hq).2.2.1 hpu (hrows q hq).2.2.2.2 hcurve
    (by simpa only [neg_mul] using hw)
  apply hmix.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [B]
  linarith

end CriticalCollapse.EpsChainB
