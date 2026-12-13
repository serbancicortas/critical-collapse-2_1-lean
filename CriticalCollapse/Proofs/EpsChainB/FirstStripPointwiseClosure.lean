module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripLapse
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.EpsChainB.FirstStripIncomingRadius
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1, RR64B-CLOSE sections 4.1--4.5: the actual scalar asymptotic,
outgoing scalar row and matching-curve lapse/radius data imply the incoming
scalar, outgoing scalar, incoming lapse and incoming second-radius bounds
on the literal source power image, with one constant before epsilon,
both cone endpoints and all fields. The lapse estimate is derived from
the primitive equation, discharging its input to the second-radius
transport component. Actual perturbed-data existence and the numerical
scalar/C0/curve rows remain obligations, so this is an analytic component
and does not claim the full RR-64-B1 or the existence root. -/
theorem firstStripPower_pointwiseClosure_uniform
    (c Λ C M P Q T S : ℝ) (hΛ : Λ < 0)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hT : 0 ≤ T) (hS : 0 ≤ S) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      3/4 ≤ a → a < 1 → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uIn < uE → uE < 0 → ∀ O R Φ : ℝ × ℝ → ℝ,
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) ''
        {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      IsDoubleNullSolution 2 Λ E O R Φ →
      (∀ q ∈ E, |O q| ≤ C*|q.1|^a ∧ |R q| ≤ |q.1| ∧
        |partialU E R q| ≤ M ∧
        |partialU E Φ q-cEps c eps/(|q.1|)| ≤ P*|q.1|^(1-a*(a+1)) ∧
        |partialV E Φ q| ≤ Q*(|q.2|^(1/(2*(1-a))-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1))) →
      (∀ u ∈ Icc uIn uE,
        |partialU E (fun z => Real.log (O z))
          (u,negativePowerChart (1-a) (vCurveEps c Λ eps u))| ≤ T*|u|^(-1:ℝ) ∧
        |partialU E (partialU E R)
          (u,negativePowerChart (1-a) (vCurveEps c Λ eps u))| ≤ S*|u|) →
      ∀ q ∈ E,
        |partialU E Φ q| ≤ B*|q.1|^(-1:ℝ) ∧
        |partialV E Φ q| ≤ B ∧
        |partialU E (fun z => Real.log (O z)) q| ≤ B*|q.1|^(-1:ℝ) ∧
        |partialU E (partialU E R) q| ≤ B*|q.1| := by
  let Kmax := max 1 (|Λ|^2)
  let Pu := 1+P
  let Pv := Q*(Kmax+1)
  let G := |Λ|/2*C+Pu*Pv
  let L := T+G*Kmax
  have hKm : 0 ≤ Kmax := le_trans (by norm_num) (le_max_left _ _)
  have hPu : 0 ≤ Pu := by dsimp [Pu]; positivity
  have hPv : 0 ≤ Pv := by dsimp [Pv]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨B₀,hB₀,HB₀⟩ := firstStripPower_incomingRadius_uniform c Λ C L M S
    hΛ hC hL hM hS
  let B := B₀+L+Pu+Pv+1
  have hB : 0 < B := by dsimp [B]; linarith
  have hBB₀ : B₀ ≤ B := by dsimp [B]; linarith
  have hBL : L ≤ B := by dsimp [B]; linarith
  have hBPu : Pu ≤ B := by dsimp [B]; linarith
  have hBPv : Pv ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro eps a ha ha1 uIn uE huIn hu huE O R Φ E hsol hrows htrace
  have hc : cEps c eps ≠ 0 := by
    intro hh
    have : 3/4 ≤ (0:ℝ) := by simpa only [a,hh,zero_pow (by norm_num : 2 ≠ 0)] using ha
    norm_num at this
  have hα : a*(a+1) ≤ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ a+2 by linarith)
    nlinarith only [hh]
  have hce : |cEps c eps| ≤ 1 := abs_le.mpr ⟨by dsimp [a] at ha1; nlinarith,
    by dsimp [a] at ha1; nlinarith⟩
  have he : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -((curveCoeffEps c Λ eps)^(1-a)*|q.1|^(2-a*(a+1))) ≤ q.2 ∧
        q.2 ≤ -((curveCoeffEps c Λ eps)^(1-a)*|uE|^(2-a*(a+1)))} :=
    firstStripPower_eq_realFirstStrip hΛ hc ha1 huE
  have hX (q : ℝ × ℝ) (hq : q ∈ E) : 0 < |q.1| ∧ |q.1| ≤ 1 := by
    rw [he] at hq
    have hq0 := hq.2.1.trans_lt huE
    refine ⟨abs_pos.mpr hq0.ne,?_⟩
    rw [abs_of_neg hq0]
    linarith [hq.1]
  have hPU : ∀ q ∈ E, |partialU E Φ q| ≤ Pu*|q.1|^(-1:ℝ) := by
    intro q hq
    exact RiiOwnerB.duPhi_bound_of_asymptotic (hX q hq).1 (hX q hq).2 hce hα hP
      (hrows q hq).2.2.2.1
  have hPV : ∀ q ∈ E, |partialV E Φ q| ≤ Pv := by
    intro q hq
    have hw := firstStripPower_scalarWeight_uniform hΛ ha ha1 huIn huE hq
    have hx := Real.rpow_le_one (hX q hq).1.le (hX q hq).2
      (show 0 ≤ a+1 by linarith)
    exact (hrows q hq).2.2.2.2 |>.trans
      (mul_le_mul_of_nonneg_left (add_le_add hw hx) hQ)
  have hLU : ∀ q ∈ E, |partialU E (fun z => Real.log (O z)) q| ≤ L*|q.1|^(-1:ℝ) := by
    obtain ⟨hK,hKb⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
    have hβ : 0 < 2-a*(a+1) := by
      have hh := mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith)
      nlinarith only [hh]
    have hβ1 : 2-a*(a+1) ≤ 1 := by
      have hh := mul_nonneg (show 0 ≤ a-3/4 by linarith) (show 0 ≤ a+7/4 by linarith)
      nlinarith only [hh]
    rw [he] at hsol hrows hPU hPV htrace ⊢
    have ht := fun u hu => (htrace u hu).1
    simp only [a,firstStripPower_matchingCurve hΛ hc] at ht
    have HL := realFirstStrip_incomingLapse_bound (show 0 ≤ a by linarith)
      hβ hβ1 huIn hu huE hK hC hPu hPv hsol (fun q hq => (hrows q hq).1) hPU hPV ht
    intro q hq
    apply (HL q hq).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
    change T+G*(curveCoeffEps c Λ eps)^(1-a) ≤ L
    dsimp [L]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hKb hG)
  have hRUU := HB₀ eps ha ha1 uIn uE huIn hu huE O R Φ hsol
    (fun q hq => ⟨(hrows q hq).1,(hrows q hq).2.1,(hrows q hq).2.2.1,hLU q hq⟩)
    (fun u hu => (htrace u hu).2)
  intro q hq
  exact ⟨(hPU q hq).trans (mul_le_mul_of_nonneg_right hBPu (by positivity)),
    (hPV q hq).trans hBPv,
    (hLU q hq).trans (mul_le_mul_of_nonneg_right hBL (by positivity)),
    (hRUU q hq).trans (mul_le_mul_of_nonneg_right hBB₀ (abs_nonneg _))⟩

end CriticalCollapse.EpsChainB
