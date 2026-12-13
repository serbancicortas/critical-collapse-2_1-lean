module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripMixedScalar
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise
public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §4.2 (B1-phi): real-exponent outgoing scalar transport on the
literal first-strip image. The weighted matching trace is propagated from
the actual unique moving endpoint. The C0 radius rows and scalar trace
are analytic inputs to this component. -/
theorem firstStripPower_outgoingScalar_uniform
    (c Λ M P T : ℝ) (hΛ : Λ < 0) (hM : 0 ≤ M) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      let m := 1/(2*(1-a))
      3/4 ≤ a → a < 1 → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uE < 0 → ∀ O R Φ : ℝ × ℝ → ℝ,
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) ''
        {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      IsDoubleNullSolution 2 Λ E O R Φ →
      (∀ q ∈ E, |q.1|/4 ≤ R q ∧
        |partialV E R q| ≤ M*(|q.1|^(a+2)+|q.2|^(2*m-1)) ∧
        |partialU E Φ q| ≤ P*|q.1|^(-1:ℝ)) →
      (∀ u ∈ Icc uIn uE,
        let V := negativePowerChart (1-a) (vCurveEps c Λ eps u)
        |Real.sqrt (R (u,V))*partialV E Φ (u,V)| ≤ T*|V|^(m-1)) →
      ∀ q ∈ E, |partialV E Φ q| ≤
        B*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) := by
  let H := max 1 (|Λ|^2)
  let B := 2*(T+M*P+2*(M*P)*H^2)+1
  have hH : 0 ≤ H := le_trans zero_le_one (le_max_left _ _)
  have hB : 0 < B := by
    dsimp [B]
    have hh : 0 ≤ 2*(T+M*P+2*(M*P)*H^2) := by positivity
    linarith
  refine ⟨B,hB,?_⟩
  intro eps a m ha ha1 uIn uE huIn huE O R Φ E hsol hrows htrace q hq
  have hc : cEps c eps ≠ 0 := by
    intro hz
    have : (3/4:ℝ) ≤ 0 := by simpa [a,hz] using ha
    norm_num at this
  let K := (curveCoeffEps c Λ eps)^(1-a)
  let β := 2-a*(a+1)
  let D := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧ -(K*|z.1|^β) ≤ z.2 ∧
    z.2 ≤ -(K*|uE|^β)}
  have hD : E = D := firstStripPower_eq_realFirstStrip hΛ hc ha1 huE
  have hβ : 0 < β := by
    dsimp [β]
    nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith)]
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  have hqD : q ∈ D := hD ▸ hq
  obtain ⟨s,⟨hs,he⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hqD
  obtain ⟨hs0,hsegD⟩ := realFirstStrip_horizontal huE hK hβ hqD hs he
  have hseg : ∀ t ∈ Icc q.1 s, (t,q.2) ∈ E := by
    rw [hD]
    exact hsegD
  have hq0 : q.1 < 0 := hs.1.trans_lt hs0
  have hV0 : q.2 < 0 := by
    rw [← he]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne) _))
  have hX := abs_pos.mpr hq0.ne
  have hY := abs_pos.mpr hV0.ne
  have hsE : (s,q.2) ∈ E := hseg s ⟨hs.1,le_rfl⟩
  have hsTrace := htrace s ⟨hqD.1.trans hs.1,hs.2⟩
  have hvCurve : negativePowerChart (1-a) (vCurveEps c Λ eps s) = q.2 :=
    (firstStripPower_matchingCurve hΛ hc s).trans he
  dsimp only at hsTrace
  rw [hvCurve] at hsTrace
  have hcurve : |q.2|^m*|s|^(-(1/2):ℝ) ≤ H^2 :=
    firstStripPower_scalarCurveWeight_uniform hΛ ha ha1 huIn huE hsE
  have htransport := RiiOwnerB.weightedWave_integral hsol hs.1 hseg (by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs0
    exact (div_pos (abs_pos.mpr ht0.ne) (by norm_num : (0:ℝ) < 4)).trans_le
      (hrows _ (hseg t ht)).1)
  rw [Prod.eta q] at htransport
  have hQ : 0 ≤ T+M*P/(a+3/2)+2*(M*P)*H^2 := by positivity
  have hw := RiiOwnerB.dvPhi_weighted_firstBound hs.1 hs0 hY
    (show 0 ≤ a by linarith) hT (mul_nonneg hM hP) (sq_nonneg H)
    htransport hsTrace (by
      intro t ht
      have ht0 : t < 0 := ht.2.trans_lt hs0
      obtain ⟨hr,hrv,hpu⟩ := hrows _ (hseg t ht)
      simpa only [abs_of_neg ht0] using
        RiiOwnerB.dvPhi_integrand_bound (abs_pos.mpr ht0.ne) hY hr hM hrv hpu) hcurve
  have hp := RiiOwnerB.dvPhi_unweight hX hY (hrows q hq).1 hQ hw
  have hden : 0 < a+3/2 := by linarith
  have hratio : M*P/(a+3/2) ≤ M*P := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg (mul_nonneg hM hP) (show 0 ≤ a+3/2-1 by linarith)]
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [B]
  linarith only [hratio]

end CriticalCollapse.EpsChainB
