module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseIntegral

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 4.4 (B1-Omega-V): the primitive lapse wave equation
propagates the corrected outgoing lapse derivative from the actual moving
curve endpoint. The source correction h-hat-1 depends only on V and
therefore cancels from the transport. Its size is not silently discarded.
The numerical source and trace rows are analytic component inputs. -/
theorem realFirstStrip_outgoingLapse_bound
    {a m β Λ uIn uE K C P Q T : ℝ} {O R Φ : ℝ × ℝ → ℝ} {h₁ : ℝ → ℝ}
    (ha : 0 ≤ a) (hβ : 0 < β) (huE : uE < 0) (hK : 0 < K)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hT : 0 ≤ T)
    (hsol : IsDoubleNullSolution 2 Λ
      {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)} O R Φ)
    (hrows : ∀ q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)},
      |O q| ≤ C*|q.1|^a ∧
      |partialU {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)} Φ q| ≤ P*|q.1|^(-1:ℝ) ∧
      |partialV {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)} Φ q| ≤
        Q*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)))
    {q : ℝ × ℝ} {s : ℝ}
    (hq : q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    (hs : s ∈ Icc q.1 uE) (he : -(K*|s|^β) = q.2)
    (htrace : |partialV {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)}
        (fun z => Real.log (O z)) (s,q.2)-h₁ q.2| ≤
          T*|q.2|^(m-1)*|s|^(-(1/2):ℝ)) :
    |partialV {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)}
        (fun z => Real.log (O z)) q-h₁ q.2| +
      |partialV {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)}
        (fun z => Real.log (O z)) (s,q.2)-h₁ q.2| ≤
      (2*T+2*(|Λ|/2*C+P*Q))*(|q.1|^(a+1)+|q.2|^(m-1)*|s|^(-(1/2):ℝ)) := by
  let D := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
    -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)}
  have hseg := realFirstStrip_horizontal huE hK hβ hq hs he
  have hform := RiiOwnerB.lapse_partialV_integral hsol hs.1 hseg.2
  have hcorrected : partialV D (fun z => Real.log (O z)) q-h₁ q.2 =
      (partialV D (fun z => Real.log (O z)) (s,q.2)-h₁ q.2) +
        ∫ t in s..q.1, (Λ/2)*O (t,q.2)-partialU D Φ (t,q.2)*partialV D Φ (t,q.2) := by
    have hh : (q.1,q.2) = q := Prod.eta q
    rw [hh] at hform
    linarith only [hform]
  apply RiiOwnerB.outgoing_lapse_integral_bound hs.1 hseg.1 ha (abs_nonneg _) hT
    (show 0 ≤ |Λ|/2*C+P*Q by positivity) hcorrected htrace
  intro t ht
  have htD := hseg.2 t ht
  have ht0 : t < 0 := ht.2.trans_lt hseg.1
  have hh := RiiOwnerB.outgoing_lapse_pointwise_majorant (Λ := Λ) (abs_pos.mpr ht0.ne)
    (abs_nonneg q.2) hC hP hQ (hrows (t,q.2) htD).1
    (hrows (t,q.2) htD).2.1 (hrows (t,q.2) htD).2.2
  simpa only [abs_of_neg ht0] using hh

end CriticalCollapse.EpsChainB
