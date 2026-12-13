module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1): the
two actual within-interval chain rules for H composed with the real
outgoing power coordinate. Every first/second coordinate term is kept. -/
theorem rrF1ChDef_powerAnomalyJets {m : ℝ} {I J : Set ℝ}
    {H h1 h2 : ℝ → ℝ} {V : ℝ} (hV : V < 0)
    (hmap : MapsTo (outgoingPowerInverse m) J I)
    (hdH : HasDerivWithinAt H (h1 (outgoingPowerInverse m V)) I (outgoingPowerInverse m V))
    (hdh : HasDerivWithinAt h1 (h2 (outgoingPowerInverse m V)) I (outgoingPowerInverse m V)) :
    let v := outgoingPowerInverse m
    let j := fun W : ℝ => 2*m*(-W)^(2*m-1)
    let j2 := fun W : ℝ => -(2*m)*(2*m-1)*(-W)^(2*m-2)
    HasDerivWithinAt (H ∘ v) (j V*h1 (v V)) J V ∧
    HasDerivWithinAt (fun W => j W*h1 (v W))
      (j2 V*h1 (v V)+(j V)^2*h2 (v V)) J V := by
  intro v j j2
  obtain ⟨hv,hj⟩ := rrF1ChDef_powerInverseJets (m := m) hV
  have hfirst := hdH.comp V hv.hasDerivWithinAt hmap
  have hsecond := hj.hasDerivWithinAt.mul (hdh.comp V hv.hasDerivWithinAt hmap)
  change HasDerivWithinAt (fun W => j W*h1 (v W))
    (j2 V*h1 (v V)+j V*(h2 (v V)*j V)) J V at hsecond
  constructor
  · convert hfirst using 1
    ring
  · convert hsecond using 1
    ring

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1): both
chain rules give actual first and iterated second within-interval
derivatives, rather than independently supplied jet symbols. -/
theorem rrF1ChDef_powerAnomalyDerivatives {m a b A B : ℝ}
    {H h1 h2 : ℝ → ℝ} (hAB : A < B) (hB : B < 0)
    (hmap : MapsTo (outgoingPowerInverse m) (Icc A B) (Icc a b))
    (hd : ∀ v ∈ Icc a b, HasDerivWithinAt H (h1 v) (Icc a b) v ∧
      HasDerivWithinAt h1 (h2 v) (Icc a b) v) :
    ∀ V ∈ Icc A B,
      derivWithin (H ∘ outgoingPowerInverse m) (Icc A B) V =
        (2*m*(-V)^(2*m-1))*h1 (outgoingPowerInverse m V) ∧
      iteratedDerivWithin 2 (H ∘ outgoingPowerInverse m) (Icc A B) V =
        (-(2*m)*(2*m-1)*(-V)^(2*m-2))*h1 (outgoingPowerInverse m V)+
          (2*m*(-V)^(2*m-1))^2*h2 (outgoingPowerInverse m V) := by
  have hfirst : EqOn (derivWithin (H ∘ outgoingPowerInverse m) (Icc A B))
      (fun V => (2*m*(-V)^(2*m-1))*h1 (outgoingPowerInverse m V)) (Icc A B) := by
    intro V hV
    have hdV := hd _ (hmap hV)
    exact (rrF1ChDef_powerAnomalyJets (hV.2.trans_lt hB) hmap hdV.1 hdV.2).1.derivWithin
      (uniqueDiffOn_Icc hAB V hV)
  intro V hV
  refine ⟨hfirst hV,?_⟩
  have hdV := hd _ (hmap hV)
  have H2 := (rrF1ChDef_powerAnomalyJets (hV.2.trans_lt hB) hmap hdV.1 hdV.2).2.derivWithin
    (uniqueDiffOn_Icc hAB V hV)
  simp only [show (2 : ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  rw [derivWithin_congr hfirst (hfirst hV)]
  exact H2

end CriticalCollapse.RrChainB
