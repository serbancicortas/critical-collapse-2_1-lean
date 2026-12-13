module

public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.GarfEight.Auxiliary

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set GarfExact

/-- Graph node P:region-i-epsilon-proposition#garfinkle-c-scaling
(arXiv v1 L.1076–1077): the frozen renormalized lapse agrees with the landed explicit formula. -/
theorem garfinkleGamma_eq (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ garfinkleDomain) :
    garfinkleGamma c p = gamma c p := by
  have he := GarfProv.lapse_eq c hp
  have hv : partialV garfinkleDomain garfinkleR p = 1 / 2 :=
    (garfExact_radius_jet p).partials hp |>.2
  change garfinkleGamma c p * partialV garfinkleDomain garfinkleR p = lapse c p at he
  rw [hv] at he
  unfold gamma
  linarith

/-- Graph node P:region-i-epsilon-proposition#garfinkle-c-scaling
(arXiv v1 L.2564–2567): the three parameter-scaling identities on D₀, in source order,
using the frozen Garfinkle definitions. There is no restriction on epsilon. -/
theorem regionIEpsilonProposition_garfinkleCScaling (c ε : ℝ) :
    ∀ p ∈ garfinkleDomain,
      garfinkleR p = garfinkleR p ∧
      garfinkleGamma ((1 - ε) * c) p =
        (2 : ℝ) ^ (ε * (2 - ε)) * (garfinkleGamma c p) ^ ((1 - ε) ^ 2) ∧
      garfinklePhi ((1 - ε) * c) p = (1 - ε) * garfinklePhi c p := by
  intro p hp
  obtain ⟨_, hφ, _, hγ⟩ := GarfEight.garfEight_parameterScaling c ε p
  rw [garfinkleGamma_eq _ hp, garfinkleGamma_eq _ hp,
    GarfProv.phi_eq _ hp, GarfProv.phi_eq _ hp]
  exact ⟨rfl, hγ, hφ⟩

end CriticalCollapse.LocexRi184
