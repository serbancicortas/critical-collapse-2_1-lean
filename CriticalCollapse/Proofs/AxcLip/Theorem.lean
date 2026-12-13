module

public import CriticalCollapse.Proofs.AxcLip.SelfMap
public import CriticalCollapse.Proofs.AxcLip.CutoffMonotonicity
public import CriticalCollapse.Proofs.AxcLip.TransportPieces

@[expose] public section

namespace CriticalCollapse.AxcLip

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.281-L.330):
the source's constant order gives a positive uniform side-length cutoff,
and for every smaller positive quadrant the genuine reduced map is a
self-map of B(Pi,G,eta) and a 3/4 contraction in the source weighted norm.
Only H-E and Lambda<0 are assumed; in particular no corner scalar
compatibility condition or preproved Lipschitz estimate is assumed. -/
theorem gtAxcLipschitz_full {e : Edges} {ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) :
    0 < etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ) ∧
    ∀ (η : ℝ) (hη : 0 < η)
      (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)),
      let hG := existenceG_pos he.a_pos he.b_pos (by linarith [he.bound_one]) hΛ
      (∀ (U : Input η) (hU : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U),
        InBall (existencePi a b E₀) (existenceG a b E₀ Λ) (phiAtSize he hη hG Λ hsmall U hU)) ∧
      (∀ (U V : Input η)
        (hU : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U)
        (hV : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) V),
        inputDistance (normWeight E₀ (slopeGamma a b) (existencePi a b E₀))
          (phiAtSize he hη hG Λ hsmall U hU) (phiAtSize he hη hG Λ hsmall V hV) ≤
          (3 / 4) * inputDistance (normWeight E₀ (slopeGamma a b) (existencePi a b E₀)) U V) := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hPi := existencePi_pos he.a_pos he.b_pos hE
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  refine ⟨etaL_pos he.eta_pos he.a_pos he.b_pos hE
    (abs_pos.mpr (ne_of_lt hΛ)) hPi hG, ?_⟩
  intro η hη hsmall
  constructor
  · intro U hU
    exact gtAxcLipschitz_maps_ball he hΛ hη hsmall U hU
  · intro U V hU hV
    exact gtAxcLipschitz he hΛ hη hsmall U V hU hV

end CriticalCollapse.AxcLip
