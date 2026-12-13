module

public import CriticalCollapse.Proofs.AxcEU.Banach
public import CriticalCollapse.Proofs.AxcEU.IFSystem

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.301-L.302):
the bundled map at an admissible size retains its exact pointwise formula. -/
theorem phiAtSize_apply {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hG : 0 < G)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U : Input η) (hU : InBall PiBound G U) (z : Domain η) :
    ((phiAtSize he hη hG Λ hsmall U hU).gr z,
      (phiAtSize he hη hG Λ hsmall U hU).gω z,
      (phiAtSize he hη hG Λ hsmall U hU).p z) = phi e Λ U ⟨z.1, z.2⟩ := by
  exact reducedPhi_apply he hη _ Λ U hU _ _ _ z

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the four IF equations imply that the triple is a fixed point of the
actual bounded-continuous reduced map. -/
theorem ifSystem_fixedPoint {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hG : 0 < G)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U : Input η) (hU : InBall PiBound G U)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    phiAtSize he hη hG Λ hsmall U hU = U := by
  have hs := etaL_admissible (by linarith [he.bound_one]) hG hη.le hsmall
  have hh (z : Domain η) := (phiAtSize_apply he hη hG hsmall U hU z).trans
    (ifSystem_phi_eq he hη hs.1 U hU hs.2.2.1 Q h z)
  have hr : (phiAtSize he hη hG Λ hsmall U hU).gr = U.gr := by
    ext z
    exact congrArg Prod.fst (hh z)
  have hω : (phiAtSize he hη hG Λ hsmall U hU).gω = U.gω := by
    ext z
    exact congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) (hh z)
  have hp : (phiAtSize he hη hG Λ hsmall U hU).p = U.p := by
    ext z
    exact congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (hh z)
  cases heq : phiAtSize he hη hG Λ hsmall U hU
  cases U
  simp_all only

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.302):
a fixed point of the joint reduced map gives all four IF equations,
with Q eliminated only by its own transport equation. -/
theorem fixedPoint_ifSystem {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hG : 0 < G)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U : Input η) (hU : InBall PiBound G U)
    (hFP : phiAtSize he hη hG Λ hsmall U hU = U) :
    let hs := etaL_admissible (by linarith [he.bound_one]) hG hη.le hsmall
    IsIFSystem e ηe Λ U (qReduced he hη hs.1 U hU hs.2.2.1) := by
  let hs := etaL_admissible (by linarith [he.bound_one]) hG hη.le hsmall
  let Q := qReduced he hη hs.1 U hU hs.2.2.1
  have hh (z : Domain η) := phiAtSize_apply he hη hG hsmall U hU z
  simp only [hFP] at hh
  let R := reconstructedRadius he hη hs.1 U hU hs.2.2.1
  refine ⟨fun z => R.pos z.2.1 z.2.2, ?_, ?_, ?_, ?_⟩
  · intro z
    exact congrArg Prod.fst (hh z)
  · intro z
    have hw := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) (hh z)
    change U.gω z = U.p z * Q z + _
    rw [qReduced_apply]
    exact hw
  · intro z
    have he₁ := (incoming_radius_bounds he hη hs.1 U hU hs.2.2.1 z.2.1).1
    apply (sqrt_transport_iff (R.pos z.2.1 z.2.2) he₁).mpr
    have hp := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (hh z)
    change U.p z = Real.sqrt (e.r₁ z.1.1 / reconstructedR e U z.1) * e.p₁ z.1.1 + _ at hp
    rw [← representative_qReduced he hη hs.1 U hU hs.2.2.1] at hp
    rw [hp]
    congr 1
    unfold transportP
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le z.2.1.2.1] at ht
    dsimp only
    rw [reconstructedR_B he hη hs.1 U (z := (z.1.1, t))
      ⟨z.2.1.1, ⟨ht.1, ht.2.trans z.2.1.2.2⟩⟩]
  · intro z
    have he₂ := (outgoing_radius_bounds he hη hs.1 U hU hs.2.2.1 z.2.1).1
    apply (sqrt_transport_iff (R.pos z.2.1 z.2.2) he₂).mpr
    rw [qReduced_apply]
    change _ + transportQ η (reconstructedR e U) (representative U.p) _ = _
    congr 1
    unfold transportQ
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le z.2.1.1.1] at ht
    dsimp only
    rw [reconstructedR_A he hη hs.1 U (z := (t, z.1.2))
      ⟨⟨ht.1, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩]

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(a), steps 1-5,
L.292-L.330): existence of the joint IF-solution with the source bounds
and positive radius, by the weighted Banach contraction. -/
theorem gtAxcExistence_ifSystem {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)) :
    ∃ (U : Input η) (Q : Field η),
      InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U ∧
      IsIFSystem e ηe Λ U Q ∧
      ‖Q‖ ≤ qBound E₀ (slopeGamma a b) (existencePi a b E₀) ∧
      ContDiffOn ℝ 1 (reconstructedR e U) (quadrant η) ∧
      ContDiffOn ℝ 1 (reconstructedOmega e U) (quadrant η) := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  have hs := etaL_admissible (by linarith [he.bound_one]) hG hη.le hsmall
  obtain ⟨U, hU, hFP, _⟩ := gtAxcExistence_fixedPoint he hΛ hη hsmall
  refine ⟨U, qReduced he hη hs.1 U hU hs.2.2.1, hU,
    fixedPoint_ifSystem he hη hG hsmall U hU hFP,
    qReduced_norm_le he hη hs.1 U hU hs.2.2.1,
    reconstructedR_contDiffOn he hη hs.1 U,
    reconstructedOmega_contDiffOn he hη hs.1 U⟩

end CriticalCollapse.AxcEU
