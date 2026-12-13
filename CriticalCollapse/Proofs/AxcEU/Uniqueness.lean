module

public import CriticalCollapse.Proofs.AxcEU.FixedPointSystem
public import CriticalCollapse.Proofs.AxcEU.Restriction

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.344-L.350):
a source upper bound G for an IF-solution is automatically strictly
positive, since Lambda<0 and r>0 off the corner. Positivity of G is thus
not an extra hypothesis in the uniqueness theorem. -/
theorem ifSystem_bound_pos {e : Edges} {η ηe PiBound G Λ : ℝ}
    (hη : 0 < η) (hΛ : Λ < 0) (U : Input η) (Q : Field η)
    (hU : InBall PiBound G U) (h : IsIFSystem e ηe Λ U Q) : 0 < G := by
  let z : Domain η := ⟨(η, η), ⟨⟨hη.le, le_rfl⟩, ⟨hη.le, le_rfl⟩⟩,
    fun he => hη.ne' (congrArg Prod.fst he)⟩
  have hp : 0 < U.gr z := by
    rw [h.source_r z]
    exact mul_pos (mul_pos (div_pos (abs_pos.mpr hΛ.ne) (by norm_num))
      (Real.exp_pos _)) (h.radius_pos z)
  exact hp.trans_le ((le_abs_self _).trans
    ((U.gr.norm_coe_le_norm z).trans hU.1))

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350-L.356):
any two IF-solutions with the same data and any admissible source upper
bounds agree at every positive size below eta_L. Neither is assumed regular. -/
theorem gtAxcUniqueness_ifSystem {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hP : E₀ ≤ PiBound) (hsmall : η ≤ etaL ηe a b E₀ |Λ| PiBound G)
    (U V : Input η) (Q S : Field η)
    (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hX : IsIFSystem e ηe Λ U Q) (hY : IsIFSystem e ηe Λ V S) : U = V ∧ Q = S := by
  have hG := ifSystem_bound_pos hη hΛ U Q hU hX
  have hP0 : 0 < PiBound := lt_of_lt_of_le (by linarith [he.bound_one]) hP
  have hUV := gtAxcUniqueness_fixedPoint he hΛ hη hP0 hG hsmall U V hU hV
    (ifSystem_fixedPoint he hη hG hsmall U hU Q hX)
    (ifSystem_fixedPoint he hη hG hsmall V hV S hY)
  refine ⟨hUV, ?_⟩
  have hs := etaL_admissible (by linarith [he.bound_one]) hG hη.le hsmall
  ext z
  rw [ifSystem_q_eq he hη hs.1 U hU hs.2.2.1 Q hX z,
    ifSystem_q_eq he hη hs.1 V hV hs.2.2.1 S hY z, hUV]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.344-L.358;
review C-4): for any two IF-solutions on Q_etaBar and any upper bounds
PiHat>=E0 and GHat for their sources, equality holds on every smaller
positive quadrant with eta<=min(etaBar,eta_L(PiHat,GHat)). The cutoff is the
landed explicit function of edge parameters and the two source upper bounds. -/
theorem gtAxcUniqueness_restrict {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hP : E₀ ≤ PiBound)
    (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G))
    (U V : Input ηbar) (Q S : Field ηbar)
    (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hX : IsIFSystem e ηe Λ U Q) (hY : IsIFSystem e ηe Λ V S) :
    restrictInput (hsize.trans (min_le_left _ _)) U =
        restrictInput (hsize.trans (min_le_left _ _)) V ∧
      restrictField (hsize.trans (min_le_left _ _)) Q =
        restrictField (hsize.trans (min_le_left _ _)) S ∧
      EqOn (reconstructedR e U) (reconstructedR e V) (quadrant η) ∧
      EqOn (reconstructedOmega e U) (reconstructedOmega e V) (quadrant η) := by
  let ht : η ≤ ηbar := hsize.trans (min_le_left _ _)
  have hh := gtAxcUniqueness_ifSystem he hΛ hη hP (hsize.trans (min_le_right _ _))
    (restrictInput ht U) (restrictInput ht V) (restrictField ht Q) (restrictField ht S)
    (restrictInput_inBall ht hU) (restrictInput_inBall ht hV)
    (ifSystem_restrict ht hX) (ifSystem_restrict ht hY)
  refine ⟨hh.1, hh.2, ?_, ?_⟩
  · intro z hz
    rw [← reconstructedR_restrict ht e U hz, ← reconstructedR_restrict ht e V hz, hh.1]
  · intro z hz
    rw [← reconstructedOmega_restrict ht e U hz, ← reconstructedOmega_restrict ht e V hz, hh.1]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.347,L.358;
review C-4): the exact uniqueness size is nonincreasing in each of E0,
PiHat and GHat, with arbitrary positive source upper bounds. -/
theorem gtAxcUniqueness_cutoff_antitone {ηe a b Λ E E' P P' G G' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΛ : Λ < 0) (hE : 0 < E)
    (hP : 0 < P) (hG : 0 < G) (hEE : E ≤ E') (hPP : P ≤ P') (hGG : G ≤ G') :
    etaL ηe a b E' |Λ| P' G' ≤ etaL ηe a b E |Λ| P G :=
  etaL_antitone_bounds ha hb (abs_pos.mpr hΛ.ne) hE hP hG hEE hPP hGG

end CriticalCollapse.AxcEU
