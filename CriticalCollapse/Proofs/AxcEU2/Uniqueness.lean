module

public import CriticalCollapse.Proofs.AxcEU.UniquenessIF

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#uniqueness (Theorem AXC-U, CTMAIN-ORDER §B.5
L.344-L.358, review C-4): any two landed IF-solutions with the same H-E
data agree in r, omega, P and Q on every smaller positive quadrant below
the exact uniform eta_L. Neither solution is assumed regular. The two
source-bound predicates may use any upper bounds PiHat>=E0 and GHat. -/
theorem gtAxcUniqueness {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    {r ω φ r' ω' φ' : ℝ × ℝ → ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hX : AxcGeo2.IsIFSolution ηbar Λ r ω φ)
    (hY : AxcGeo2.IsIFSolution ηbar Λ r' ω' φ')
    (hXE : HasIFEdges ηbar e r ω φ) (hYE : HasIFEdges ηbar e r' ω' φ')
    (hXB : SourceBounds ηbar Λ r ω φ PiBound G)
    (hYB : SourceBounds ηbar Λ r' ω' φ' PiBound G) :
    0 < etaL ηe a b E₀ |Λ| PiBound G ∧
      ∀ (_hη : 0 < η) (_hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)),
        EqOn r r' (quadrant η) ∧ EqOn ω ω' (quadrant η) ∧
          EqOn (AxcGeo2.scalarP ηbar φ) (AxcGeo2.scalarP ηbar φ')
            (quadrant η \ {(0, 0)}) ∧
          EqOn (AxcGeo2.scalarQ ηbar φ) (AxcGeo2.scalarQ ηbar φ')
            (quadrant η \ {(0, 0)}) := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hP : 0 < PiBound := hE.trans_le hPi
  have hG0 : 0 ≤ G := (abs_nonneg _).trans
    (hXB.gr (0, 0) ⟨⟨le_rfl, hηbar.le⟩, ⟨le_rfl, hηbar.le⟩⟩)
  have hU := bundleInput_inBall hP.le hG0 hX hXB
  have hV := bundleInput_inBall hP.le hG0 hY hYB
  have hsX := bundleInput_ifSystem he hηbar hηbare hX hXE
  have hsY := bundleInput_ifSystem he hηbar hηbare hY hYE
  have hG := ifSystem_bound_pos hηbar hΛ (bundleInput hX) (bundleField hX.q_field) hU hsX
  refine ⟨etaL_pos he.eta_pos he.a_pos he.b_pos hE (abs_pos.mpr hΛ.ne) hP hG, ?_⟩
  intro hη hsize
  have ht : η ≤ ηbar := hsize.trans (min_le_left _ _)
  have hh := gtAxcUniqueness_restrict he hΛ hη hPi hsize
    (bundleInput hX) (bundleInput hY) (bundleField hX.q_field) (bundleField hY.q_field)
    hU hV hsX hsY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((bundleInput_radius hηbar hX hXE (quadrant_mono ht hz)).trans
      (hh.2.2.1 hz)).trans (bundleInput_radius hηbar hY hYE (quadrant_mono ht hz)).symm
  · intro z hz
    exact ((bundleInput_omega hηbar hX hXE (quadrant_mono ht hz)).trans
      (hh.2.2.2 hz)).trans (bundleInput_omega hηbar hY hYE (quadrant_mono ht hz)).symm
  · intro z hz
    have hp := congrArg (fun U : Input η => U.p ⟨z, hz⟩) hh.1
    exact hp
  · intro z hz
    have hq := congrArg (fun Q : Field η => Q ⟨z, hz⟩) hh.2.1
    exact hq

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.356-L.358;
review C-3): for C1-class solutions the preceding IF uniqueness also
identifies phi, with either order of the mixed derivative and no regular
solution. Same scalar edge values are retained through the outgoing trace. -/
theorem gtAxcUniqueness_c1 {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0)
    (X Y : AxcGeo2.C1Class ηbar Λ) (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hXB : SourceBounds ηbar Λ X.r X.ω X.φ PiBound G)
    (hYB : SourceBounds ηbar Λ Y.r Y.ω Y.φ PiBound G)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y))
    (hη : 0 < η) (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  have hh := (gtAxcUniqueness he hΛ X.eta_pos hηbare hPi
    (AxcGeo2.gtAxcIfForm X).1 (AxcGeo2.gtAxcIfForm Y).1 hXE hYE hXB hYB).2 hη hsize
  refine ⟨hh.1, hh.2.1, ?_⟩
  intro z hz
  have ht := hsize.trans (min_le_left _ _)
  have hzbar := quadrant_mono ht hz
  rw [c1_scalar_integral X hzbar.1 hzbar.2, c1_scalar_integral Y hzbar.1 hzbar.2,
    hφE z.2 hzbar.2]
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall fun t hti => by
    rw [uIoc_of_le hz.1.1] at hti
    exact hh.2.2.1 ⟨⟨⟨hti.1.le, hti.2.trans hz.1.2⟩, hz.2⟩,
      fun heq => hti.1.ne' (congrArg Prod.fst heq)⟩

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


/-- Graph node GT-AXC#uniqueness (Theorem AXC-U, CTMAIN-ORDER §B.5
L.344-L.358, review C-4): arbitrary independent IF quadruples agree on
every positive smaller quadrant below the positive explicit cutoff.
The arbitrary source upper bounds are their exact punctured sup norms;
neither a scalar primitive nor regularity at the corner is required. -/
theorem gtAxcUniqueness_joint {e : Edges} {ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hP : E₀ ≤ PiBound) (U V : Input ηbar) (Q S : Field ηbar)
    (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hX : IsIFSystem e ηe Λ U Q) (hY : IsIFSystem e ηe Λ V S) :
    0 < etaL ηe a b E₀ |Λ| PiBound G ∧
      ∀ (η : ℝ) (_hη : 0 < η)
        (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)),
        restrictInput (hsize.trans (min_le_left _ _)) U =
          restrictInput (hsize.trans (min_le_left _ _)) V ∧
        restrictField (hsize.trans (min_le_left _ _)) Q =
          restrictField (hsize.trans (min_le_left _ _)) S ∧
        EqOn (reconstructedR e U) (reconstructedR e V) (quadrant η) ∧
        EqOn (reconstructedOmega e U) (reconstructedOmega e V) (quadrant η) := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hG := ifSystem_bound_pos hηbar hΛ U Q hU hX
  refine ⟨etaL_pos he.eta_pos he.a_pos he.b_pos hE (abs_pos.mpr hΛ.ne)
    (hE.trans_le hP) hG, ?_⟩
  intro η hη hs
  exact gtAxcUniqueness_restrict he hΛ hη hP hs U V Q S hU hV hX hY

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.347,L.358;
review C-4): the uniqueness cutoff is nonincreasing in all three arbitrary
positive upper bounds E0, PiHat and GHat. -/
theorem gtAxcUniqueness_cutoff_antitone {ηe a b Λ E E' P P' G G' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΛ : Λ < 0) (hE : 0 < E)
    (hP : 0 < P) (hG : 0 < G) (hEE : E ≤ E') (hPP : P ≤ P') (hGG : G ≤ G') :
    etaL ηe a b E' |Λ| P' G' ≤ etaL ηe a b E |Λ| P G :=
  AxcEU.gtAxcUniqueness_cutoff_antitone ha hb hΛ hE hP hG hEE hPP hGG

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.348,L.358):
the IF uniqueness conclusion holds for every side length below the cutoff,
including the degenerate quadrant. Scalar IF fields are defined off c. -/
theorem gtAxcUniqueness_allSizes {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    {r ω φ r' ω' φ' : ℝ × ℝ → ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hX : AxcGeo2.IsIFSolution ηbar Λ r ω φ)
    (hY : AxcGeo2.IsIFSolution ηbar Λ r' ω' φ')
    (hXE : HasIFEdges ηbar e r ω φ) (hYE : HasIFEdges ηbar e r' ω' φ')
    (hXB : SourceBounds ηbar Λ r ω φ PiBound G)
    (hYB : SourceBounds ηbar Λ r' ω' φ' PiBound G)
    (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)) :
    EqOn r r' (quadrant η) ∧ EqOn ω ω' (quadrant η) ∧
      EqOn (AxcGeo2.scalarP ηbar φ) (AxcGeo2.scalarP ηbar φ') (quadrant η \ {(0, 0)}) ∧
      EqOn (AxcGeo2.scalarQ ηbar φ) (AxcGeo2.scalarQ ηbar φ') (quadrant η \ {(0, 0)}) := by
  by_cases hη : 0 < η
  · exact (gtAxcUniqueness he hΛ hηbar hηbare hPi hX hY hXE hYE hXB hYB).2 hη hsize
  · have hn : η ≤ 0 := le_of_not_gt hη
    have hz0 : ∀ z ∈ quadrant η, z = (0, 0) := by
      intro z hz
      exact Prod.ext (by linarith [hz.1.1, hz.1.2]) (by linarith [hz.2.1, hz.2.2])
    have h0 : (0 : ℝ) ∈ Icc 0 ηbar := ⟨le_rfl, hηbar.le⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hz0 z hz, hXE.r₁ 0 h0, hYE.r₁ 0 h0]
    · intro z hz
      rw [hz0 z hz, hXE.ω₁ 0 h0, hYE.ω₁ 0 h0]
    · intro z hz
      exact False.elim (hz.2 (hz0 z hz.1))
    · intro z hz
      exact False.elim (hz.2 (hz0 z hz.1))

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.348,L.358;
review C-3): phi identification for every smaller side length, including
zero, in the full closed-domain C1 class with either mixed derivative order. -/
theorem gtAxcUniqueness_c1_allSizes {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0)
    (X Y : AxcGeo2.C1Class ηbar Λ) (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hXB : SourceBounds ηbar Λ X.r X.ω X.φ PiBound G)
    (hYB : SourceBounds ηbar Λ Y.r Y.ω Y.φ PiBound G)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y))
    (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  have hh := gtAxcUniqueness_allSizes he hΛ X.eta_pos hηbare hPi
    (AxcGeo2.gtAxcIfForm X).1 (AxcGeo2.gtAxcIfForm Y).1 hXE hYE hXB hYB hsize
  by_cases hη : 0 < η
  · exact gtAxcUniqueness_c1 he hΛ X Y hηbare hPi hXE hYE hXB hYB hφE hη hsize
  · refine ⟨hh.1, hh.2.1, ?_⟩
    intro z hz
    have hz0 : z = (0, 0) := Prod.ext
      (by linarith [hz.1.1, hz.1.2]) (by linarith [hz.2.1, hz.2.2])
    rw [hz0]
    exact hφE 0 ⟨le_rfl, X.eta_pos.le⟩

end CriticalCollapse.AxcEU2
