module

public import CriticalCollapse.Proofs.AxcEU2.Uniqueness
public import CriticalCollapse.Proofs.AxcEU2.ConstantScope

@[expose] public section

namespace CriticalCollapse.AxcU3

open AxcEU AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.1 L.222,L.227
and B.5 L.347): inside the prescribed edge interval, separating the edge
cap from the analytic cutoff preserves the entire agreement range. -/
theorem min_etaL_eq_min_analytic {ηbar ηe a b E₀ L PiBound G : ℝ}
    (hηbare : ηbar ≤ ηe) :
    min ηbar (etaL ηe a b E₀ L PiBound G) =
      min ηbar (AxcEU2.analyticCutoff a b E₀ L PiBound G) := by
  rw [AxcEU2.etaL_eq_min_analytic, ← min_assoc, min_eq_left hηbare]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.348-L.355):
a smaller quadrant in the analytic agreement range stays in the prescribed
edge interval and satisfies the landed edge-capped cutoff. -/
theorem le_min_etaL_iff {η ηbar ηe a b E₀ L PiBound G : ℝ}
    (hηbare : ηbar ≤ ηe) :
    η ≤ min ηbar (etaL ηe a b E₀ L PiBound G) ↔
      η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ L PiBound G) := by
  rw [min_etaL_eq_min_analytic hηbare]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358,
review C-4): restriction of arbitrary independent IF quadruples agrees in
all four fields. The explicit edge-domain inclusion supplies the edge cap
when applying the landed uniqueness theorem. -/
theorem gtAxcUniqueness_restrict_scoped {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hηbare : ηbar ≤ ηe) (hP : E₀ ≤ PiBound)
    (hsize : η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G))
    (U V : Input ηbar) (Q S : Field ηbar)
    (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hX : IsIFSystem e ηe Λ U Q) (hY : IsIFSystem e ηe Λ V S) :
    restrictInput (hsize.trans (min_le_left _ _)) U =
        restrictInput (hsize.trans (min_le_left _ _)) V ∧
      restrictField (hsize.trans (min_le_left _ _)) Q =
        restrictField (hsize.trans (min_le_left _ _)) S ∧
      EqOn (reconstructedR e U) (reconstructedR e V) (quadrant η) ∧
      EqOn (reconstructedOmega e U) (reconstructedOmega e V) (quadrant η) := by
  exact AxcEU2.gtAxcUniqueness_restrict he hΛ hη hP
    ((le_min_etaL_iff hηbare).mpr hsize) U V Q S hU hV hX hY

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358,
review C-4): arbitrary independent IF quadruples on 0 < etaBar <= eta_e
agree below a positive cutoff depending exactly on a,b,E0,|Lambda| and
the arbitrary upper bounds PiHat,GHat. No regular partner is required. -/
theorem gtAxcUniqueness_joint_scoped {e : Edges} {ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hηbare : ηbar ≤ ηe) (hP : E₀ ≤ PiBound)
    (U V : Input ηbar) (Q S : Field ηbar)
    (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hX : IsIFSystem e ηe Λ U Q) (hY : IsIFSystem e ηe Λ V S) :
    0 < AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G ∧
      ∀ (η : ℝ) (_hη : 0 < η)
        (hsize : η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G)),
        restrictInput (hsize.trans (min_le_left _ _)) U =
          restrictInput (hsize.trans (min_le_left _ _)) V ∧
        restrictField (hsize.trans (min_le_left _ _)) Q =
          restrictField (hsize.trans (min_le_left _ _)) S ∧
        EqOn (reconstructedR e U) (reconstructedR e V) (quadrant η) ∧
        EqOn (reconstructedOmega e U) (reconstructedOmega e V) (quadrant η) := by
  have hh := AxcEU2.gtAxcUniqueness_joint he hΛ hηbar hP U V Q S hU hV hX hY
  refine ⟨hh.1.trans_le (AxcEU2.le_etaL_iff.mp le_rfl).2, ?_⟩
  intro η hη hsize
  exact hh.2 η hη ((le_min_etaL_iff hηbare).mpr hsize)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358,
review C-4): landed IF solutions with the same H-E data agree in r,omega
and the punctured scalar fields, for arbitrary source upper bounds. The
edge-domain inclusion is passed to the landed IF-to-system bridge. -/
theorem gtAxcUniqueness_scoped {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    {r ω φ r' ω' φ' : ℝ × ℝ → ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hX : AxcGeo2.IsIFSolution ηbar Λ r ω φ)
    (hY : AxcGeo2.IsIFSolution ηbar Λ r' ω' φ')
    (hXE : HasIFEdges ηbar e r ω φ) (hYE : HasIFEdges ηbar e r' ω' φ')
    (hXB : SourceBounds ηbar Λ r ω φ PiBound G)
    (hYB : SourceBounds ηbar Λ r' ω' φ' PiBound G) :
    0 < AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G ∧
      ∀ (_hη : 0 < η)
        (_hsize : η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G)),
        EqOn r r' (quadrant η) ∧ EqOn ω ω' (quadrant η) ∧
          EqOn (AxcGeo2.scalarP ηbar φ) (AxcGeo2.scalarP ηbar φ')
            (quadrant η \ {(0, 0)}) ∧
          EqOn (AxcGeo2.scalarQ ηbar φ) (AxcGeo2.scalarQ ηbar φ')
            (quadrant η \ {(0, 0)}) := by
  have hh := AxcEU2.gtAxcUniqueness (η := η) he hΛ hηbar hηbare hPi hX hY hXE hYE hXB hYB
  refine ⟨hh.1.trans_le (AxcEU2.le_etaL_iff.mp le_rfl).2, ?_⟩
  intro hη hsize
  exact hh.2 hη ((le_min_etaL_iff hηbare).mpr hsize)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.348,L.358):
the IF comparison also covers zero and negative smaller side lengths;
the compared solutions themselves have 0 < etaBar <= eta_e. -/
theorem gtAxcUniqueness_allSizes_scoped {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    {r ω φ r' ω' φ' : ℝ × ℝ → ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hX : AxcGeo2.IsIFSolution ηbar Λ r ω φ)
    (hY : AxcGeo2.IsIFSolution ηbar Λ r' ω' φ')
    (hXE : HasIFEdges ηbar e r ω φ) (hYE : HasIFEdges ηbar e r' ω' φ')
    (hXB : SourceBounds ηbar Λ r ω φ PiBound G)
    (hYB : SourceBounds ηbar Λ r' ω' φ' PiBound G)
    (hsize : η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G)) :
    EqOn r r' (quadrant η) ∧ EqOn ω ω' (quadrant η) ∧
      EqOn (AxcGeo2.scalarP ηbar φ) (AxcGeo2.scalarP ηbar φ') (quadrant η \ {(0, 0)}) ∧
      EqOn (AxcGeo2.scalarQ ηbar φ) (AxcGeo2.scalarQ ηbar φ') (quadrant η \ {(0, 0)}) := by
  exact AxcEU2.gtAxcUniqueness_allSizes he hΛ hηbar hηbare hPi hX hY hXE hYE hXB hYB
    ((le_min_etaL_iff hηbare).mpr hsize)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.356-L.358,
review C-3): C1-class solutions agree also in phi, with either mixed
derivative order. Lambda's sign is supplied by the solution record. -/
theorem gtAxcUniqueness_c1_scoped {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀)
    (X Y : AxcGeo2.C1Class ηbar Λ) (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hXB : SourceBounds ηbar Λ X.r X.ω X.φ PiBound G)
    (hYB : SourceBounds ηbar Λ Y.r Y.ω Y.φ PiBound G)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y))
    (hη : 0 < η)
    (hsize : η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  exact AxcEU2.gtAxcUniqueness_c1 he X.lambda_neg X Y hηbare hPi hXE hYE hXB hYB hφE hη
    ((le_min_etaL_iff hηbare).mpr hsize)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.348,L.358,
review C-3): the full C1 comparison includes the corner and degenerate
smaller quadrants, with the sign of Lambda obtained from X. -/
theorem gtAxcUniqueness_c1_allSizes_scoped {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀)
    (X Y : AxcGeo2.C1Class ηbar Λ) (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hXB : SourceBounds ηbar Λ X.r X.ω X.φ PiBound G)
    (hYB : SourceBounds ηbar Λ Y.r Y.ω Y.φ PiBound G)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y))
    (hsize : η ≤ min ηbar (AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  exact AxcEU2.gtAxcUniqueness_c1_allSizes he X.lambda_neg X Y hηbare hPi hXE hYE hXB hYB hφE
    ((le_min_etaL_iff hηbare).mpr hsize)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.347,L.358,
review C-4): the analytic cutoff is nonincreasing in every arbitrary
positive upper bound E0,PiHat,GHat, with no edge-length dependence. -/
theorem gtAxcUniqueness_cutoff_antitone_scoped {a b Λ E E' P P' G G' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΛ : Λ < 0) (hE : 0 < E)
    (hP : 0 < P) (hG : 0 < G) (hEE : E ≤ E') (hPP : P ≤ P') (hGG : G ≤ G') :
    AxcEU2.analyticCutoff a b E' |Λ| P' G' ≤ AxcEU2.analyticCutoff a b E |Λ| P G :=
  AxcEU2.analyticCutoff_antitone ha hb (abs_pos.mpr hΛ.ne) hE hP hG hEE hPP hGG


/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped restriction export, with the prescribed
edge-domain inclusion explicit. Positive eta implies positive etaBar. -/
theorem gtAxcUniqueness_restrict {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hηbare : ηbar ≤ ηe) (hP : E₀ ≤ PiBound)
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
  exact gtAxcUniqueness_restrict_scoped he hΛ hη hηbare hP
    ((le_min_etaL_iff hηbare).mp hsize) U V Q S hU hV hX hY

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped joint IF uniqueness export on
0 < etaBar <= eta_e, using arbitrary source upper bounds and no regular partner. -/
theorem gtAxcUniqueness_joint {e : Edges} {ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hηbar : 0 < ηbar)
    (hηbare : ηbar ≤ ηe) (hP : E₀ ≤ PiBound) (U V : Input ηbar) (Q S : Field ηbar)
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
  have hh := gtAxcUniqueness_joint_scoped he hΛ hηbar hηbare hP U V Q S hU hV hX hY
  refine ⟨?_, ?_⟩
  · rw [AxcEU2.etaL_eq_min_analytic]
    exact lt_min he.eta_pos hh.1
  · intro η hη hsize
    exact hh.2 η hη ((le_min_etaL_iff hηbare).mp hsize)

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped landed IF uniqueness export; etaBar <= eta_e
is used by the imported bridge when evaluating the prescribed edge data. -/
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
  exact AxcEU2.gtAxcUniqueness he hΛ hηbar hηbare hPi hX hY hXE hYE hXB hYB

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped IF comparison for every smaller side
length, including degenerate quadrants, with etaBar <= eta_e explicit. -/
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
  exact AxcEU2.gtAxcUniqueness_allSizes he hΛ hηbar hηbare hPi hX hY hXE hYE hXB hYB hsize

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped C1 comparison, including phi; Lambda < 0
is obtained from X.lambda_neg instead of a redundant premise. -/
theorem gtAxcUniqueness_c1 {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀)
    (X Y : AxcGeo2.C1Class ηbar Λ) (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hXB : SourceBounds ηbar Λ X.r X.ω X.φ PiBound G)
    (hYB : SourceBounds ηbar Λ Y.r Y.ω Y.φ PiBound G)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y))
    (hη : 0 < η) (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  exact AxcEU2.gtAxcUniqueness_c1 he X.lambda_neg X Y hηbare hPi hXE hYE hXB hYB hφE hη hsize

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped C1 comparison for every smaller side
length; the solution record supplies Lambda < 0 and positive etaBar. -/
theorem gtAxcUniqueness_c1_allSizes {e : Edges} {η ηbar ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀)
    (X Y : AxcGeo2.C1Class ηbar Λ) (hηbare : ηbar ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hXB : SourceBounds ηbar Λ X.r X.ω X.φ PiBound G)
    (hYB : SourceBounds ηbar Λ Y.r Y.ω Y.φ PiBound G)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y))
    (hsize : η ≤ min ηbar (etaL ηe a b E₀ |Λ| PiBound G)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  exact AxcEU2.gtAxcUniqueness_c1_allSizes he X.lambda_neg X Y hηbare hPi
    hXE hYE hXB hYB hφE hsize

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER B.5 L.344-L.358):
the original edge-capped cutoff is nonincreasing in the three
arbitrary positive upper bounds E0,PiHat,GHat (review C-4). -/
theorem gtAxcUniqueness_cutoff_antitone {ηe a b Λ E E' P P' G G' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΛ : Λ < 0) (hE : 0 < E)
    (hP : 0 < P) (hG : 0 < G) (hEE : E ≤ E') (hPP : P ≤ P') (hGG : G ≤ G') :
    etaL ηe a b E' |Λ| P' G' ≤ etaL ηe a b E |Λ| P G := by
  exact AxcEU2.gtAxcUniqueness_cutoff_antitone ha hb hΛ hE hP hG hEE hPP hGG

end CriticalCollapse.AxcU3
