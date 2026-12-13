module

public import CriticalCollapse.Proofs.AxcEU.Uniqueness
public import CriticalCollapse.Proofs.AxcEU.IFBridge

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Arbitrary upper bounds for the IF source triple, CTMAIN-ORDER §B.5
L.344-L.347 and review C-4. These are precisely the three source norms,
not bounds on second scalar derivatives or a continuity modulus. -/
structure SourceBounds (η Λ : ℝ) (r ω φ : ℝ × ℝ → ℝ) (PiBound G : ℝ) : Prop where
  p : ∀ z ∈ quadrant η, |AxcGeo2.scalarP η φ z| ≤ PiBound
  gr : ∀ z ∈ quadrant η, |AxcGeo2.radiusSource Λ r ω z| ≤ G
  gω : ∀ z ∈ quadrant η, |AxcGeo2.omegaSource η Λ ω φ z| ≤ G

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
arbitrary upper bounds for an existing IF-solution give membership in the
source ball after bundling. -/
theorem bundleInput_inBall {η Λ PiBound G : ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (hP : 0 ≤ PiBound) (hG : 0 ≤ G) (h : AxcGeo2.IsIFSolution η Λ r ω φ)
    (hb : SourceBounds η Λ r ω φ PiBound G) : InBall PiBound G (bundleInput h) := by
  refine ⟨(BoundedContinuousFunction.norm_le hG).mpr ?_,
    (BoundedContinuousFunction.norm_le hG).mpr ?_,
    (BoundedContinuousFunction.norm_le hP).mpr ?_⟩
  · intro z
    exact hb.gr z.1 z.2.1
  · intro z
    exact hb.gω z.1 z.2.1
  · intro z
    exact hb.p z.1 z.2.1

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

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.356):
the C1 scalar field is recovered from its incoming derivative and its
outgoing trace by the one-dimensional fundamental theorem of calculus. -/
theorem c1_scalar_integral {η Λ : ℝ} (X : AxcGeo2.C1Class η Λ)
    {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    X.φ (x, y) = X.φ (0, y) - ∫ t in (0 : ℝ)..x, AxcGeo2.scalarP η X.φ (t, y) := by
  have hm : MapsTo (fun t : ℝ => (t, y)) (Icc 0 x) (quadrant η) :=
    fun _ ht => ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩
  have hc := X.phi_regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have hp := X.continuous_p.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have hi : IntervalIntegrable (fun t => -AxcGeo2.scalarP η X.φ (t, y)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact hp.neg
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => X.φ (t, y))
      (-AxcGeo2.scalarP η X.φ (t, y)) t := by
    intro t ht
    have htx : t ∈ Ioo 0 η := ⟨ht.1, ht.2.trans_le hx.2⟩
    convert (AxcGeo2.c1_slice_x X.phi_regular ⟨htx.1.le, htx.2.le⟩ hy).hasDerivAt
      (Icc_mem_nhds htx.1 htx.2) using 1
    simp only [AxcGeo2.scalarP, neg_neg]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc hd hi
  rw [intervalIntegral.integral_neg] at hh
  dsimp only [Function.comp_def, id_eq] at hh
  linarith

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

end CriticalCollapse.AxcEU
