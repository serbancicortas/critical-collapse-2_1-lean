module

public import CriticalCollapse.Proofs.MiscBGB.SourceCharts
public import CriticalCollapse.Proofs.MiscBGB.SourceRegion
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Filter Topology DoubleNull

/-- BG-STRIP / S2 source geometry (arXiv v1 L.1279–1281): the region
above a continuous matching graph, below v=0, and after u_in is the
closure of its interior relative to its own points, including corners. -/
theorem above_graph_in_closure_interior {g : ℝ → ℝ} (hg : Continuous g) (uIn : ℝ) :
    {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ g p.1 ≤ p.2 ∧ p.2 < 0} ⊆
      closure (interior {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ g p.1 ≤ p.2 ∧ p.2 < 0}) := by
  intro p hp
  rw [Metric.mem_closure_iff]
  intro eps heps
  let e := min (eps / 4) (-p.2 / 2)
  have he : 0 < e := lt_min (by positivity) (by linarith only [hp.2.2.2])
  obtain ⟨eta, heta, hcont⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := p.1)) e he
  let d := min (eps / 4) (min (-p.1 / 2) (eta / 2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by linarith only [hp.2.1]) (by positivity))
  let q : ℝ × ℝ := (p.1 + d, p.2 + e)
  have hdist : dist (p.1 + d) p.1 < eta := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    have hh : d ≤ eta / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hgq : g (p.1 + d) < p.2 + e := by
    have hh := hcont hdist
    rw [Real.dist_eq] at hh
    have hu := (abs_lt.mp hh).2
    linarith only [hu, hp.2.2.1]
  let W := {z : ℝ × ℝ | uIn < z.1 ∧ z.1 < 0 ∧ g z.1 < z.2 ∧ z.2 < 0}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (hg.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hWsub : W ⊆ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 < 0 ∧ g z.1 ≤ z.2 ∧ z.2 < 0} :=
    fun _ hz => ⟨hz.1.le, hz.2.1, hz.2.2.1.le, hz.2.2.2⟩
  have hq : q ∈ W := by
    have hdhi : d ≤ -p.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hehi : e ≤ -p.2 / 2 := min_le_right _ _
    exact ⟨by dsimp [q]; linarith only [hp.1, hd],
      by dsimp [q]; linarith only [hp.2.1, hdhi], hgq,
      by dsimp [q]; linarith only [hp.2.2.2, hehi]⟩
  refine ⟨q, interior_maximal hWsub hW hq, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only [q]
  rw [show p.1 - (p.1 + d) = -d by ring,
    show p.2 - (p.2 + e) = -e by ring,
    abs_neg, abs_neg, abs_of_pos hd, abs_of_pos he, max_lt_iff]
  have hdhi : d ≤ eps / 4 := min_le_left _ _
  have hehi : e ≤ eps / 4 := min_le_left _ _
  exact ⟨by linarith only [hdhi, heps], by linarith only [hehi, heps]⟩

/-- BG-STRIP source domain (arXiv v1 L.1279–1281): the frozen Region II
has no isolated matching/initial boundary points. -/
theorem regionII_in_closure_interior (c Lambda uIn : ℝ) :
    regionII c Lambda uIn ⊆ closure (interior (regionII c Lambda uIn)) := by
  have hg : Continuous (vCurve c Lambda) := by
    unfold vCurve
    fun_prop (disch := (unfold alphaC; positivity))
  exact above_graph_in_closure_interior hg uIn

/-- BG-STRIP / S2 source chart adapter (arXiv v1 L.1301,L1706): scalar
field identification in the actual source outgoing chart implies equality
of the frozen partialU derivatives on all of Region II, including the
matching curve and the initial edge. The identity is proved on the
interior by the chain rule and extended by continuity. -/
theorem source_chart_partialU {n : ℕ} {c Lambda uIn : ℝ}
    {D P : Set (ℝ × ℝ)} {f fV : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hf : ContDiffOn ℝ 2 f D) (hfV : ContDiffOn ℝ 2 fV P)
    (hRD : regionII c Lambda uIn ⊆ D)
    (hVP : regionIIV n c Lambda uIn ⊆ P)
    (hFields : ∀ p ∈ regionII c Lambda uIn, fV (p.1, coordV n p.2) = f p) :
    ∀ p ∈ regionII c Lambda uIn,
      partialU P fV (p.1, coordV n p.2) = partialU D f p := by
  let R := regionII c Lambda uIn
  let Q := interior R
  let chart : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, coordV n p.2)
  have hmapR : MapsTo chart R P := fun p hp => hVP ⟨p, hp, rfl⟩
  have hmapQ : MapsTo chart Q P := fun p hp => hmapR (interior_subset hp)
  have hc : Continuous chart := by
    unfold chart coordV
    fun_prop (disch := positivity)
  have hleft : ContinuousOn (fun p => partialU P fV (chart p)) R :=
    (contDiffOn_partialU (n := 1) hfV hP).continuousOn.comp hc.continuousOn hmapR
  have hright : ContinuousOn (partialU D f) R :=
    (contDiffOn_partialU (n := 1) hf hD).continuousOn.mono hRD
  have hi : EqOn (fun p => partialU P fV (chart p)) (partialU D f) Q := by
    intro p hp
    have hpR : p ∈ R := interior_subset hp
    have hQ : UniqueDiffOn ℝ Q := isOpen_interior.uniqueDiffOn
    have hQsub : Q ⊆ D := interior_subset.trans hRD
    have hcoord : DifferentiableAt ℝ (coordV n) p.2 := by
      have hv : p.2 ≠ 0 := hpR.2.2.2.ne
      have ha : |p.2| ≠ 0 := abs_ne_zero.mpr hv
      have habs : DifferentiableAt ℝ (fun v : ℝ => |v|) p.2 :=
        differentiableAt_abs hv
      unfold coordV
      exact (habs.rpow_const (Or.inl ha)).neg
    have hI : MapsTo Prod.snd Q (Iio (0 : ℝ)) := fun q hq => (interior_subset hq).2.2.2
    have heq : EqOn (fun q : ℝ × ℝ => fV (q.1, coordV n q.2)) f Q :=
      fun q hq => hFields q (interior_subset hq)
    have hChain := partialU_outgoing_pullback (hQ p hp) hI hmapQ
      hcoord.hasDerivAt.hasDerivWithinAt
      (hfV.differentiableOn (by norm_num) (chart p) (hmapQ hp))
    have hSub := Model2.partialU_subset hQsub hQ hp
      (hf.differentiableOn (by norm_num) p (hQsub hp))
    exact hChain.symm.trans ((Calc.partialU_congr heq hp).trans hSub)
  exact hi.of_subset_closure hleft hright interior_subset (regionII_in_closure_interior c Lambda uIn)

/-- S2-K20 source-domain adapter (arXiv v1 L.1301,L1685): Region II
in the outgoing chart, together with the cone, is dense in its interior.
This supplies the boundary hypothesis for frozen Schwarz commutation. -/
theorem regionIIV_cone_in_closure_interior {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) {Lambda : ℝ} (hLambda : Lambda < 0) (uIn : ℝ) :
    regionIIV n c Lambda uIn ∪ coneC0Minus uIn ⊆
      closure (interior (regionIIV n c Lambda uIn ∪ coneC0Minus uIn)) := by
  let g := fun u => coordV n (vCurve c Lambda u)
  have hg : Continuous g := by
    unfold g coordV vCurve
    fun_prop (disch := (first | positivity | (unfold alphaC; positivity)))
  have hRV : regionIIV n c Lambda uIn =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ g p.1 ≤ p.2 ∧ p.2 < 0} := by
    ext p
    exact SmallB151.regionIIV_iff hn c Lambda uIn p
  have hi : regionIIV n c Lambda uIn ⊆
      closure (interior (regionIIV n c Lambda uIn)) := by
    rw [hRV]
    exact above_graph_in_closure_interior hg uIn
  have hsub : regionIIV n c Lambda uIn ⊆
      regionIIV n c Lambda uIn ∪ coneC0Minus uIn := subset_union_left
  have htarget := closure_mono (interior_mono hsub)
  intro p hp
  rcases hp with hp | hp
  · exact htarget (hi hp)
  · have hpv : p.2 = 0 := hp.2.2
    have hgneg : g p.1 < 0 := by
      apply SmallB151.coordV_neg
      unfold vCurve
      have hLa := abs_pos.mpr hLambda.ne
      have hu := abs_pos.mpr hp.2.1.ne
      exact neg_neg_of_pos (by positivity)
    have hpcl : p ∈ closure (regionIIV n c Lambda uIn) := by
      rw [Metric.mem_closure_iff]
      intro eps heps
      let d := min (eps / 2) (-g p.1 / 2)
      have hd : 0 < d := lt_min (by positivity) (by linarith)
      have hde : d ≤ eps / 2 := min_le_left _ _
      have hdg : d ≤ -g p.1 / 2 := min_le_right _ _
      refine ⟨(p.1, -d), (SmallB151.regionIIV_iff hn c Lambda uIn _).2
        ⟨hp.1, hp.2.1, by change g p.1 ≤ -d; linarith, by linarith⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [hpv, sub_self, abs_zero, zero_sub, neg_neg, abs_of_pos hd,
        max_eq_right hd.le]
      linarith
    have hall : closure (regionIIV n c Lambda uIn) ⊆
        closure (interior (regionIIV n c Lambda uIn)) :=
      closure_minimal hi isClosed_closure
    exact htarget (hall hpcl)

end CriticalCollapse.MiscBGB
