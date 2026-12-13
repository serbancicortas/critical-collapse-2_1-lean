module

public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Rii283

open Set MeasureTheory

/-- The source integration/ bootstrap domain `ℛ^II_{u,v}` in the original coordinates
(arXiv v1 L.1553–1554): the `(u,V)` integration region pulled back by the increasing `V(v)`
chart, as authorized by the source's coordinate convention at L.1495. -/
noncomputable def regionIIUVRect (c Λ uIn u v : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ regionII c Λ uIn ∧ u ≤ p.1 ∧ p.1 ≤ uCurve c Λ v ∧
    vCurve c Λ p.1 ≤ p.2 ∧ p.2 ≤ v}

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608–1615): the full outgoing segment from `𝒞` to a bootstrap point stays
inside the source bootstrap domain. -/
lemma vertical_mem_regionIIUVRect {c Λ uIn u v : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionIIUVRect c Λ uIn u v) {t : ℝ}
    (ht : t ∈ Icc (vCurve c Λ p.1) p.2) : (p.1, t) ∈ regionIIUVRect c Λ uIn u v := by
  exact ⟨⟨hp.1.1, hp.1.2.1, ht.1, ht.2.trans_lt hp.1.2.2.2⟩,
    hp.2.1, hp.2.2.1, ht.1, ht.2.trans hp.2.2.2.2⟩

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608–1615): outgoing slice derivatives are the frozen within-domain
partial derivatives, including slice endpoints. -/
lemma vertical_slice_hasDerivWithinAt {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {S : Set ℝ} {u t : ℝ} (hf : DifferentiableOn ℝ f D)
    (hm : MapsTo (fun v => (u, v)) S D) (ht : t ∈ S) :
    HasDerivWithinAt (fun v => f (u, v)) (partialV D f (u, t)) S t := by
  have hd := (hf _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t S u).prodMk (hasDerivWithinAt_id t S)) hm
  simpa only [Function.comp_def, id_eq, partialV] using hd

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608–1615): interior points of each nontrivial outgoing slice are accumulated
by interior points of the actual source domain; this proves the geometric input for
Schwarz–Clairaut instead of adding it to the node hypotheses. -/
lemma outgoing_slice_mem_closure_interior {c Λ uIn u v : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hcorner : (u, v) ∈ regionII c Λ uIn) {p : ℝ × ℝ}
    (hp : p ∈ regionIIUVRect c Λ uIn u v) {t : ℝ}
    (ht : t ∈ Ioo (vCurve c Λ p.1) p.2) :
    (p.1, t) ∈ closure (interior (regionIIUVRect c Λ uIn u v)) := by
  have hc0 := sq_pos_of_ne_zero hc
  have hpu : p.1 < uCurve c Λ v := by
    apply lt_of_le_of_ne hp.2.2.1
    intro he
    have hvc : vCurve c Λ p.1 = v := by rw [he, Riid288.vCurve_uCurve hc0 hΛ hcorner.2.2.2]
    linarith only [ht.1, ht.2, hp.2.2.2.2, hvc]
  have hut : u < uCurve c Λ v := hp.2.1.trans_lt hpu
  have hvc : Continuous (vCurve c Λ) := by
    have he : vCurve c Λ = fun x : ℝ => -(Riid288.curveK c Λ * |x| ^ (c ^ 2 + 2)) := by
      funext x
      exact Riid288.vCurve_eq hc0 x
    rw [he]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 2)).comp continuous_abs)).neg
  let B : Set (ℝ × ℝ) := Icc u (uCurve c Λ v) ×ˢ Iic v
  let O : Set (ℝ × ℝ) := {q | q.1 < 0 ∧ q.2 < 0 ∧ vCurve c Λ q.1 < q.2}
  have hO : IsOpen O := (isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt (hvc.comp continuous_fst) continuous_snd))
  have hqO : (p.1, t) ∈ O := ⟨hp.1.2.1, ht.2.trans hp.1.2.2.2, ht.1⟩
  have hqB : (p.1, t) ∈ closure (interior B) := by
    dsimp [B]
    rw [interior_prod_eq, closure_prod_eq, closure_interior_Icc hut.ne, interior_Iic, closure_Iio]
    exact ⟨⟨hp.2.1, hp.2.2.1⟩, ht.2.le.trans hp.2.2.2.2⟩
  have hq : (p.1, t) ∈ closure (interior (B ∩ O)) := by
    rw [interior_inter, hO.interior_eq]
    exact hO.closure_inter ⟨hqB, hqO⟩
  apply (closure_mono (interior_mono (show B ∩ O ⊆ regionIIUVRect c Λ uIn u v from ?_))) hq
  rintro q ⟨hB, hOq⟩
  exact ⟨⟨hcorner.1.trans hB.1.1, hOq.1, hOq.2.2.le, hOq.2.1⟩,
    hB.1.1, hB.1.2, hOq.2.2.le, hB.2⟩

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608–1615): the two exact outgoing-slice integral identities used for `r`
and `∂u r`, derived from the actual within-domain double-null equations. -/
theorem preliminaryBoundsII_slice_identities {c Λ uIn u v : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hcorner : (u, v) ∈ regionII c Λ uIn)
    (D : Set (ℝ × ℝ)) (hsub : regionIIUVRect c Λ uIn u v ⊆ D)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ regionIIUVRect c Λ uIn u v) :
    r p - r (p.1, vCurve c Λ p.1) =
      ∫ t in vCurve c Λ p.1..p.2, partialV D r (p.1, t) ∧
    partialU D r p - partialU D r (p.1, vCurve c Λ p.1) =
      (Λ / 2) * (∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)) := by
  let a := vCurve c Λ p.1
  let b := p.2
  have hab : a ≤ b := hp.2.2.2.1
  have hmap : MapsTo (fun t => (p.1, t)) (Icc a b) D :=
    fun t ht => hsub (vertical_mem_regionIIUVRect hp ht)
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hr3.of_le (by norm_num)
  have hu2 : ContDiffOn ℝ 2 (partialU D r) D := DoubleNull.contDiffOn_partialU hr3 hsol.2.1
  have hu1 : ContDiffOn ℝ 1 (partialU D r) D := hu2.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV hr3 hsol.2.1
  have hcPair : ContinuousOn (fun t : ℝ => (p.1, t)) (Icc a b) := continuous_const.prodMk continuous_id |>.continuousOn
  have hcontR := hr1.continuousOn.comp hcPair hmap
  have hcontU := hu1.continuousOn.comp hcPair hmap
  have hcontV := hv2.continuousOn.comp hcPair hmap
  have hIdR : (∫ t in a..b, partialV D r (p.1, t)) = r (p.1, b) - r (p.1, a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontR
      (fun t ht => (vertical_slice_hasDerivWithinAt (hr1.differentiableOn one_ne_zero) hmap
        ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hcontV.intervalIntegrable_of_Icc hab)
  have hcontSource : ContinuousOn (fun t : ℝ => (Λ / 2) * (Ω2 (p.1, t) * r (p.1, t))) (Icc a b) :=
    continuousOn_const.mul ((hsol.2.2.1.continuousOn.comp hcPair hmap).mul hcontR)
  have hIdU : (∫ t in a..b, (Λ / 2) * (Ω2 (p.1, t) * r (p.1, t))) =
      partialU D r (p.1, b) - partialU D r (p.1, a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontU _
      (hcontSource.intervalIntegrable_of_Icc hab)
    intro t ht
    have hpt := hmap ⟨ht.1.le, ht.2.le⟩
    have hw := (hsol.2.2.2.2.2.2 _ hpt).2.1
    have hcomm := DoubleNull.partialU_partialV_comm hr2 hsol.2.1 hpt
      ((closure_mono (interior_mono hsub)) (outgoing_slice_mem_closure_interior hc hΛ hcorner hp ht))
    have hPDE : partialV D (partialU D r) (p.1, t) = (Λ / 2) * (Ω2 (p.1, t) * r (p.1, t)) := by
      rw [hcomm] at hw
      linarith only [hw]
    have hd := (vertical_slice_hasDerivWithinAt (hu1.differentiableOn one_ne_zero) hmap
      ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rwa [hPDE] at hd
  refine ⟨?_, ?_⟩
  · simpa only [Prod.eta] using hIdR.symm
  · rw [intervalIntegral.integral_const_mul] at hIdU
    simpa only [Prod.eta] using hIdU.symm

end CriticalCollapse.Rii283
