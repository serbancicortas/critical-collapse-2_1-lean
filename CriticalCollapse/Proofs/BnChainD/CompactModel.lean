module

public import CriticalCollapse.Proofs.BnChainD.MovingC2
public import CriticalCollapse.Proofs.BnChainD.MovingEquations

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14

/-- Graph node BNC-05#compactness:
construct one actual C2 limit of the moving three-field sequence,
with ALL five frozen equations, the positive lapse and outgoing-slope
bounds, and ALL four centre conditions for the limiting datum. The
same subsequence/fields carry compact C2 convergence and the C2,1
coordinate-jet bound. No field, equation, radius C3 regularity, lower
bound or centre normalization of the limit is assumed. Inputs here
are the source analytic family data; full named predecessor
instantiation is not asserted by this assembly lemma. -/
theorem bnc05_compact_model_limit {a u X Λ C m c : ℝ}
    (hu : a < u) (hX : u < X) (hC : 0 ≤ C) (hm : 0 < m)
    {un Xn : ℕ → ℝ} (hgeom : ∀ n, a < un n ∧ un n < Xn n)
    (hlu : Tendsto un atTop (𝓝 u)) (hlX : Tendsto Xn atTop (𝓝 X))
    {f : ℕ → Fin 3 → ℝ × ℝ → ℝ} {dn : ℕ → ℝ → ℝ} {datum : ℝ → ℝ}
    (hreg : ∀ n j, ContDiffOn ℝ 3 (f n j) (bnc04Domain a (un n) (Xn n)))
    (hbound : ∀ n j, JetDist 3 (bnc04Domain a (un n) (Xn n)) (f n j) (fun _ => 0) C)
    (hsol : ∀ n, IsDoubleNullSolution 2 Λ (bnc04Domain a (un n) (Xn n)) (f n 0) (f n 1) (f n 2))
    (hlower : ∀ n, ∀ p ∈ bnc04Domain a (un n) (Xn n),
      m ≤ f n 0 p ∧ c ≤ partialV (bnc04Domain a (un n) (Xn n)) (f n 1) p)
    (hcentre : ∀ n, ∀ t ∈ Icc a (un n),
      f n 1 (t,t) = 0 ∧ partialV (bnc04Domain a (un n) (Xn n)) (f n 1) (t,t) = 1/2 ∧
      f n 0 (t,t) = 1 ∧ f n 2 (t,t) = dn n t)
    (hdata : ∀ t ∈ Ico a u, Tendsto (fun n => dn n t) atTop (𝓝 (datum t))) :
    ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 2 Λ (bnc05OpenPolygon a u X) (g 0) (g 1) (g 2) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
        ∀ j, TendstoUniformlyOn
          (fun n p => bnc05Jet (bnc04Domain a (un (σ n)) (Xn (σ n))) (f (σ n) j) p)
          (bnc05Jet (bnc05OpenPolygon a u X) (g j)) atTop Q) ∧
      (∀ j, ∀ p ∈ bnc05OpenPolygon a u X, ‖bnc05Jet (bnc05OpenPolygon a u X) (g j) p‖ ≤ C) ∧
      (∀ j, LipschitzOnWith ⟨2*C,by positivity⟩
        (bnc05Jet (bnc05OpenPolygon a u X) (g j)) (bnc05OpenPolygon a u X)) ∧
      (∀ p ∈ bnc05OpenPolygon a u X,
        m ≤ g 0 p ∧ c ≤ partialV (bnc05OpenPolygon a u X) (g 1) p) ∧
      ∀ t ∈ Ico a u, g 1 (t,t) = 0 ∧ partialV (bnc05OpenPolygon a u X) (g 1) (t,t) = 1/2 ∧
        g 0 (t,t) = 1 ∧ g 2 (t,t) = datum t := by
  let S := bnc05OpenPolygon a u X
  let D (n : ℕ) := bnc04Domain a (un n) (Xn n)
  obtain ⟨σ,g,hσ,hg,hlim,hsize,hlip⟩ := bnc05_moving_c2_compactness hu hX hC hgeom hlu hlX hreg hbound
  have hmem (p : ℝ × ℝ) (hp : p ∈ S) : ∀ᶠ n in atTop, p ∈ D (σ n) := by
    have hh := bnc05_compact_eventually_in_polygons (hlu.comp hσ.tendsto_atTop)
      (hlX.comp hσ.tendsto_atTop) isCompact_singleton (singleton_subset_iff.mpr hp)
    filter_upwards [hh] with n hn
    exact hn (mem_singleton p)
  have hpoint (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) (k : Fin 7) :
      Tendsto (fun n => bnc05Jet (D (σ n)) (f (σ n) j) p k) atTop
        (𝓝 (bnc05Jet S (g j) p k)) :=
    (continuous_apply k).tendsto _ |>.comp
      ((hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at (mem_singleton p))
  have hlow (p : ℝ × ℝ) (hp : p ∈ S) : m ≤ g 0 p ∧ c ≤ partialV S (g 1) p := by
    have h0 := hpoint 0 p hp 0
    have h1 := hpoint 1 p hp 2
    simp [bnc05Jet] at h0 h1
    constructor
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds h0
      filter_upwards [hmem p hp] with n hn
      exact (hlower _ p hn).1
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds h1
      filter_upwards [hmem p hp] with n hn
      exact (hlower _ p hn).2
  have hconv := (bnc05_polygon_dense hu hX).1
  have hint : (interior S).Nonempty :=
    (Cext206.bn17_interior_nonempty hu hX).mono
      (isOpen_interior.subset_interior_iff.mpr (bnc05_open_polygon_uniqueDiff hu hX).1)
  have hacc : S ⊆ closure (interior S) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have hmodel := bnc05_moving_model_equations (bnc05_open_polygon_uniqueDiff hu hX).2 hacc
    (fun n => hsol (σ n)) hmem (hg 0) (hg 1) (hg 2) (fun p hp => hm.trans_le (hlow p hp).1)
    (fun p hp => (hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) 0).tendsto_at (mem_singleton p))
    (fun p hp => (hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) 1).tendsto_at (mem_singleton p))
    (fun p hp => (hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) 2).tendsto_at (mem_singleton p))
  refine ⟨σ,g,hσ,hmodel,hlim,hsize,hlip,hlow,?_⟩
  intro t ht
  have hp : (t,t) ∈ S := ⟨ht.1,ht.2,le_rfl,ht.2.trans hX⟩
  have hcenterEv : ∀ᶠ n in atTop,
      f (σ n) 1 (t,t) = 0 ∧ partialV (D (σ n)) (f (σ n) 1) (t,t) = 1/2 ∧
      f (σ n) 0 (t,t) = 1 ∧ f (σ n) 2 (t,t) = dn (σ n) t := by
    filter_upwards [(hlu.comp hσ.tendsto_atTop).eventually (eventually_gt_nhds ht.2)] with n hn
    exact hcentre (σ n) t ⟨ht.1,hn.le⟩
  have hR := hpoint 1 (t,t) hp 0
  have hV := hpoint 1 (t,t) hp 2
  have hO := hpoint 0 (t,t) hp 0
  have hP := hpoint 2 (t,t) hp 0
  simp [bnc05Jet] at hR hV hO hP
  exact ⟨tendsto_nhds_unique hR (tendsto_const_nhds.congr' (hcenterEv.mono (fun n hn => hn.1.symm))),
    tendsto_nhds_unique hV (tendsto_const_nhds.congr' (hcenterEv.mono (fun n hn => hn.2.1.symm))),
    tendsto_nhds_unique hO (tendsto_const_nhds.congr' (hcenterEv.mono (fun n hn => hn.2.2.1.symm))),
    tendsto_nhds_unique hP (((hdata t ht).comp hσ.tendsto_atTop).congr'
      (hcenterEv.mono (fun n hn => hn.2.2.2.symm)))⟩

end CriticalCollapse.BnChainD
