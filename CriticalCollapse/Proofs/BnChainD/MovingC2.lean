module

public import CriticalCollapse.Proofs.BnChainD.MovingJets
public import CriticalCollapse.Proofs.BnChainD.JetReconstruction
public import CriticalCollapse.Proofs.BnChainD.ExhaustionLocality

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14

/-- Graph node BNC-05#compactness:
actual C3 fields on the moving polygons have ONE subsequence converging
in all ordered C2 jets on EVERY compact of K0-minus to ONE classical C2
triple. This reconstructs the derivatives, glues the local limits, and
includes compact sets touching the initial edge and Gamma. No limit,
jet-compatibility condition or local reconstruction is an input. -/
theorem bnc05_moving_c2_compactness {a u X C : ℝ}
    (hu : a < u) (hX : u < X) (hC : 0 ≤ C)
    {un Xn : ℕ → ℝ} (hgeom : ∀ n, a < un n ∧ un n < Xn n)
    (hlu : Tendsto un atTop (𝓝 u)) (hlX : Tendsto Xn atTop (𝓝 X))
    {f : ℕ → Fin 3 → ℝ × ℝ → ℝ}
    (hreg : ∀ n j, ContDiffOn ℝ 3 (f n j) (bnc04Domain a (un n) (Xn n)))
    (hbound : ∀ n j, JetDist 3 (bnc04Domain a (un n) (Xn n)) (f n j) (fun _ => 0) C) :
    ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      (∀ j, ContDiffOn ℝ 2 (g j) (bnc05OpenPolygon a u X)) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
        ∀ j, TendstoUniformlyOn
          (fun n p => bnc05Jet (bnc04Domain a (un (σ n)) (Xn (σ n))) (f (σ n) j) p)
          (bnc05Jet (bnc05OpenPolygon a u X) (g j)) atTop Q) ∧
      (∀ j, ∀ p ∈ bnc05OpenPolygon a u X,
        ‖bnc05Jet (bnc05OpenPolygon a u X) (g j) p‖ ≤ C) ∧
      ∀ j, LipschitzOnWith ⟨2*C,by positivity⟩
        (bnc05Jet (bnc05OpenPolygon a u X) (g j)) (bnc05OpenPolygon a u X) := by
  let D (n : ℕ) := bnc04Domain a (un n) (Xn n)
  let Q (m : ℕ) := bnc05Exhaustion a u X m
  let S := bnc05OpenPolygon a u X
  have hQ (m : ℕ) : Q m ⊆ S := by
    intro p hp
    change p ∈ bnc05OpenPolygon a u X
    rw [← (bnc05_exhaustion hu hX).2.2.1]
    exact mem_iUnion.mpr ⟨m,hp⟩
  obtain ⟨σ,q,hσ,hqcont,hql⟩ := bnc05_moving_jet_compactness hu hX hC hgeom hlu hlX hreg hbound
  let g (j : Fin 3) (p : ℝ × ℝ) := q p j 0
  have hField (m : ℕ) (j : Fin 3) : TendstoUniformlyOn
      (fun n p => bnc05Jet (D (σ n)) (f (σ n) j) p) (fun p => q p j) atTop (Q m) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hql m) δ hδ] with n hn p hp
    have hh := norm_le_pi_norm (q p-(fun j => bnc05Jet (D (σ n)) (f (σ n) j) p)) j
    simpa only [dist_eq_norm,Pi.sub_apply] using hh.trans_lt (hn p hp)
  have hLocal (m : ℕ) (j : Fin 3) : ContDiffOn ℝ 2 (g j) (Q m) ∧
      EqOn (bnc05Jet (Q m) (g j)) (fun p => q p j) (Q m) := by
    have hK := (bnc05_exhaustion hu hX).1 m
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (bnc05_compact_eventually_in_polygons (hlu.comp hσ.tendsto_atTop)
        (hlX.comp hσ.tendsto_atTop) hK.1 (hQ m))
    have hsub (n : ℕ) : Q m ⊆ D (σ (n+N)) := hN _ (by omega)
    have hlTail := (bnc07_uniform_tail_iff N).mpr (hField m j)
    have hlLocal : TendstoUniformlyOn
        (fun n p => bnc05Jet (Q m) (f (σ (n+N)) j) p) (fun p => q p j) atTop (Q m) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlTail δ hδ] with n hn p hp
      rw [bnc05_jet_subset (hsub n) hK.2.2.1
        (Cext206.bn17_uniqueDiff (hgeom _).1 (hgeom _).2)
        ((hreg _ j).of_le (by norm_num)) hp]
      exact hn p hp
    obtain ⟨hgc,_,hge⟩ := bnc05_reconstruct_compact_jet hK.2.1 hK.2.2.1 hK.2.2.2
      (fun n => ((hreg _ j).of_le (by norm_num)).mono (hsub n)) hlLocal
    exact ⟨hgc,hge⟩
  have hg (j : Fin 3) : ContDiffOn ℝ 2 (g j) S :=
    bnc05_exhaustion_contDiffOn hu hX (fun m => (hLocal m j).1)
  have hGlobal (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      bnc05Jet S (g j) p = q p j := by
    have hp' : p ∈ bnc05OpenPolygon a u X := hp
    rw [← (bnc05_exhaustion hu hX).2.2.1] at hp'
    obtain ⟨m,hm⟩ := mem_iUnion.mp hp'
    exact (bnc05_jet_subset (hQ m) ((bnc05_exhaustion hu hX).1 m).2.2.1
      (bnc05_open_polygon_uniqueDiff hu hX).2 (hg j) hm).symm.trans ((hLocal m j).2 hm)
  have hLim (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ S) (j : Fin 3) :
      TendstoUniformlyOn (fun n p => bnc05Jet (D (σ n)) (f (σ n) j) p)
        (bnc05Jet S (g j)) atTop K := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp ((bnc05_exhaustion hu hX).2.2.2 K hK hKS)
    exact ((hField m j).mono (hm m le_rfl)).congr_right
      (fun p hp => (hGlobal j p (hKS hp)).symm)
  have hpoint (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      Tendsto (fun n => bnc05Jet (D (σ n)) (f (σ n) j) p) atTop
        (𝓝 (bnc05Jet S (g j) p)) :=
    (hLim {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at (mem_singleton p)
  have hfinite (n : ℕ) (j : Fin 3) := bnc05_finite_jet_bounds
    (Cext206.bn17_convex a (un n) (Xn n))
    (Cext206.bn17_uniqueDiff (hgeom n).1 (hgeom n).2) hC (hreg n j) (hbound n j)
  refine ⟨σ,g,hσ,hg,hLim,?_,?_⟩
  · intro j p hp
    apply le_of_tendsto (hpoint j p hp).norm
    have hev := bnc05_compact_eventually_in_polygons (hlu.comp hσ.tendsto_atTop)
      (hlX.comp hσ.tendsto_atTop) isCompact_singleton (singleton_subset_iff.mpr hp)
    filter_upwards [hev] with n hn
    exact (hfinite (σ n) j).2.1 p (hn (mem_singleton p))
  · intro j
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp z hz
    apply le_of_tendsto_of_tendsto ((hpoint j p hp).dist (hpoint j z hz)) tendsto_const_nhds
    have hset : ({p,z} : Set (ℝ × ℝ)) ⊆ S := by
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact hp
      · exact (mem_singleton_iff.mp ht) ▸ hz
    have hev := bnc05_compact_eventually_in_polygons (hlu.comp hσ.tendsto_atTop)
      (hlX.comp hσ.tendsto_atTop) (isCompact_singleton.insert p) hset
    filter_upwards [hev] with n hn
    exact (hfinite (σ n) j).2.2 p (hn (by simp)) z (hn (by simp))

end CriticalCollapse.BnChainD
