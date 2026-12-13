module

public import CriticalCollapse.Proofs.Riasm275.Cut
public import CriticalCollapse.Proofs.Riabc272.Assembly

@[expose] public section
namespace CriticalCollapse.Riasm275
open Set Filter Topology Riabc272 Ri211 Geom LocRi191 Gcc258 CentreExt
open scoped ContDiff

/-- Graph node RIA-SM: the source C² solution has
regularity C^k × C^(k+1) × C^k for every k ≥ 2. The C^k bootstrap
contains each compact cutoff; centre-triangle uniqueness identifies its
fields with the given solution on a relative neighbourhood of every point. -/
theorem riaSm_finite {k : ℕ} (hk : 2 ≤ k) {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ContDiffOn ℝ k Ω (regionK (c^2) K uIn) ∧
    ContDiffOn ℝ (k+1 : ℕ) r (regionK (c^2) K uIn) ∧
    ContDiffOn ℝ k φ (regionK (c^2) K uIn) := by
  have hlocal (p : ℝ × ℝ) (hp : p ∈ regionK (c^2) K uIn) :
      ContDiffWithinAt ℝ k Ω (regionK (c^2) K uIn) p ∧
      ContDiffWithinAt ℝ (k+1 : ℕ) r (regionK (c^2) K uIn) p ∧
      ContDiffWithinAt ℝ k φ (regionK (c^2) K uIn) p := by
    obtain ⟨s,hs0,hps,hpS⟩ := riaBc_cut_exhausts hK huIn hp
    have hus : uIn < s := by linarith [hs0.1]
    obtain ⟨η,_,XL,d,_,_,_,hPD,_⟩ := riaSm_cut hk hΛ hc hc1 hK hus hs0.2 hcut
    have htri {q : ℝ × ℝ} (hq : q ∈ regionCut (c^2) K uIn s) :
        centreTriangle q.1 q.2 ⊆ d.domain := by
      intro z hz
      exact hPD ⟨riaEs_region_triangle (sq_nonneg c) hK hq.1 hz,hz.2.2.trans hq.2⟩
    have hagree : EqOn Ω d.lapse (regionCut (c^2) K uIn s) ∧
        EqOn r d.radius (regionCut (c^2) K uIn s) ∧
        EqOn φ d.scalar (regionCut (c^2) K uIn s) := by
      have he (q : ℝ × ℝ) (hq : q ∈ regionCut (c^2) K uIn s) :=
        gtContC_compareAt hΛ hs (gtContU_solution_two d.solution) hq.1.2.2.1
          (riaEs_region_triangle (sq_nonneg c) hK hq.1) (htri hq) hpos
          (fun z hz hlt => d.positive z hz hlt.ne)
          (fun t ht => hcentre t (riaEs_region_triangle (sq_nonneg c) hK hq.1
            ⟨ht.1,le_rfl,ht.2⟩))
          (fun t ht => d.centre (t,t) ⟨htri hq ⟨ht.1,le_rfl,ht.2⟩,rfl⟩)
      exact ⟨fun q hq => (he q hq).1,fun q hq => (he q hq).2.1,
        fun q hq => (he q hq).2.2⟩
    let S := regionK (c^2) K uIn ∩ {q : ℝ × ℝ | q.2 < s}
    have hpS' : p ∈ S := ⟨hp,hps⟩
    have hSP : S ⊆ regionCut (c^2) K uIn s := fun q hq => ⟨hq.1,(show q.2 < s from hq.2).le⟩
    have hg : S =ᶠ[𝓝 p] regionK (c^2) K uIn := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hps] with q hq
      exact propext ⟨fun h => h.1,fun h => ⟨h,hq⟩⟩
    exact ⟨(((d.solution.2.2.1.mono (hSP.trans hPD)) p hpS').congr_of_mem
        (hagree.1.mono hSP) hpS').congr_set hg,
      (((d.solution.2.2.2.1.mono (hSP.trans hPD)) p hpS').congr_of_mem
        (hagree.2.1.mono hSP) hpS').congr_set hg,
      (((d.solution.2.2.2.2.1.mono (hSP.trans hPD)) p hpS').congr_of_mem
        (hagree.2.2.mono hSP) hpS').congr_set hg⟩
  exact ⟨fun p hp => (hlocal p hp).1,fun p hp => (hlocal p hp).2.1,
    fun p hp => (hlocal p hp).2.2⟩

/-- Graph node RIA-SM: the RIA-BC
centre-normalized C² solution is C^∞ on the entire Region I, in the
ContDiffOn sense including Gamma, the initial edge, and the outer edge.
The original RIA-BC threshold works for all orders. -/
theorem riaSm {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ContDiffOn ℝ ∞ Ω (regionK (c^2) K uIn) ∧
    ContDiffOn ℝ ∞ r (regionK (c^2) K uIn) ∧
    ContDiffOn ℝ ∞ φ (regionK (c^2) K uIn) := by
  have hfinite (n : ℕ) := riaSm_finite (le_max_right n 2) hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ ((max n 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (le_max_left n 2)
  have hle' (n : ℕ) : (n : WithTop ℕ∞) ≤ ((max n 2 + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : n ≤ max n 2 + 1)
  exact ⟨contDiffOn_infty.2 fun n => (hfinite n).1.of_le (hle n),
    contDiffOn_infty.2 fun n => (hfinite n).2.1.of_le (hle' n),
    contDiffOn_infty.2 fun n => (hfinite n).2.2.of_le (hle n)⟩

end CriticalCollapse.Riasm275
