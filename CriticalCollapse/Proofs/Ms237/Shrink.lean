module

public import CriticalCollapse.Proofs.Mgd230.Main

@[expose] public section

namespace CriticalCollapse.Ms237
open Set Filter Topology

/-- Numerical consequences of (S1): if `0 ≤ r ≤ δ³/(2000(1+|Λ|))`
with `0 < δ ≤ 1`, then `r ≤ 10⁻³` and `|Λ| r²/δ² ≤ 2.5·10⁻⁷`. -/
theorem shrink1_numerics {Λ δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hr0 : 0 ≤ r)
    (hS1 : r ≤ δ ^ 3 / (2000 * (1 + |Λ|))) :
    r ≤ 1 / 1000 ∧ |Λ| * r ^ 2 / δ ^ 2 ≤ 1 / 4000000 := by
  have hL := abs_nonneg Λ
  set L := |Λ| with hLdef
  have hpos : 0 < 2000 * (1 + L) := by positivity
  have hmul : r * (2000 * (1 + L)) ≤ δ ^ 3 := (le_div_iff₀ hpos).1 hS1
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hδ3' : δ ^ 3 ≤ δ ^ 2 := by
    have : δ ^ 3 = δ ^ 2 * δ := by ring
    rw [this]; nlinarith [sq_nonneg δ]
  constructor
  · nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have hsq : (r * (2000 * (1 + L))) ^ 2 ≤ (δ ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have h6 : (δ ^ 3) ^ 2 ≤ δ ^ 2 := by
      have : (δ ^ 3) ^ 2 = δ ^ 3 * δ ^ 3 := by ring
      rw [this]; nlinarith [pow_pos hδ0 3]
    have hLL : L ≤ (1 + L) ^ 2 := by nlinarith
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have : (r * (2000 * (1 + L))) ^ 2 = r ^ 2 * 4000000 * (1 + L) ^ 2 := by ring
    rw [this] at hsq
    nlinarith [mul_le_mul_of_nonneg_left hLL hr2]

/-- Graph node MG-SHRINK-1 (WCC2 l.989-991): in the
MG-CENTRE-REDUCTION setting (`D` maximal, `Λ < 0`, `ρ₀ ∈ (0,R]`, `𝔪(φ_d,ρ₀) < 1`,
`u* = a` the least `u` of the cut-off missing set, `v_p` the least `v` on it), put
`δ := 1 - 𝔪(φ_d,ρ₀)` and `r_*(u₀) := r(u₀,u*)`.  (i) The choice of `u₀⁽¹⁾` is possible, indeed
for all `u₀` in a left neighbourhood `[u₁,u*)` of `u*`: (S1)
`r_*(u₀) ≤ δ³/(2000(1+|Λ|))` holds.  (ii) For every `u₀ ∈ [0,u*)` with (S1):
`r_* ≤ 10⁻³`, `|u_B(u*) - u_B(u₀)| ≤ 2 r_*` (the Bondi-normalised `|u* - u₀|`, MG-DOMAIN, as
`u` denotes `u_B` in MASS-GAP L.275), and `|Λ| r_*²/δ² ≤ 2.5·10⁻⁷`. -/
theorem mgShrink1 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp) :
    ∀ δ : ℝ, δ = 1 - Elem.dataMass Λ R φd ρ₀ →
      (∃ u₁ ∈ Ico 0 a, ∀ u₀ ∈ Ico u₁ a,
        r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|))) ∧
      ∀ u₀ ∈ Ico 0 a, r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)) →
        r (u₀,a) ≤ 1 / 1000 ∧
        |Mg155.uB D r a - Mg155.uB D r u₀| ≤ 2 * r (u₀,a) ∧
        |Λ| * r (u₀,a) ^ 2 / δ ^ 2 ≤ 1 / 4000000 := by
  intro δ hδ
  have hd := hmax.1
  have hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
  have hK : ((domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}).Nonempty :=
    ⟨(a,vp),hvFirst.1⟩
  obtain ⟨ha0,-,-⟩ := (Geom.mgFirst_lexFirstSingularity hd hρ.1 hρ.2 hK).2
    a vp haFirst hvFirst
  have hreg := Mg155.mgReg_regularRegion hΛ hd hρ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
  have hpos : 0 < δ ^ 3 / (2000 * (1 + |Λ|)) := by positivity
  refine ⟨?_, ?_⟩
  · -- (i) existence
    have hev : ∀ᶠ u in 𝓝[<] a, r (u,a) < δ ^ 3 / (2000 * (1 + |Λ|)) :=
      (hcentre.2.2.2.2.2.2).eventually (gt_mem_nhds hpos)
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    have hla : l < a := hl
    refine ⟨max 0 ((l + a) / 2), ⟨le_max_left _ _, max_lt ha0 (by linarith)⟩, ?_⟩
    intro u₀ hu₀
    exact (hls ⟨by linarith [le_max_right 0 ((l + a) / 2), hu₀.1], hu₀.2⟩).le
  · intro u₀ hu hS1
    have hmem : (u₀,a) ∈ D := hDp (Mg155.mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩)
    have hr0 : 0 ≤ r (u₀,a) := (hd.2.2.2.2.2.2.1 _ hmem).1
    have hnum := shrink1_numerics hδ0 hδ1 hr0 hS1
    have hmono : Mg155.uB D r u₀ ≤ Mg155.uB D r a :=
      (Mgd230.uB_strictMono hd hDp hΛ ha0.le ⟨hu.1, hu.2.le⟩ ⟨ha0.le, le_rfl⟩ hu.2).le
    refine ⟨hnum.1, ?_, hnum.2⟩
    rw [abs_of_nonneg (sub_nonneg.2 hmono)]
    exact Mgd230.mgDomain_timeWidth hd hΛ hDp hu

end CriticalCollapse.Ms237
