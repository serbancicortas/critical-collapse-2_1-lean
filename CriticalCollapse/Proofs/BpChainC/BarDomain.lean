module

public import CriticalCollapse.Proofs.BpChainC.ModelCurve
public import CriticalCollapse.Proofs.BpChainC.PerturbationGeometry

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292

/-- BP-PERT#improve-A0-A2-A1, within-domain calculus at the source
rectangle edges: every point of the actual exterior bar domain is a limit
of its interior. The proof includes both initial-cone corners and the
outer finite-cone edge; no nondegeneracy of a chosen bootstrap box is needed. -/
theorem bar_mem_closure_interior {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ datum : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hd : IsDevelopment 3 Λ R datum D O r phi)
    (hDu : ∀ q ∈ D, q.1 < vStar) {q : ℝ × ℝ}
    (hq : q ∈ barD r0 vStar D) : q ∈ closure (interior (barD r0 vStar D)) := by
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  obtain ⟨p,⟨hp,hpv⟩,rfl⟩ := hq
  change vStar ≤ p.2 at hpv
  have hpT := hd.2.1 hp
  have hpu := hDu p hp
  obtain ⟨U,hU,hDU⟩ := hd.2.2.1
  have hpU : p ∈ U := by rw [hDU] at hp; exact hp.1
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  let δ := min (ε/4) (min ((vStar-p.1)/4) ((2*R-vStar)/4))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith [hvStar.2]))
  have hδε : δ ≤ ε/4 := min_le_left _ _
  have hδu : δ ≤ (vStar-p.1)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδv : δ ≤ (2*R-vStar)/4 := (min_le_right _ _).trans (min_le_right _ _)
  let p' : ℝ × ℝ := (p.1+δ,max p.2 (vStar+δ))
  have hpu' : p'.1 ∈ Ico 0 vStar := ⟨by dsimp [p']; linarith [hpT.1],by dsimp [p']; linarith⟩
  have hpv' : vStar < p'.2 := by dsimp [p']; linarith [le_max_right p.2 (vStar+δ)]
  have hpvTop : p'.2 ≤ 2*R := max_le hpT.2.2 (by linarith)
  have hp'D : p' ∈ D := by
    rw [hDU]
    refine ⟨hball ?_,hpu'.1, hpu'.2.le.trans hpv'.le,hpvTop⟩
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    apply max_lt
    · dsimp [p']
      rw [show p.1+δ-p.1=δ by ring,abs_of_pos hδ]
      linarith
    · have hdv0 : 0 ≤ p'.2-p.2 := sub_nonneg.mpr (le_max_left _ _)
      have hdv : p'.2-p.2 ≤ δ := by
        dsimp [p']
        apply sub_le_iff_le_add.mpr
        exact max_le (by linarith) (by linarith)
      rw [abs_of_nonneg hdv0]
      linarith
  let uTop := incomingGauge r0 vStar p'.1
  let vTop := p'.2-vStar
  have huTop := hf.mapsTo hpu'
  have hpuI : p.1 ∈ Ico 0 vStar := ⟨hpT.1,hpu⟩
  have hpbar := hf.mapsTo hpuI
  have hpuLt : incomingGauge r0 vStar p.1 < uTop :=
    hf.strictMonoOn hpuI hpu' (by dsimp [p']; linarith)
  have hvTop : 0 < vTop := sub_pos.mpr hpv'
  have hbox : Icc (-vStar) uTop ×ˢ Icc 0 vTop ⊆ barD r0 vStar D := by
    intro z hz
    have hzu : z.1 ∈ Ico (-vStar) 0 := ⟨hz.1.1,hz.1.2.trans_lt huTop.2⟩
    have hzi := hf.mapsTo_inv hzu
    have hiLe : incomingInverse r0 vStar z.1 ≤ p'.1 := by
      by_contra hn
      have hh := hf.strictMonoOn hpu' hzi (lt_of_not_ge hn)
      rw [hf.rightInvOn hzu] at hh
      exact (not_lt_of_ge hz.1.2) hh
    have hzT : (incomingInverse r0 vStar z.1,z.2+vStar) ∈ domainOfDependence R :=
      ⟨hzi.1,by linarith [hzi.2,hz.2.1],by dsimp [vTop] at hz; linarith [hz.2.2]⟩
    refine ⟨(incomingInverse r0 vStar z.1,z.2+vStar),⟨?_,by dsimp; linarith [hz.2.1]⟩,?_⟩
    · exact hd.2.2.2.1 p' hp'D _ hzT hiLe (by dsimp [vTop] at hz; linarith [hz.2.2])
    · simp only [barMap,hf.rightInvOn hzu,add_sub_cancel_right,Prod.mk.eta]
  apply rectangle_mem_closure_interior (hpbar.1.trans_lt hpuLt) hvTop hbox
  exact ⟨⟨hpbar.1,hpuLt.le⟩,by change 0 ≤ p.2-vStar; linarith,
    by change p.2-vStar ≤ p'.2-vStar; linarith [le_max_left p.2 (vStar+δ)]⟩

end CriticalCollapse.BpChainC
