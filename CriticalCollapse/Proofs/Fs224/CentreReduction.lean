module

public import CriticalCollapse.Proofs.Fs224.FirstSingularity
public import CriticalCollapse.Proofs.Mg155.Gauge

@[expose] public section
namespace CriticalCollapse.Fs224
open Set Filter Topology

/-- Graph node MG-CENTRE-REDUCTION: under the
mass-gap hypotheses the lexicographically first missing point is a centre point,
its punctured centre triangle is in the regular cutoff region, and the incoming
radius is at most half the distance to the endpoint and tends to zero. The endpoint
may be the top vertex when the cutoff radius is R. -/
theorem mgCentreReduction {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {uStar vp : ℝ}
    (hu : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} uStar)
    (hv : IsLeast {v | (uStar,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp) :
    vp = uStar ∧ (uStar,vp) = (uStar,uStar) ∧ (uStar,uStar) ∉ D ∧
      Mg155.deltaP uStar ⊆ D ∩ {q | q.2 ≤ 2*ρ₀} ∧ uStar ≤ 2*ρ₀ ∧
      (∀ u ∈ Ico 0 uStar, r (u,uStar) ≤ (uStar-u)/2) ∧
      Tendsto (fun u => r (u,uStar)) (nhdsWithin uStar (Iio uStar)) (nhds 0) := by
  have hd := hmax.1
  have hK : ((domainOfDependence R \ D) ∩ {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}).Nonempty :=
    ⟨(uStar,vp),hv.1⟩
  obtain ⟨hu0,hp,-⟩ := (Geom.mgFirst_lexFirstSingularity hd hρ.1 hρ.2 hK).2
    uStar vp hu hv
  have hreg := (Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2
  have hc : uStar = vp := gt25a hmax hΛ hp (fun x hx =>
    (hreg x (hp.2 hx) (hx.1.2.2.trans hv.1.2)).1.le)
  have he : (uStar,vp) = (uStar,uStar) := Prod.ext rfl hc.symm
  have hp' : Geom.IsFirstSingularPoint R D (uStar,uStar) := he ▸ hp
  have hcut : uStar ≤ 2*ρ₀ := hc ▸ hv.1.2
  have hdelta : Mg155.deltaP uStar ⊆ D ∩ {q | q.2 ≤ 2*ρ₀} := by
    intro x hx
    have hx' := Mg155.mem_deltaP_iff.mp hx
    refine ⟨hp'.2 ⟨⟨⟨hx'.1,hx'.2.1,hx'.2.2.1.trans hp'.1.1.2.2⟩,
      hx'.2.2.2.le,hx'.2.2.1⟩,hx.2⟩,hx'.2.2.1.trans hcut⟩
  have hradius : ∀ u ∈ Ico 0 uStar,
      0 ≤ r (u,uStar) ∧ r (u,uStar) ≤ (uStar-u)/2 := by
    intro u huI
    have hx : (u,uStar) ∈ Mg155.deltaP uStar :=
      Mg155.mem_deltaP_iff.mpr ⟨huI.1,huI.2.le,le_rfl,huI.2⟩
    exact BpMon4.gt08_radiusFlatBound hd hΛ (hdelta hx).1
  refine ⟨hc.symm,he,hp'.1.2,hdelta,hcut,fun u huI => (hradius u huI).2,?_⟩
  have hnear : ∀ᶠ u in nhdsWithin uStar (Iio uStar), u ∈ Ico 0 uStar := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ u in nhdsWithin uStar (Iio uStar), 0 < u from
        (eventually_gt_nhds hu0).filter_mono inf_le_left)] with u hul hu0'
    exact ⟨hu0'.le,hul⟩
  have hlim : Tendsto (fun u : ℝ => (uStar-u)/2)
      (nhdsWithin uStar (Iio uStar)) (nhds 0) := by
    have hh : ContinuousAt (fun u : ℝ => (uStar-u)/2) uStar := by fun_prop
    have hh' : Tendsto (fun u : ℝ => (uStar-u)/2)
        (nhdsWithin uStar (Iio uStar)) (nhds ((uStar-uStar)/2)) :=
      hh.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self,zero_div] using hh'
  exact squeeze_zero' (hnear.mono (fun u huI => (hradius u huI).1))
    (hnear.mono (fun u huI => (hradius u huI).2)) hlim

end CriticalCollapse.Fs224
