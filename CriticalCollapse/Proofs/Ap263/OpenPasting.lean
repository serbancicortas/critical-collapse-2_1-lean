module

public import CriticalCollapse.Proofs.Ap263.OpenGeometry
public import CriticalCollapse.Proofs.LocRi191.Gluing

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Filter Topology LocRi191

/-- Graph node GT-LE-OPEN: compatible corner
and positive-radius strip solutions paste to a frozen C2 development on
the corrected relatively open domain. This is the source's local assembly
lemma; existence of the pieces and agreement are proved separately. -/
theorem gtLeOpen_paste {Λ rIn δ η r₀ : ℝ} {φd : ℝ → ℝ}
    {Ωc rc φc Ωs rs φs : ℝ × ℝ → ℝ}
    (hr : 0 < rIn) (hδ : 0 < δ) (hδR : δ ≤ 2*rIn)
    (hη : 0 < η) (hηδ : η ≤ δ/4) (hr₀ : 0 < r₀)
    (hc : IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ωc rc φc)
    (hs : IsDoubleNullSolution 2 Λ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) Ωs rs φs)
    (hpos : ∀ p ∈ Icc 0 η ×ˢ Icc (δ/2) (2*rIn), r₀ ≤ rs p)
    (hdata : ∀ v ∈ Icc (δ/2) (2*rIn), rs (0,v) = v/2 ∧ φs (0,v) = φd (v/2))
    (hag : EqOn Ωc Ωs (domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))) ∧
      EqOn rc rs (domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))) ∧
      EqOn φc φs (domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)))) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 2 Λ rIn φd (cornerStripDomain rIn δ η) Ω r φ ∧
      (EqOn Ω Ωc (domainOfDependence (δ/2)) ∧ EqOn r rc (domainOfDependence (δ/2)) ∧
        EqOn φ φc (domainOfDependence (δ/2))) ∧
      (EqOn Ω Ωs (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ∧
        EqOn r rs (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ∧ EqOn φ φs (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))) := by
  classical
  let C := domainOfDependence (δ/2)
  let S := Icc 0 η ×ˢ Icc (δ/2) (2*rIn)
  let E := cornerStripDomain rIn δ η
  let Ω := fun p => if p ∈ C then Ωc p else Ωs p
  let r := fun p => if p ∈ C then rc p else rs p
  let φ := fun p => if p ∈ C then φc p else φs p
  have heC : EqOn Ω Ωc C ∧ EqOn r rc C ∧ EqOn φ φc C :=
    ⟨fun p hp => by simp only [Ω,ite_eq_left hp],
      fun p hp => by simp only [r,ite_eq_left hp],fun p hp => by simp only [φ,ite_eq_left hp]⟩
  have heS : EqOn Ω Ωs S ∧ EqOn r rs S ∧ EqOn φ φs S := by
    have H : ∀ p ∈ S, Ω p = Ωs p ∧ r p = rs p ∧ φ p = φs p := by
      intro p hp
      by_cases hpC : p ∈ C
      · exact ⟨(heC.1 hpC).trans (hag.1 ⟨hpC,hp⟩),
          (heC.2.1 hpC).trans (hag.2.1 ⟨hpC,hp⟩),(heC.2.2 hpC).trans (hag.2.2 ⟨hpC,hp⟩)⟩
      · simp only [Ω,r,φ,ite_eq_right hpC,and_self]
    exact ⟨fun p hp => (H p hp).1,fun p hp => (H p hp).2.1,fun p hp => (H p hp).2.2⟩
  have hC (p : ℝ × ℝ) (hp : p ∈ E) (hv : p.2 < δ) : p ∈ C :=
    ⟨hp.2.1,hp.2.2.1,by change p.2 ≤ 2*(δ/2); linarith⟩
  have hS (p : ℝ × ℝ) (hp : p ∈ E) (hu : p.1 < η) (hv : δ/2 < p.2) : p ∈ S :=
    ⟨⟨hp.2.1,hu.le⟩,hv.le,hp.2.2.2⟩
  have hCgerm {p : ℝ × ℝ} (hp : p ∈ E) (hv : p.2 < δ) : C =ᶠ[𝓝 p] E := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hv] with q hq
    apply propext
    constructor
    · intro hqC
      refine ⟨Or.inl hq,⟨hqC.1,hqC.2.1,?_⟩⟩
      have hh : q.2 ≤ 2*(δ/2) := hqC.2.2
      linarith
    · intro hqE
      exact hC q hqE hq
  have hSgerm {p : ℝ × ℝ} (hp : p ∈ E) (hu : p.1 < η) (hv : δ/2 < p.2) : S =ᶠ[𝓝 p] E := by
    have hO : IsOpen {q : ℝ × ℝ | q.1 < η ∧ δ/2 < q.2} :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)
    filter_upwards [hO.mem_nhds ⟨hu,hv⟩] with q hq
    apply propext
    constructor
    · intro hqS
      refine ⟨Or.inr hq,⟨hqS.1.1,?_,hqS.2.2⟩⟩
      linarith [hqS.1.2,hqS.2.1]
    · intro hqE
      exact hS q hqE hq.1 hq.2
  have hsol : IsDoubleNullSolution 2 Λ E Ω r φ := by
    apply doubleNullSolution_of_local_models (by norm_num) (gtLeOpen_uniqueDiff hr δ η)
    intro p hp
    rcases hp.1 with hv | ⟨hu,hv⟩
    · exact ⟨C,Ωc,rc,φc,hC p hp hv,hc.2.2.2.2.2.1,hCgerm hp hv,heC⟩
    · exact ⟨S,Ωs,rs,φs,hS p hp hu hv,hs,hSgerm hp hu hv,heS⟩
  obtain ⟨hrel,hpast,hcone⟩ := gtLeOpen_geometry (rIn := rIn) hδ hη
  refine ⟨Ω,r,φ,⟨hr,inter_subset_right,hrel,hpast,hcone,hsol,?_,?_,?_⟩,heC,heS⟩
  · intro p hp
    rcases hp.1 with hv | ⟨hu,hv⟩
    · rw [heC.2.1 (hC p hp hv)]
      exact hc.2.2.2.2.2.2.1 p (hC p hp hv)
    · have hpS := hS p hp hu hv
      rw [heS.2.1 hpS]
      have hpos' : 0 < rs p := hr₀.trans_le (hpos p hpS)
      have hΓ : p ∉ centerLine := by change p.1 ≠ p.2; linarith
      exact ⟨hpos'.le,iff_of_false hpos'.ne' hΓ⟩
  · intro p hp hΓ
    have hv : p.2 < δ := by
      rcases hp.1 with hv | ⟨hu,hv⟩
      · exact hv
      · change p.1 = p.2 at hΓ
        linarith
    have hpC := hC p hp hv
    have hrg : rc =ᶠ[𝓝[C] p] r :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (heC.2.1 hq).symm)
    rw [← CextO.hawkingMass_germ_eq (hCgerm hp hv) (heC.1 hpC).symm hrg (heC.2.1 hpC).symm]
    exact hc.2.2.2.2.2.2.2.1 p hpC hΓ
  · intro p hp
    have hpE := hcone hp
    by_cases hv : p.2 < δ
    · have hpC : p ∈ initialCone (δ/2) :=
        ⟨hp.1,hp.2.1,by change p.2 ≤ 2*(δ/2); linarith⟩
      rw [heC.2.1 (hC p hpE hv),heC.2.2 (hC p hpE hv)]
      exact hc.2.2.2.2.2.2.2.2 p hpC
    · have hpS : p ∈ S := ⟨⟨by rw [hp.1],by rw [hp.1]; exact hη.le⟩,
        by linarith [le_of_not_gt hv],hp.2.2⟩
      rw [heS.2.1 hpS,heS.2.2 hpS]
      have he : p = (0,p.2) := Prod.ext hp.1 rfl
      simpa only [← he] using hdata p.2 hpS.2

end CriticalCollapse.Ap263
