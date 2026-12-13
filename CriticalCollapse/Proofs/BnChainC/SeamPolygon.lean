module

public import CriticalCollapse.Proofs.BnChainC.SeamTranslation
public import CriticalCollapse.Proofs.Bnc181.RpLoc

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt Filter
open scoped Topology

/-- Graph node BNC09-10: the corner patch
and one transported rectangle cover the entire seam in the source
polygon. The relative neighbourhood argument includes u=a and (c,c). -/
theorem bnc0910_polygon_locality {a c X η : ℝ} {n : ℕ}
    {f : ℝ × ℝ → ℝ} (hη : 0 < η)
    (hT : ContDiffOn ℝ n f (centreTriangle a c))
    (hQ : ContDiffOn ℝ n f (Icc a c ×ˢ Icc c X))
    (hK : ContDiffOn ℝ n f (bnc04Domain (c-η) c (c+η)))
    (hR : ContDiffOn ℝ n f
      (Icc a (c-η/4) ×ˢ Ioo (c-η/8) (c+η/8))) :
    ContDiffOn ℝ n f (bnc04Domain a c X) := by
  intro p hp
  by_cases hvL : p.2 < c
  · apply (hT p ⟨hp.1,hp.2.2.1,hvL.le⟩).mono_of_mem_nhdsWithin
    apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds hvL)))
    rintro q ⟨hq,hqv⟩
    exact ⟨hq.1,hq.2.2.1,hqv.le⟩
  by_cases hvR : c < p.2
  · apply (hQ p ⟨⟨hp.1,hp.2.1⟩,⟨hvR.le,hp.2.2.2⟩⟩).mono_of_mem_nhdsWithin
    apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hvR)))
    rintro q ⟨hq,hqv⟩
    exact ⟨⟨hq.1,hq.2.1⟩,⟨hqv.le,hq.2.2.2⟩⟩
  have hvc : p.2=c := le_antisymm (le_of_not_gt hvR) (le_of_not_gt hvL)
  by_cases hu : c-η < p.1
  · have hpK : p ∈ bnc04Domain (c-η) c (c+η) :=
      ⟨hu.le,hp.2.1,hp.2.2.1,by linarith⟩
    apply (hK p hpK).mono_of_mem_nhdsWithin
    have ho : IsOpen {q : ℝ × ℝ | c-η < q.1 ∧ q.2 < c+η} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_snd continuous_const)
    have hU := ho.mem_nhds (show p ∈ {q : ℝ × ℝ | c-η < q.1 ∧ q.2 < c+η}
      from ⟨hu,by linarith⟩)
    apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hU))
    rintro q ⟨hq,hqu,hqv⟩
    exact ⟨hqu.le,hq.2.1,hq.2.2.1,hqv.le⟩
  · have hpu : p.1 < c-η/4 := by linarith [le_of_not_gt hu]
    have hpR : p ∈ Icc a (c-η/4) ×ˢ Ioo (c-η/8) (c+η/8) :=
      ⟨⟨hp.1,hpu.le⟩,by constructor <;> linarith⟩
    apply (hR p hpR).mono_of_mem_nhdsWithin
    have ho : IsOpen {q : ℝ × ℝ | q.1 < c-η/4 ∧ c-η/8 < q.2 ∧ q.2 < c+η/8} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    have hU := ho.mem_nhds
      (show p ∈ {q : ℝ × ℝ | q.1 < c-η/4 ∧ c-η/8 < q.2 ∧ q.2 < c+η/8}
        from ⟨hpu,by constructor <;> linarith⟩)
    apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hU))
    rintro q ⟨hq,hqu,hqvl,hqvr⟩
    exact ⟨⟨hq.1,hqu.le⟩,hqvl,hqvr⟩

/-- Graph node BNC09-10: actual PDE jump
transport on the complete closed backward polygon. One-sided C3/C4
solutions and a classical corner patch suffice. Neither jump matching,
the differentiated jump equations nor an exhaustion premise is assumed. -/
theorem bnc0910_on_polygon {Λ a c X η : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hη : 0 < η) (hleft : a ≤ c-η) (hright : c+η ≤ X)
    (hL : IsDoubleNullSolution 3 Λ (centreTriangle a c) Ω r φ)
    (hR : IsDoubleNullSolution 3 Λ (Icc a c ×ˢ Icc c X) Ω r φ)
    (hrL : ∀ p ∈ centreTriangle a c, p.1 < p.2 → 0 < r p)
    (hrR : ∀ p ∈ Icc a c ×ˢ Icc c X, p.1 < p.2 → 0 < r p)
    (hΩK : ContDiffOn ℝ 3 Ω (bnc04Domain (c-η) c (c+η)))
    (hrK : ContDiffOn ℝ 4 r (bnc04Domain (c-η) c (c+η)))
    (hφK : ContDiffOn ℝ 3 φ (bnc04Domain (c-η) c (c+η))) :
    ContDiffOn ℝ 3 φ (bnc04Domain a c X) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (bnc04Domain a c X) ∧
      ContDiffOn ℝ 4 r (bnc04Domain a c X) ∧
      ContDiffOn ℝ 3 Ω (bnc04Domain a c X) := by
  let b := c-η/4
  let t := c-η/2
  let α := c-η/8
  let β := c+η/8
  let σ := η/16
  have hab : a < b := by dsimp [b]; linarith
  have hTL : Icc a b ×ˢ Ioc α c ⊆ centreTriangle a c := by
    intro p hp
    exact ⟨hp.1.1,by dsimp [b,α] at hp; linarith [hp.1.2,hp.2.1],hp.2.2⟩
  have hQR : Icc a b ×ˢ Ico c β ⊆ Icc a c ×ˢ Icc c X := by
    intro p hp
    exact ⟨⟨hp.1.1,by dsimp [b] at hp; linarith [hp.1.2]⟩,
      ⟨hp.2.1,by dsimp [β] at hp; linarith [hp.2.2]⟩⟩
  have hNK : Icc t b ×ˢ Icc (c-σ) (c+σ) ⊆ bnc04Domain (c-η) c (c+η) := by
    intro p hp
    dsimp [t,b,σ] at hp
    exact ⟨by linarith [hp.1.1],by linarith [hp.1.2],
      by linarith [hp.1.2,hp.2.1],by linarith [hp.2.2]⟩
  have hposK : ∀ p ∈ bnc04Domain (c-η) c (c+η), 0 < Ω p := by
    intro p hp
    rcases le_total p.2 c with h | h
    · exact hL.2.2.2.2.2.1 p ⟨hleft.trans hp.1,hp.2.2.1,h⟩
    · exact hR.2.2.2.2.2.1 p
        ⟨⟨hleft.trans hp.1,hp.2.1⟩,⟨h,hp.2.2.2.trans hright⟩⟩
  have rect := bnc0910_rectangle hab
    (show a ≤ t by dsimp [t]; linarith)
    (show t < b by dsimp [t,b]; linarith)
    (show 0 < σ by dsimp [σ]; positivity)
    (show α < c-σ by dsimp [α,σ]; linarith)
    (show c+σ < β by dsimp [β,σ]; linarith)
    (Model2.isDoubleNullSolution_mono hL hTL
      ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Ioc α c)))
    (Model2.isDoubleNullSolution_mono hR hQR
      ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Ico c β)))
    (fun p hp => hrL p (hTL hp) (by dsimp [b,α] at hp; linarith [hp.1.2,hp.2.1]))
    (fun p hp => hrR p (hQR hp) (by dsimp [b] at hp; linarith [hp.1.2,hp.2.1]))
    (hΩK.mono hNK) (hrK.mono hNK) (hφK.mono hNK)
    (fun p hp => hposK p (hNK hp))
  have cωL := hL.2.2.1.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')
  have cωR := hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')
  have cωK := hΩK.log (fun p hp => (hposK p hp).ne')
  exact ⟨bnc0910_polygon_locality hη hL.2.2.2.2.1 hR.2.2.2.2.1 hφK rect.1,
    bnc0910_polygon_locality hη cωL cωR cωK rect.2.1,
    bnc0910_polygon_locality hη hL.2.2.2.1 hR.2.2.2.1 hrK rect.2.2.1,
    bnc0910_polygon_locality hη hL.2.2.1 hR.2.2.1 hΩK rect.2.2.2⟩

end CriticalCollapse.BnChainC
