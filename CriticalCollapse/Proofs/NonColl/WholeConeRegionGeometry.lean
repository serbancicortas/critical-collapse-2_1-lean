module

public import CriticalCollapse.Proofs.NonColl.ChartUnion
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 Geom NCData

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). Identify the union in the same outgoing coordinate
as the constructed whole cone. The chart uses the centre coordinate
before the data vertex, and the actual whole-cone map on and beyond it.
The exterior extends all the way to the image of old V₀. -/
theorem mainNoncollapsingProposition_wholeConeRegionGeometry
    {n : ℕ} (hn : 1 ≤ n) {a t V₀ c Λ ε : ℝ} {K : ℝ → ℝ}
    (hat : a ≤ t) (ht : t < 0) (hV : 0 ≤ V₀)
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0)
    (hSmall : |a| < (curveCoeffEps c Λ ε) ^ (-(1 / ((cEps c ε)^2 + 1))))
    (hK : ContinuousOn K (Icc (b0Vchart n t) V₀))
    (hKm : MonotoneOn K (Icc (b0Vchart n t) V₀))
    (hKt : K (b0Vchart n t) = t) :
    let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
    let cut := vCurveEps c Λ ε t
    kM a t (K V₀) =
      (fun p : ℝ × ℝ => (p.1, F p.2)) '' regionIEps a t c Λ ε ∪
      (fun p : ℝ × ℝ => (p.1, F p.2)) '' (regionIIEps a t c Λ ε ∩ {p | p.2 ≤ cut}) ∪
      (fun p : ℝ × ℝ => (p.1, F p.2)) '' (regionIIEps a t c Λ ε ∩ {p | cut ≤ p.2}) ∪
      (fun p : ℝ × ℝ => (p.1, K p.2)) '' regionExtEps a t V₀ := by
  intro F cut
  let I := Icc a t
  let B := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ Icc p.1 0}
  have hL := b0Vchart_neg (n := n) ht
  have hz : b0Vchart n 0 = 0 := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    simp only [b0Vchart, abs_zero, Real.zero_rpow he.ne', neg_zero]
  have hVm : MonotoneOn (b0Vchart n) (Iic 0) := by
    intro x hx y hy hxy
    rcases hy.lt_or_eq with hy' | rfl
    · exact (b0Vchart_le_iff hn (hxy.trans_lt hy') hy').2 hxy
    · rw [hz]
      exact neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg x) _)
  have hmap : MapsTo (b0Vchart n) (Icc t 0) (Icc (b0Vchart n t) V₀) := by
    intro v hv
    have hzero : b0Vchart n 0 ≤ V₀ := hz.symm ▸ hV
    exact ⟨hVm ht.le hv.2 hv.1, (hVm hv.2 le_rfl hv.2).trans hzero⟩
  have hcV : Continuous (b0Vchart n) := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold b0Vchart
    exact (continuous_abs.rpow_const fun _ => Or.inr (by positivity)).neg
  have hF (u : ℝ) (hu : u ∈ I) : F '' Icc u 0 = Icc u (K 0) := by
    have hsplit : Icc u 0 = Icc u t ∪ Icc t 0 := by
      ext v
      simp only [mem_Icc, mem_union]
      constructor
      · intro hv
        rcases le_total v t with h | h
        · exact Or.inl ⟨hv.1, h⟩
        · exact Or.inr ⟨h, hv.2⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans ht.le⟩
        · exact ⟨hu.2.trans h.1, h.2⟩
    have hleft : F '' Icc u t = Icc u t := by
      have he : EqOn F id (Icc u t) := by
        intro v hv
        simp only [F, ite_eq_left hv.2, id_eq]
      rw [image_congr he, image_id]
    have hright : F '' Icc t 0 = Icc t (K 0) := by
      rw [image_congr (g := fun v => K (b0Vchart n v)) (fun v hv => by
        dsimp [F]
        split
        · rename_i hv'
          rw [le_antisymm hv' hv.1, hKt]
        · rfl)]
      have hcont := hK.comp hcV.continuousOn hmap
      have hmono : MonotoneOn (fun v => K (b0Vchart n v)) (Icc t 0) :=
        fun v hv w hw hvw => hKm (hmap hv) (hmap hw) (hVm hv.2 hw.2 hvw)
      simpa only [hKt, hz, Function.comp_apply] using
        hcont.image_Icc_of_monotoneOn ht.le hmono
    rw [hsplit, image_union, hleft, hright]
    have hκ : t ≤ K 0 := by
      have h := hKm (hmap ⟨le_rfl, ht.le⟩) (hmap ⟨ht.le, le_rfl⟩) (hVm ht.le le_rfl ht.le)
      simpa only [hKt, hz] using h
    ext v
    simp only [mem_Icc, mem_union]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans hκ⟩
      · exact ⟨hu.2.trans h.1, h.2⟩
    · intro h
      rcases le_total v t with ht' | ht'
      · exact Or.inl ⟨h.1, ht'⟩
      · exact Or.inr ⟨ht', h.2⟩
  have hB : regionIEps a t c Λ ε ∪
      (regionIIEps a t c Λ ε ∩ {p | p.2 ≤ cut}) ∪
      (regionIIEps a t c Λ ε ∩ {p | cut ≤ p.2}) = B := by
    ext p
    change ((_ ∨ _) ∨ _) ↔ (a ≤ p.1 ∧ p.1 ≤ t) ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0
    have hcurve (h : p.1 ∈ I) : p.1 ≤ vCurveEps c Λ ε p.1 ∧ vCurveEps c Λ ε p.1 ≤ 0 :=
      ⟨(vCurveEps_gt_u_onInterval hΛ hc (hat.trans_lt ht) ht hSmall p.1 h).le,
        (vCurveEps_neg _ _ _ _ hΛ hc (h.2.trans_lt ht)).le⟩
    constructor
    · rintro ((h | h) | h)
      · exact ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.trans (hcurve ⟨h.1,h.2.1⟩).2⟩
      · exact ⟨⟨h.1.1, h.1.2.1⟩,
          (hcurve ⟨h.1.1,h.1.2.1⟩).1.trans h.1.2.2.1, h.1.2.2.2⟩
      · exact ⟨⟨h.1.1, h.1.2.1⟩,
          (hcurve ⟨h.1.1,h.1.2.1⟩).1.trans h.1.2.2.1, h.1.2.2.2⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      rcases le_total p.2 (vCurveEps c Λ ε p.1) with h | h
      · exact Or.inl (Or.inl ⟨h₁,h₂,h₃,h⟩)
      · rcases le_total p.2 cut with hc' | hc'
        · exact Or.inl (Or.inr ⟨⟨h₁,h₂,h,h₄⟩,hc'⟩)
        · exact Or.inr ⟨⟨h₁,h₂,h,h₄⟩,hc'⟩
  rw [← image_union, ← image_union, hB]
  have hExt : K '' Icc 0 V₀ = Icc (K 0) (K V₀) := by
    have hsub : Icc 0 V₀ ⊆ Icc (b0Vchart n t) V₀ := fun _ h => ⟨hL.le.trans h.1, h.2⟩
    exact (hK.mono hsub).image_Icc_of_monotoneOn hV (hKm.mono hsub)
  have hκ : K 0 ≤ K V₀ := hKm ⟨hL.le,hV⟩ ⟨hL.le.trans hV,le_rfl⟩ hV
  ext p
  constructor
  · intro hp
    have hu : p.1 ∈ I := ⟨hp.1,hp.2.1⟩
    rcases le_total p.2 (K 0) with h | h
    · have hv : p.2 ∈ F '' Icc p.1 0 := hF p.1 hu ▸ ⟨hp.2.2.1,h⟩
      obtain ⟨v,hv,he⟩ := hv
      exact Or.inl ⟨(p.1,v),⟨hu,hv⟩,Prod.ext rfl he⟩
    · have hv : p.2 ∈ K '' Icc 0 V₀ := hExt ▸ ⟨h,hp.2.2.2⟩
      obtain ⟨v,hv,he⟩ := hv
      exact Or.inr ⟨(p.1,v),⟨hu.1,hu.2,hv.1,hv.2⟩,Prod.ext rfl he⟩
  · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
    · have h := hF q.1 hq.1 ▸ mem_image_of_mem F hq.2
      exact ⟨hq.1.1,hq.1.2,h.1,h.2.trans hκ⟩
    · have hu : q.1 ∈ I := ⟨hq.1,hq.2.1⟩
      have he := hExt ▸ mem_image_of_mem K (show q.2 ∈ Icc 0 V₀ from ⟨hq.2.2.1,hq.2.2.2⟩)
      have hf := hF q.1 hu ▸ mem_image_of_mem F
        (show q.1 ∈ Icc q.1 0 from ⟨le_rfl,hu.2.trans ht.le⟩)
      exact ⟨hu.1,hu.2,hf.1.trans (hf.2.trans he.1),he.2⟩

end CriticalCollapse.NonColl
