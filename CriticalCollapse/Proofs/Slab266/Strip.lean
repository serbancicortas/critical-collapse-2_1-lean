module

public import CriticalCollapse.Proofs.Slab266.Bounds

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Ap263 LocRi191 GtCore148

/-- Graph node GT-CONT-SLAB, uniform Goursat step: the short width is fixed from numerical radius, C1, long-side
and collar controls, before the slice parameter and the trace solution.
Every pair of contained edges satisfying those controls gives the full
classical strip with a positive radius gap. Edge regularity, Ray equations
and the precise GT-10 data norm are derived within the proof. -/
theorem gtContSlab_uniformStrip (Λ rflat L C δ aN : ℝ)
    (hrflat : 0 < rflat) (hL : 0 ≤ L) (hC : 0 ≤ C) (hδ : 0 < δ) (haN : 0 < aN) :
    ∃ a > 0, a ≤ δ/8 ∧ a ≤ aN/2 ∧
      ∀ (k : ℕ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsDoubleNullSolution k Λ D Ω r φ →
        ∀ l t b h : ℝ, l < t → b < h → t-l ≤ a → h-b ≤ L →
        (∀ u ∈ Icc l t, (u,b) ∈ D ∧ firstOrderSize D Ω r φ (u,b) ≤ C) →
        (∀ v ∈ Icc b h, (t,v) ∈ D ∧ rflat ≤ r (t,v) ∧
          firstOrderSize D Ω r φ (t,v) ≤ C) →
        ∃ Y : ℝ × ℝ → ℝ × ℝ × ℝ,
          IsDoubleNullSolution k Λ (Icc l t ×ˢ Icc b h)
            (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2) ∧
          (∀ p ∈ Icc l t ×ˢ Icc b h, rflat/2 ≤ (Y p).1) ∧
          (∀ v ∈ Icc b h, Y (t,v) = (r (t,v),Real.log (Ω (t,v)),φ (t,v))) ∧
          (∀ u ∈ Icc l t, Y (u,b) = (r (u,b),Real.log (Ω (u,b)),φ (u,b))) := by
  obtain ⟨w,hw,hget⟩ := gt23_uniform_goursat_width Λ rflat L C hrflat hL hC
  let a := min w (min (δ/8) (aN/2))
  have ha : 0 < a := lt_min hw (lt_min (by positivity) (by positivity))
  have haw : a ≤ w := min_le_left _ _
  refine ⟨a,ha,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro k D Ω r φ hs l t b h hu hv hshort hlong hB hE
  have hBd := gtContSlab_edgeDataU hs (uniqueDiffOn_Icc hu) (fun u hu => (hB u hu).1)
  have hLd := gtContSlab_edgeDataV hs (uniqueDiffOn_Icc hv) (fun v hv => (hE v hv).1)
  have hn := gtContSlab_dataNorm hs hu hv hB (fun v hv => ⟨(hE v hv).1,(hE v hv).2.2⟩)
  obtain ⟨Y,hY,hp,hYL,hYB⟩ := hget k hs.1 t l b h
    (fun u => (r (u,b),Real.log (Ω (u,b)),φ (u,b)))
    (fun v => (r (t,v),Real.log (Ω (t,v)),φ (t,v)))
    hu.ne' hv.ne rfl
    (by simpa only [uIcc_of_le hv.le] using fun v hv => (hE v hv).2.1)
    (by simpa only [uIcc_of_ge hu.le] using hBd.1)
    (by simpa only [uIcc_of_le hv.le] using hLd.1)
    (by simpa only [uIcc_of_ge hu.le] using hBd.2.1)
    (by simpa only [uIcc_of_le hv.le] using hLd.2.1)
    (by simpa only [uIcc_of_ge hu.le] using hBd.2.2)
    (by simpa only [uIcc_of_le hv.le] using hLd.2.2)
    (by simpa only [abs_of_pos (sub_pos.mpr hv)] using hlong) hn
    (by rw [abs_of_neg (sub_neg.mpr hu)]; linarith)
  refine ⟨Y,?_,?_,?_,?_⟩
  · simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hY
  · simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hp
  · simpa only [uIcc_of_le hv.le] using hYL
  · simpa only [uIcc_of_ge hu.le] using hYB

end CriticalCollapse.Slab266
