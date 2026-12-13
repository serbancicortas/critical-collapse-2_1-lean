module

public import CriticalCollapse.Proofs.BnChainE.ShiftedSolutions

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Bnc181

/-- Graph node BND-NC, actual translated centre normalization
. The source frozen solution,
positive radius and all centre data translate together; the
datum becomes F(t+s). The within-domain outgoing centre
derivative is obtained by the proved translation chain rule. -/
theorem bndShift_normalized {Λ a c H s : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain a c H) Ω r φ)
    (hr : ∀ p ∈ bnc04Domain a c H, p ∉ centerLine → 0 < r p)
    (hc : ∀ t, (t,t) ∈ bnc04Domain a c H → r (t,t)=0 ∧
      partialV (bnc04Domain a c H) r (t,t)=1/2 ∧ Ω (t,t)=1 ∧ φ (t,t)=F t) :
    IsDoubleNullSolution 3 Λ (bnc04Domain (a-s) (c-s) (H-s))
      (fun p => Ω (p.1+s,p.2+s)) (fun p => r (p.1+s,p.2+s))
      (fun p => φ (p.1+s,p.2+s)) ∧
      (∀ p ∈ bnc04Domain (a-s) (c-s) (H-s), p ∉ centerLine → 0 < r (p.1+s,p.2+s)) ∧
      (∀ t, (t,t) ∈ bnc04Domain (a-s) (c-s) (H-s) → r (t+s,t+s)=0 ∧
        partialV (bnc04Domain (a-s) (c-s) (H-s))
          (fun p => r (p.1+s,p.2+s)) (t,t)=1/2 ∧
        Ω (t+s,t+s)=1 ∧ φ (t+s,t+s)=F (t+s)) := by
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1+s,p.2+s))
      (bnc04Domain (a-s) (c-s) (H-s)) (bnc04Domain a c H) := by
    intro p hp
    rw [← bndShift_polygon a c H s]
    exact mem_image_of_mem _ hp
  have hshift := bndShift_solution (bndShift_polygon a c H s) hs
  refine ⟨hshift,?_,?_⟩
  · intro p hp hoff
    apply hr _ (hmap hp)
    change ¬ p.1+s=p.2+s
    change ¬ p.1=p.2 at hoff
    simpa only [add_left_inj] using hoff
  · intro t ht
    obtain ⟨h0,hv,hΩ,hφ⟩ := hc (t+s) (hmap ht)
    refine ⟨h0,?_,hΩ,hφ⟩
    have he := bndShift_partial hshift.2.1
      (hs.2.2.2.1.differentiableOn (by norm_num)) hmap ht (0,1)
    exact he.trans hv

end CriticalCollapse.BnChainE
