module

public import CriticalCollapse.Proofs.Ext244.LrPointwise
public import CriticalCollapse.Proofs.Ext244.Locality
public import CriticalCollapse.Proofs.Pa236.PositiveJets
public import CriticalCollapse.Proofs.Pa236.Radius

@[expose] public section
namespace CriticalCollapse.Ext244
open Set Cm232

/-- Graph node P:renormalized-phi-lemma#residual-bound (source L2033–2039,
P52-GAPS L85–88): the characteristic radius bounds imply the normal and
mixed log-radius bounds. Positivity away from the cone is derived on a
collar and then removed by locality. No auxiliary-field bound is used. -/
theorem renormalizedPhiLemma_backgroundLogBounds (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b S : ℝ}, a < b → 0 < S →
      ∀ r : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (k+1:ℕ) r (Icc a b ×ˢ Icc (-S) 0) →
      (∀ u ∈ Icc a b, 0 < r (u,0)) →
      ∀ u ∈ Icc a b, ∀ w : ℝ, 0 < |u| →
      |u|/4 ≤ r (u,0) → r (u,0) ≤ |u| →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV (Icc a b ×ˢ Icc (-S) 0))^[j] r) (u,0)| ≤ C*|u|^((j:ℝ)*w+1)) →
      (∀ j ≤ k-1,
        |partialU (Icc a b ×ˢ Icc (-S) 0)
          ((partialV (Icc a b ×ˢ Icc (-S) 0))^[j] r) (u,0)| ≤ C*|u|^((j:ℝ)*w)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV (Icc a b ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤ K*|u|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1,
        |partialU (Icc a b ×ˢ Icc (-S) 0)
          ((partialV (Icc a b ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤ K*|u|^((j:ℝ)*w-1)) := by
  obtain ⟨K,hK,hbound⟩ := p52gLr_pointwise_of_radius_bounds k C hC
  refine ⟨K,hK,?_⟩
  intro a b S hab hS r hr hr0 u hu w hx hrlo hrhi hnormal hmixed
  let I := Icc a b
  let B := I ×ˢ Icc (-S) 0
  obtain ⟨s,hs,hsS,hrpos⟩ := Pa236.p52gPa_positive_background_strip hS hr.continuousOn hr0
  let Bs := I ×ˢ Icc (-s) 0
  have hBs : Bs ⊆ B := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)
  have hBsU : UniqueDiffOn ℝ Bs := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hcl : Bs ⊆ closure (interior Bs) :=
    product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩
      ⟨-s,left_mem_Icc.mpr (by linarith),0,right_mem_Icc.mpr (by linarith),by linarith⟩
  have hj (f : ℝ × ℝ → ℝ) (j : ℕ) :
      ((partialV Bs)^[j] f) (u,0) = ((partialV B)^[j] f) (u,0) :=
    (p52gFb_normal_germ (p52gFb_strip_germ I hs hsS) j f).2
  have hm (f : ℝ × ℝ → ℝ) (j : ℕ) :
      partialU Bs ((partialV Bs)^[j] f) (u,0) = partialU B ((partialV B)^[j] f) (u,0) :=
    p52gFb_mixed_germ (p52gFb_strip_germ I hs hsS) j f
  have hnormal' (j : ℕ) (hj0 : j ≤ k) : |((partialV Bs)^[j] r) (u,0)| ≤ C*|u| *(|u|^w)^j := by
    rw [hj r j]
    by_cases hjz : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,pow_zero,mul_one]
      rw [abs_of_pos (hr0 u hu)]
      exact hrhi.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hx.le])
    · have he : C*|u| *(|u|^w)^j = C*|u|^((j:ℝ)*w+1) := by
        rw [← Real.rpow_mul_natCast hx.le,Real.rpow_add hx,Real.rpow_one]
        rw [mul_comm w (j:ℝ)]
        ring
      rw [he]
      exact hnormal j (by omega) hj0
  have hmixed' (j : ℕ) (hj0 : j ≤ k-1) :
      |partialU Bs ((partialV Bs)^[j] r) (u,0)| ≤ C*(|u|^w)^j := by
    rw [hm r j,← Real.rpow_mul_natCast hx.le,mul_comm w (j:ℝ)]
    exact hmixed j hj0
  have hh := hbound Bs Bs r r hBsU hBsU hcl hcl (hr.mono hBs) (hr.mono hBs) hrpos hrpos
    (Icc (-s) 0) (Icc (-s) 0) (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc (by linarith))
    u 0 |u| (|u|^w) 0 ⟨by linarith,le_rfl⟩ ⟨by linarith,le_rfl⟩ hx
    (Real.rpow_pos_of_pos hx w) le_rfl
    (fun v hv => ⟨hu,hv⟩) (fun v hv => ⟨hu,hv⟩) hrlo hrlo
    hnormal' hnormal' (fun j hj => by simp) hmixed' hmixed' (fun j hj => by simp)
  constructor
  · intro j hj0 hjk
    have h := (hh.1 j hj0 hjk).1
    rw [hj (fun p => Real.log (r p)) j,← Real.rpow_mul_natCast hx.le,mul_comm w (j:ℝ)] at h
    exact h
  · intro j hjk
    have h := (hh.2 j hjk).1
    rw [hm (fun p => Real.log (r p)) j,← Real.rpow_mul_natCast hx.le,mul_comm w (j:ℝ)] at h
    convert h using 1
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring

end CriticalCollapse.Ext244
