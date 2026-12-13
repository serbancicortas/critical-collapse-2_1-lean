module

public import CriticalCollapse.Proofs.GtCore148.GoursatWave

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set DoubleNull Goursat GGGou2

/-- Graph node GT-10: exchanging the two null
coordinates exchanges the two first within-domain partial derivatives. -/
theorem gt10_swap_partials {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (Prod.swap ⁻¹' D)) (hf : DifferentiableOn ℝ f D)
    {p : ℝ × ℝ} (hp : p ∈ Prod.swap ⁻¹' D) :
    partialU (Prod.swap ⁻¹' D) (fun q => f q.swap) p = partialV D f p.swap ∧
    partialV (Prod.swap ⁻¹' D) (fun q => f q.swap) p = partialU D f p.swap := by
  have hd := ((hf p.swap hp).hasFDerivWithinAt.comp p
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun _ hq => hq)).fderivWithin (hD p hp)
  constructor
  · exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hd
  · exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hd

/-- Graph node GT-10: the frozen full system
is invariant under exchange of the two null coordinates on a rectangle. -/
theorem gt10_swap_solution {k : ℕ} {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h : IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ) :
    IsDoubleNullSolution k Λ (uIcc v₀ v₁ ×ˢ uIcc u₀ u₁)
      (fun p => Ω p.swap) (fun p => r p.swap) (fun p => φ p.swap) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let T := Prod.swap ⁻¹' Q
  have hTeq : T = uIcc v₀ v₁ ×ˢ uIcc u₀ u₁ := by ext p; exact and_comm
  have hT : UniqueDiffOn ℝ T := by
    rw [hTeq]
    exact uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
      (rectangle_interior_nonempty hv hu)
  have hswap : ∀ n : WithTop ℕ∞, ContDiffOn ℝ n (fun p : ℝ × ℝ => p.swap) T := by
    intro n; exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn
  have hreg : ∀ {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f Q →
      ContDiffOn ℝ n (fun p => f p.swap) T :=
    fun {n} _ hf => hf.comp (hswap n) (fun _ hp => hp)
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast h.1
  have hr2 : ContDiffOn ℝ 2 r Q := h.2.2.2.1.of_le (by
    exact_mod_cast (show 2 ≤ k+1 by have hk := h.1; omega))
  have hφ2 : ContDiffOn ℝ 2 φ Q := h.2.2.2.2.1.of_le hk2
  have hΩ2 : ContDiffOn ℝ 2 Ω Q := h.2.2.1.of_le hk2
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) Q :=
    hΩ2.log (fun p hp => (h.2.2.2.2.2.1 p hp).ne')
  have hfirst : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f Q → ∀ p ∈ T,
      partialU T (fun q => f q.swap) p = partialV Q f p.swap ∧
      partialV T (fun q => f q.swap) p = partialU Q f p.swap :=
    fun hf p hp => gt10_swap_partials hT (hf.differentiableOn (by norm_num)) hp
  have hmix : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f Q → ∀ p ∈ T,
      partialU T (partialV T (fun q => f q.swap)) p = partialU Q (partialV Q f) p.swap := by
    intro f hf p hp
    have he : EqOn (partialV T (fun q => f q.swap)) (fun q => partialU Q f q.swap) T :=
      fun q hq => (hfirst hf q hq).2
    rw [partialU_congr he hp,
      (gt10_swap_partials hT ((contDiffOn_partialU (n := 1) hf h.2.1).differentiableOn one_ne_zero) hp).1]
    exact (partialU_partialV_comm hf h.2.1 hp
      (by rw [closure_interior_rect hu hv]; exact hp)).symm
  have hfluxU : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialU Q r q) Q :=
    ((hΩ2.of_le (by norm_num)).inv (fun p hp => (h.2.2.2.2.2.1 p hp).ne')).mul
      (contDiffOn_partialU (n := 1) hr2 h.2.1)
  have hfluxV : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialV Q r q) Q :=
    ((hΩ2.of_le (by norm_num)).inv (fun p hp => (h.2.2.2.2.2.1 p hp).ne')).mul
      (contDiffOn_partialV (n := 1) hr2 h.2.1)
  rw [← hTeq]
  refine ⟨h.1,hT,hreg h.2.2.1,hreg h.2.2.2.1,hreg h.2.2.2.2.1,
    fun p hp => h.2.2.2.2.2.1 p.swap hp,?_⟩
  intro p hp
  obtain ⟨ef,er,ew,eu,ev⟩ := h.2.2.2.2.2.2 p.swap hp
  obtain ⟨ru,rv⟩ := hfirst hr2 p hp
  obtain ⟨fu,fv⟩ := hfirst hφ2 p hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hmix hφ2 p hp,ru,rv,fu,fv]
    linear_combination ef
  · rw [hmix hr2 p hp]; exact er
  · rw [hmix hω2 p hp,fu,fv]
    linear_combination ew
  · have he : EqOn (fun q => (Ω q.swap)⁻¹ * partialU T (fun x => r x.swap) q)
        (fun q => (Ω q.swap)⁻¹ * partialV Q r q.swap) T := by
      intro q hq; dsimp only; rw [(hfirst hr2 q hq).1]
    rw [partialU_congr he hp,
      (gt10_swap_partials hT (hfluxV.differentiableOn one_ne_zero) hp).1,fu]
    exact ev
  · have he : EqOn (fun q => (Ω q.swap)⁻¹ * partialV T (fun x => r x.swap) q)
        (fun q => (Ω q.swap)⁻¹ * partialU Q r q.swap) T := by
      intro q hq; dsimp only; rw [(hfirst hr2 q hq).2]
    rw [partialV_congr he hp,
      (gt10_swap_partials hT (hfluxU.differentiableOn one_ne_zero) hp).2,fv]
    exact eu

end CriticalCollapse.GtCore148
