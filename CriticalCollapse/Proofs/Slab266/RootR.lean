module

public import CriticalCollapse.Proofs.Slab266.RectangleStep

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Geom Ap263 LocRi191

/-- Graph node GT-CONT-SLAB, type R: under the
rectangle node contract, one positive width extends every known u slice
of compact backward-past P. Compactness derives the full data C1 constant;
GT-CONT-AP derives C1 on the known region. The width is then fixed using
only those constants, the radius gap and the side lengths, before s.
No trace bound, strip existence or regularity premise is added. -/
theorem gtContSlab_typeR {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ M : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ a₀ Ωd rd φd) (hmax : IsMaximalBackwardDevelopment d)
    (hΛ : Λ < 0) (hr₀ : 0 < r₀)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hbound : ∀ p ∈ d.domain ∩ P, r₀ ≤ d.radius p ∧ d.lapse p ≤ M) :
    ∃ a > 0, ∀ s ∈ Icc u₁ u₂,
      P ∩ {p | s < p.1} ⊆ d.domain → P ∩ {p | s-a/2 < p.1} ⊆ d.domain := by
  have hdeg (hside : u₂ ≤ u₁ ∨ v₂ ≤ v₁) : P ⊆ d.domain := by
    intro p hp
    have hpK := hP.1 hp
    apply d.contains
    rcases hside with hu | hv
    · exact Or.inl ⟨by change p.1 = u₂; linarith [hpK.1.1,hpK.1.2],hpK.2⟩
    · exact Or.inr ⟨hpK.1,by change p.2 = v₁; linarith [hpK.2.1,hpK.2.2]⟩
  by_cases hu : u₁ < u₂
  · by_cases hv : v₁ < v₂
    · have hAc : IsCompact (dataR u₁ u₂ v₁ v₂) :=
        (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_singleton)
      obtain ⟨B,hB⟩ := hAc.exists_bound_of_continuousOn
        ((gtContSlab_sizeContinuous d.solution).mono d.contains)
      let CZ := |B|+1
      have hdata : ∀ p ∈ dataR u₁ u₂ v₁ v₂,
          firstOrderSize d.domain d.lapse d.radius d.scalar p ≤ CZ := by
        intro p hp
        calc _ ≤ |firstOrderSize d.domain d.lapse d.radius d.scalar p| := le_abs_self _
          _ ≤ B := by simpa only [Real.norm_eq_abs] using hB p hp
          _ ≤ CZ := by dsimp [CZ]; linarith [le_abs_self B]
      have hcl : closure (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)) ⊆ dataR u₁ u₂ v₁ v₂ :=
        closure_minimal inter_subset_left hAc.isClosed
      let C₁ := firstOrderBound Λ r₀ (max M 0) (max CZ 1) ((u₂-u₁)+(v₂-v₁))
      have hC₁ : 0 < C₁ := lt_of_lt_of_le
        (lt_of_lt_of_le zero_lt_one (le_max_right CZ 1))
        (firstOrderBound_ge_control (le_max_right _ _)
          (lt_of_lt_of_le zero_lt_one (le_max_right CZ 1)) (by linarith))
      have hAP := gtContAp_typeR d hΛ hu hv hPc hP hr₀
        (fun p hp => hbound p hp.1) (fun p hp => hdata p (hcl hp.2))
      exact gtContSlab_rectangleStep d hmax hu hv hr₀ hC₁ hPc hP
        (fun p hp => ⟨(hbound p hp).1,hAP p hp⟩)
        (fun u hum => hdata (u,v₁) (Or.inr ⟨hum,rfl⟩))
    · exact ⟨1,zero_lt_one,fun _ _ _ p hp => hdeg (Or.inr (le_of_not_gt hv)) hp.1⟩
  · exact ⟨1,zero_lt_one,fun _ _ _ p hp => hdeg (Or.inl (le_of_not_gt hu)) hp.1⟩

end CriticalCollapse.Slab266
