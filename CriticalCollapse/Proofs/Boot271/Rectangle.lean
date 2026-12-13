module

public import CriticalCollapse.Proofs.Boot271.Sweep

@[expose] public section
namespace CriticalCollapse.Boot271
open Set Geom LocRi191 C3xCont212

/-- Graph node GT-CONT-BOOT, rectangle form: BS0–BS3 and continuity of the normalized functionals close the
bootstrap on P and give the improved bounds on closure(P minus P0).
The two pairs of preliminary constants are combined internally. -/
theorem gtContBoot_typeR {k m : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ r₁ M₀ M₁ : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ a₀ Ωd rd φd) (hmax : IsMaximalBackwardDevelopment d)
    (hΛ : Λ < 0) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    {P₀ P : Set (ℝ × ℝ)} (hP₀c : IsCompact P₀) (hP₀ : IsBPast (kR u₁ u₂ v₁ v₂) P₀)
    (hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hP₀P : P₀ ⊆ P) (hP₀D : P₀ ⊆ d.domain)
    (q : Fin m → (ℝ × ℝ) → ℝ)
    (hq : ∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ P₀)))
    (hBS0 : ∀ p ∈ P₀, r₀ ≤ d.radius p ∧ d.lapse p ≤ M₀)
    (hBS1 : ∀ i, ∀ p ∈ d.domain ∩ closure (P \ P₀),
      tauR u₂ v₁ p = 0 ∨ p ∈ P₀ → q i p ≤ 1)
    (hBS2 : ∀ G, IsCompact G → IsBPast (kR u₁ u₂ v₁ v₂) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1/2)
    (hBS3 : ∀ G, IsCompact G → IsBPast (kR u₁ u₂ v₁ v₂) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ P₀), r₁ ≤ d.radius p ∧ d.lapse p ≤ M₁) :
    P ⊆ d.domain ∧ ∀ i, ∀ p ∈ closure (P \ P₀), q i p ≤ 1/2 := by
  let b : (ℝ × ℝ) → ℝ := fun p =>
    max (min r₀ r₁ - d.radius p) (d.lapse p - max M₀ M₁)
  have hb : ContinuousOn b d.domain :=
    (continuousOn_const.sub d.solution.2.2.2.1.continuousOn).sup
      (d.solution.2.2.1.continuousOn.sub continuousOn_const)
  have hb0 : ∀ p ∈ P₀, b p ≤ 0 := by
    intro p hp
    obtain ⟨hr,hM⟩ := hBS0 p hp
    exact max_le (sub_nonpos.mpr ((min_le_left _ _).trans hr))
      (sub_nonpos.mpr (hM.trans (le_max_left _ _)))
  have hb3 : ∀ G, IsCompact G → IsBPast (kR u₁ u₂ v₁ v₂) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ P₀), b p ≤ 0 := by
    intro G hGc hG h0 hsub hqG p hp
    obtain ⟨hr,hM⟩ := hBS3 G hGc hG h0 hsub hqG p hp
    exact max_le (sub_nonpos.mpr ((min_le_right _ _).trans hr))
      (sub_nonpos.mpr (hM.trans (le_max_right _ _)))
  apply gtContBoot_sweep hPc hP hP₀c hP₀ hP₀P hP₀D d.relativeOpen
    (by unfold tauR; fun_prop)
    (fun p hp => by
      obtain ⟨⟨_,hu⟩,⟨hv,_⟩⟩ := hP.1 hp
      unfold tauR; linarith)
    (fun p hp => d.contains (Or.inl ⟨by
      show p.1 = u₂
      have hh := hP.1 hp.1
      have he : (u₂-p.1)+(p.2-v₁) = 0 := hp.2
      linarith [hh.1.2,hh.2.1],(hP.1 hp.1).2⟩))
    (fun t => (gtContBp_typeR u₁ u₂ v₁ v₂).2.2.2.2.1 P hP hPc t)
    hb hq hb0 hBS1 hBS2 hb3
  intro G hGc hG _ hbound
  exact (Rm267.gtContR d hmax hΛ (lt_min hr₀ hr₁) hGc hG
    (fun p hp => by
      have hh := hbound p hp
      exact ⟨sub_nonpos.mp ((le_max_left _ _).trans hh),
        sub_nonpos.mp ((le_max_right _ _).trans hh)⟩)).1

end CriticalCollapse.Boot271
