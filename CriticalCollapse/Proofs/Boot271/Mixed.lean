module

public import CriticalCollapse.Proofs.Boot271.Sweep

@[expose] public section
namespace CriticalCollapse.Boot271
open Set Geom LocRi191 Gcc258

/-- Graph node GT-CONT-BOOT, mixed form: the source BS0–BS3 close the bootstrap on the full compact
mixed test set, with the improved bounds on closure(P minus P0).
The GT-CONT-C collar width is obtained internally from DM data. -/
theorem gtContBoot_typeM {k m : ℕ} {Λ u₁ uS X₂ η c₀ c₁ M₀ M₁ : ℝ}
    {a₀ : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    {P₀ P : Set (ℝ × ℝ)} (hP₀c : IsCompact P₀) (hP₀ : IsBPast (kM u₁ uS X₂) P₀)
    (hPc : IsCompact P) (hP : IsBPast (kM u₁ uS X₂) P)
    (hP₀P : P₀ ⊆ P) (hP₀D : P₀ ⊆ d.domain)
    (q : Fin m → (ℝ × ℝ) → ℝ)
    (hq : ∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ P₀)))
    (hBS0 : ∀ p ∈ P₀, c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M₀)
    (hBS1 : ∀ i, ∀ p ∈ d.domain ∩ closure (P \ P₀),
      tauM p = 0 ∨ p ∈ P₀ → q i p ≤ 1)
    (hBS2 : ∀ G, IsCompact G → IsBPast (kM u₁ uS X₂) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1/2)
    (hBS3 : ∀ G, IsCompact G → IsBPast (kM u₁ uS X₂) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ P₀),
        c₁*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M₁) :
    P ⊆ d.domain ∧ ∀ i, ∀ p ∈ closure (P \ P₀), q i p ≤ 1/2 := by
  let b : (ℝ × ℝ) → ℝ := fun p =>
    max (min c₀ c₁ * (p.2-p.1) - d.radius p) (d.lapse p - max M₀ M₁)
  have hb : ContinuousOn b d.domain :=
    ((continuousOn_const.mul (continuous_snd.sub continuous_fst).continuousOn).sub
      d.solution.2.2.2.1.continuousOn).sup
      (d.solution.2.2.1.continuousOn.sub continuousOn_const)
  have htau : ∀ p ∈ P, 0 ≤ p.2-p.1 := fun p hp => sub_nonneg.mpr (hP.1 hp).2.2.1
  have hb0 : ∀ p ∈ P₀, b p ≤ 0 := by
    intro p hp
    obtain ⟨hr,hM⟩ := hBS0 p hp
    exact max_le (sub_nonpos.mpr
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (htau p (hP₀P hp))).trans hr))
      (sub_nonpos.mpr (hM.trans (le_max_left _ _)))
  have hb3 : ∀ G, IsCompact G → IsBPast (kM u₁ uS X₂) G →
      P₀ ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ P₀), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ P₀), b p ≤ 0 := by
    intro G hGc hG h0 hsub hqG p hp
    obtain ⟨hr,hM⟩ := hBS3 G hGc hG h0 hsub hqG p hp
    exact max_le (sub_nonpos.mpr
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (htau p (hsub hp.1).2)).trans hr))
      (sub_nonpos.mpr (hM.trans (le_max_right _ _)))
  obtain ⟨aN,_,_,hcriterion⟩ := Rm267.gtContM hΛ hdata d hmax
  apply gtContBoot_sweep hPc hP hP₀c hP₀ hP₀P hP₀D d.relativeOpen
    (by change Continuous (fun p : ℝ × ℝ => p.2-p.1); fun_prop) htau
    (fun p hp => d.contains (Or.inl ⟨by
      have he : p.2-p.1 = 0 := hp.2
      linarith,(hP.1 hp.1).1,(hP.1 hp.1).2.1⟩))
    (fun t => (gtContBp_typeM u₁ uS X₂ hdata.u_lt
      (by linarith [hdata.eta_pos,hdata.eta_right])).2.2.2.2.1 P hP hPc t)
    hb hq hb0 hBS1 hBS2 hb3
  intro G hGc hG _ hbound
  apply hcriterion G (min c₀ c₁) (max M₀ M₁) hGc hG (lt_min hc₀ hc₁)
  intro p hp
  have hh := hbound p hp.1
  exact ⟨sub_nonpos.mp ((le_max_left _ _).trans hh),
    sub_nonpos.mp ((le_max_right _ _).trans hh)⟩

end CriticalCollapse.Boot271
