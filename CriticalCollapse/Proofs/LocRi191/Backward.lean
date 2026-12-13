module

public import CriticalCollapse.Proofs.Geom.BPastM
public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.CextO.Locality

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Filter Topology

/--: a backward development of fixed fields on the data set
A in the ambient chart K. G is the prescribed centre set (empty for type R,
K intersect centerLine for type M). Regularity and all five field equations
are the frozen within-domain IsDoubleNullSolution predicate. -/
structure BackwardDevelopment (k : ℕ) (Λ : ℝ) (K A G : Set (ℝ × ℝ))
    (a : ℝ → ℝ) (Ωd rd φd : ℝ × ℝ → ℝ) where
  domain : Set (ℝ × ℝ)
  lapse : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  sub : domain ⊆ K
  relativeOpen : ∃ O, IsOpen O ∧ domain = O ∩ K
  past : Geom.IsBPast K domain
  contains : A ⊆ domain
  solution : IsDoubleNullSolution k Λ domain lapse radius scalar
  data : EqOn lapse Ωd A ∧ EqOn radius rd A ∧ EqOn scalar φd A
  positive : ∀ p ∈ domain, p ∉ G → 0 < radius p
  centre : ∀ p ∈ domain ∩ G, radius p = 0 ∧
    partialV domain radius p = 1/2 ∧ lapse p = 1 ∧ scalar p = a p.1

/-- Graph node GT-CONT-U(a), rectangle case:
backward developments of the same rectangle data agree on their overlap.
No positive lower bound is assumed: compactness supplies it for GT-17. -/
theorem gtContU_rectangle_overlap {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd) :
    EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
      EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
      EqOn d.scalar e.scalar (d.domain ∩ e.domain) := by
  have heq : ∀ p ∈ d.domain ∩ e.domain,
      d.lapse p = e.lapse p ∧ d.radius p = e.radius p ∧ d.scalar p = e.scalar p := by
    intro p hp
    have hpK := d.sub hp.1
    have hL : ∀ v ∈ Icc ξ₁ p.2, (u₂,v) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := by
      intro v hv
      exact Or.inl ⟨rfl, hv.1, hv.2.trans hpK.2.2⟩
    have hB : ∀ u ∈ Icc p.1 u₂, (u,ξ₁) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := by
      intro u hu
      exact Or.inr ⟨⟨hpK.1.1.trans hu.1, hu.2⟩, rfl⟩
    have hed (q : ℝ × ℝ) (hq : q ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂) :
        d.lapse q = e.lapse q ∧ d.radius q = e.radius q ∧ d.scalar q = e.scalar q :=
      ⟨(d.data.1 hq).trans (e.data.1 hq).symm,
        (d.data.2.1 hq).trans (e.data.2.1 hq).symm,
        (d.data.2.2 hq).trans (e.data.2.2 hq).symm⟩
    by_cases hu : p.1 = u₂
    · exact hed p (Or.inl ⟨hu, hpK.2⟩)
    by_cases hv : ξ₁ = p.2
    · exact hed p (Or.inr ⟨hpK.1, hv.symm⟩)
    let Q := Icc p.1 u₂ ×ˢ Icc ξ₁ p.2
    have hQ : UniqueDiffOn ℝ Q :=
      (uniqueDiffOn_Icc (lt_of_le_of_ne hpK.1.2 hu)).prod
        (uniqueDiffOn_Icc (lt_of_le_of_ne hpK.2.1 hv))
    have hsub (f : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd) (hf : p ∈ f.domain) : Q ⊆ f.domain := by
      intro q hq
      exact f.past.2 p hf q ⟨⟨hpK.1.1.trans hq.1.1, hq.1.2⟩,
        ⟨hq.2.1, hq.2.2.trans hpK.2.2⟩⟩ ⟨hq.1.1, hq.2.2⟩
    have hd := Model2.isDoubleNullSolution_mono d.solution (hsub d hp.1) hQ
    have he := Model2.isDoubleNullSolution_mono e.solution (hsub e hp.2) hQ
    have heq := Bnc181.bnc04_rectangle_eq (Ne.symm hu) hv hd he
      (by simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using (Subset.rfl : Q ⊆ Q))
      (fun q hq => d.positive q (hsub d hp.1 (by
        simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using hq)) (by simp))
      (fun q hq => e.positive q (hsub e hp.2 (by
        simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using hq)) (by simp))
      (fun v hv => hed _ (hL v (by simpa only [uIcc_of_le hpK.2.1] using hv)))
      (fun u hu => hed _ (hB u (by simpa only [uIcc_of_ge hpK.1.2] using hu)))
    exact heq p (by simpa only [uIcc_of_ge hpK.1.2, uIcc_of_le hpK.2.1] using
      (show p ∈ Q from ⟨⟨le_rfl, hpK.1.2⟩, hpK.2.1, le_rfl⟩))
  exact ⟨fun p hp => (heq p hp).1, fun p hp => (heq p hp).2.1,
    fun p hp => (heq p hp).2.2⟩

end CriticalCollapse.LocRi191
