module

public import CriticalCollapse.Proofs.ExtOwnerA.LowTrace
public import CriticalCollapse.Proofs.P5a288.Characteristic
public import CriticalCollapse.Proofs.P5a288.PositiveCone
public import CriticalCollapse.Proofs.P5a288.Energies

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph nodes P5IMP-A1 and P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): the actual scalar low estimate on any positive-height
bootstrap rectangle, including the outgoing characteristic edge. -/
theorem auxiliary_scalar_low_on_rectangle_raw (n k : ℕ) (C_H : ℝ) (hCH : 0 ≤ C_H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ uIn ε T S : ℝ),
    0 < ε → ε < -uIn → |uIn| ≤ 1 → 0 < T → T ≤ 1 → 0 < S →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ →
    (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1))) →
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) → y 0 = r (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T, 0 < t →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B φ m.scalar)
        (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] φ) (u,0)| ≤
        C*V*|u|^(((i:ℝ)+1)*w) := by
  refine ⟨2+(k+1)*C_H,by positivity,?_⟩
  intro Λ uIn ε T S hε hεin huIn hT hT1 hS Ω2 r φ hs h3 y hy hy0 hy1 m a ha t ht htpos
  dsimp only
  intro hrect hA4
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let c := fun j u => ((partialV B)^[j] φ) (u,0)
  have htrace := Bt233.development_traces hs hS hy0 m
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hren := renormalizedField_of_positiveCone hε hεin hT hS hs hr0 hy hy0 hy1 m
  have hDI : m.domain ⊆ Icc uIn (-ε) ×ˢ (univ : Set ℝ) := fun p hp => ⟨(m.sub hp).1,mem_univ _⟩
  have heq : Ren227.renormalizedScalarField k B φ m.scalar =
      fun p => m.scalar p-Ren227.taylorVPart k c 0 p := by
    funext p
    rw [Ren227.taylorVPart_eq]
    rfl
  have hjets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
      ((partialV m.domain)^[j] m.scalar) (u,0) = c j u := by
    intro u hu j hj
    have hz := (hren.2.2 u hu).2 j hj
    rw [heq,Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1 m.solution.2.2.2.2.1 c hren.1 hj
      (show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))] at hz
    dsimp only at hz
    rw [Ren227.taylorVPart_zero k c hj u] at hz
    exact sub_eq_zero.mp hz
  intro u hu V hV i hi
  have huB : u ∈ Icc uIn (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hu0 : u < 0 := by linarith [hu.2]
  have huIn0 : uIn < 0 := by linarith
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0,abs_of_neg huIn0] at *; linarith [huB.1]
  have hh := scalar_low_on_vertical_trace c htpos (ht.2.trans hT1)
    (by positivity : 0 ≤ Elem.b0c n^2+1) hCH (show (0:ℝ) ≤ 1 by norm_num)
    m.solution.2.1 hDI huB (abs_pos.mpr hu0.ne) hx1
    (fun v hv => hrect ⟨hu,hv⟩) m.solution.2.2.2.2.1 hren.1 h3 hjets
    (by
      intro v hv j hj
      rw [← heq]
      simpa only [one_mul] using
        (outgoing_flux_le_energyV m.domain _ hu.2 hv.1 j).trans (hA4 u hu v hv j hj))
    V hV i (by have := hs.1; omega)
  simpa only [one_add_one_eq_two] using hh

end CriticalCollapse.ExtOwnerA
