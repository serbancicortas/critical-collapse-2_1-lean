module

public import Mathlib
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse.BnChainB

open Set

/-- The scalar on a fixed outgoing cone in its area-radius coordinate,
 BN-10(iv), L.323-325. The inverse is taken on the
entire cone interval, rather than separately on the regional pieces. -/
noncomputable def coneDatum (u a b : ℝ) (r φ : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  φ (u, Function.invFunOn (fun w => r (u,w)) (Icc a b) ρ)

/-- Graph node BN-05e ( §5/A7-A8): assemble the complete four equal-radius
predecessors and retain all four clauses of the exterior C1 predecessor.
The three intermediate radii are the regional interface radii, with the
same global inverse used on all four pieces. Constants are chosen before
epsilon, and the final threshold is the finite regional minimum. -/
theorem bn05e_of_inputs
    {c α η uIn Vsharp V₀ a₀ εRI εS1 εS2 εExt εC1 : ℝ}
    {a x₁ x₂ x₃ : ℝ → ℝ} {r φ : ℝ → ℝ × ℝ → ℝ}
    {r₀ φ₀ : ℝ × ℝ → ℝ}
    {Dext : ℝ → Set (ℝ × ℝ)} {Dbg : Set (ℝ × ℝ)}
    (huIn : -1 < uIn ∧ uIn < 0)
    (hεRI : 0 < εRI) (hεS1 : 0 < εS1) (hεS2 : 0 < εS2)
    (hεExt : 0 < εExt) (hεC1 : 0 < εC1)
    (hRI : ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εRI, ∀ i ≤ 2,
      ∀ ρ ∈ Icc 0 (x₁ ε),
        |iteratedDerivWithin i (coneDatum uIn (a ε) Vsharp (r ε) (φ ε))
            (Icc 0 (r ε (uIn,Vsharp))) ρ -
          iteratedDerivWithin i (coneDatum uIn a₀ V₀ r₀ φ₀)
            (Icc 0 (r₀ (uIn,V₀))) ρ| ≤ C*ε)
    (hS1 : ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εS1, ∀ i ≤ 2,
      ∀ ρ ∈ Icc (x₁ ε) (x₂ ε),
        |iteratedDerivWithin i (coneDatum uIn (a ε) Vsharp (r ε) (φ ε))
            (Icc 0 (r ε (uIn,Vsharp))) ρ -
          iteratedDerivWithin i (coneDatum uIn a₀ V₀ r₀ φ₀)
            (Icc 0 (r₀ (uIn,V₀))) ρ| ≤ C*ε)
    (hS2 : ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εS2, ∀ i ≤ 2,
      ∀ ρ ∈ Icc (x₂ ε) (x₃ ε),
        |iteratedDerivWithin i (coneDatum uIn (a ε) Vsharp (r ε) (φ ε))
            (Icc 0 (r ε (uIn,Vsharp))) ρ -
          iteratedDerivWithin i (coneDatum uIn a₀ V₀ r₀ φ₀)
            (Icc 0 (r₀ (uIn,V₀))) ρ| ≤ C*ε)
    (hExt : ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εExt, ∀ i ≤ 2,
      ∀ ρ ∈ Icc (x₃ ε) (r ε (uIn,Vsharp)),
        |iteratedDerivWithin i (coneDatum uIn (a ε) Vsharp (r ε) (φ ε))
            (Icc 0 (r ε (uIn,Vsharp))) ρ -
          iteratedDerivWithin i (coneDatum uIn a₀ V₀ r₀ φ₀)
            (Icc 0 (r₀ (uIn,V₀))) ρ| ≤ C*ε)
    (hC1 : ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εC1,
      ∀ u ∈ Icc uIn (Elem.uEps ε), ∀ V ∈ Icc 0 Vsharp,
        |r ε (u,V)-r₀ (u,V)| ≤ C*ε*|u|^(c^2+2-2*η) ∧
        |partialU (Dext ε) (r ε) (u,V)-partialU Dbg r₀ (u,V)| ≤
          C*ε*(|u|^(2-2*η)+V*|u|^(c^2+1-2*η)) ∧
        |partialU (Dext ε) (φ ε) (u,V)-(1-ε)*partialU Dbg φ₀ (u,V)| ≤
          C*ε*|u|^(1-α-2*η) ∧
        |partialV (Dext ε) (φ ε) (u,V)-(1-ε)*partialV Dbg φ₀ (u,V)| ≤
          C*ε*|u|^(c^2+1-2*η)) :
    ∃ εstar > 0, ∃ C > 0,
      εstar = min (min εRI (min εS1 (min εS2 (min εExt εC1)))) (Elem.eps1 uIn) ∧
      (∀ ε ∈ Ioo (0 : ℝ) εstar, ∀ i ≤ 2,
        ∀ ρ ∈ Icc 0 (r ε (uIn,Vsharp)),
          |iteratedDerivWithin i (coneDatum uIn (a ε) Vsharp (r ε) (φ ε))
              (Icc 0 (r ε (uIn,Vsharp))) ρ -
            iteratedDerivWithin i (coneDatum uIn a₀ V₀ r₀ φ₀)
              (Icc 0 (r₀ (uIn,V₀))) ρ| ≤ C*ε) ∧
      (∀ ε ∈ Ioo (0 : ℝ) εstar, ∀ w ∈ Icc 0 Vsharp,
        |r ε (uIn,w)-r₀ (uIn,w)| ≤ C*ε*|uIn|^(c^2+2-2*η)) := by
  obtain ⟨CRI,hCRI,hRI⟩ := hRI
  obtain ⟨CS1,hCS1,hS1⟩ := hS1
  obtain ⟨CS2,hCS2,hS2⟩ := hS2
  obtain ⟨CE,hCE,hExt⟩ := hExt
  obtain ⟨CR,hCR,hC1⟩ := hC1
  let C := max CRI (max CS1 (max CS2 (max CE CR)))
  have h1 : CRI ≤ C := le_max_left _ _
  have h2 : CS1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : CS2 ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h4 : CE ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h5 : CR ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have heps1 : 0 < Elem.eps1 uIn := by
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    have huAbs : 0 < |uIn| := abs_pos.mpr huIn.2.ne
    apply (lt_div_iff₀ huAbs).mpr
    rw [one_mul,abs_of_neg huIn.2]
    linarith [huIn.1]
  refine ⟨_,lt_min (lt_min hεRI (lt_min hεS1 (lt_min hεS2 (lt_min hεExt hεC1)))) heps1,
    C,hCRI.trans_le h1,rfl,?_,?_⟩
  · intro ε hε i hi ρ hρ
    have hε : ε ∈ Ioo (0 : ℝ) (min εRI (min εS1 (min εS2 (min εExt εC1)))) :=
      ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
    have he1 : ε ∈ Ioo (0 : ℝ) εRI := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
    have he2 : ε ∈ Ioo (0 : ℝ) εS1 := ⟨hε.1,hε.2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩
    have he3 : ε ∈ Ioo (0 : ℝ) εS2 := ⟨hε.1,hε.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have he4 : ε ∈ Ioo (0 : ℝ) εExt := ⟨hε.1,hε.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))⟩
    rcases le_total ρ (x₁ ε) with hρ1 | hρ1
    · exact (hRI ε he1 i hi ρ ⟨hρ.1,hρ1⟩).trans
        (mul_le_mul_of_nonneg_right h1 hε.1.le)
    rcases le_total ρ (x₂ ε) with hρ2 | hρ2
    · exact (hS1 ε he2 i hi ρ ⟨hρ1,hρ2⟩).trans
        (mul_le_mul_of_nonneg_right h2 hε.1.le)
    rcases le_total ρ (x₃ ε) with hρ3 | hρ3
    · exact (hS2 ε he3 i hi ρ ⟨hρ2,hρ3⟩).trans
        (mul_le_mul_of_nonneg_right h3 hε.1.le)
    · exact (hExt ε he4 i hi ρ ⟨hρ3,hρ.2⟩).trans
        (mul_le_mul_of_nonneg_right h4 hε.1.le)
  · intro ε hε w hw
    have hback : uIn ≤ Elem.uEps ε :=
      ((Elem.bn01_between_iff huIn.2 huIn.1 hε.1).mpr
        (hε.2.trans_le (min_le_right _ _))).1.le
    have hε : ε ∈ Ioo (0 : ℝ) (min εRI (min εS1 (min εS2 (min εExt εC1)))) :=
      ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
    have he5 : ε ∈ Ioo (0 : ℝ) εC1 := ⟨hε.1,hε.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
    exact (hC1 ε he5 uIn ⟨le_rfl,hback⟩ w hw).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h5 hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.BnChainB
