module

public import CriticalCollapse.Proofs.Pa236.Radius
public import CriticalCollapse.Proofs.Pa236.Lapse
public import CriticalCollapse.Proofs.Bt233.Development

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L60–70): the complete P1, P2, and
paper P3 clauses, conditional only on the source bottom jet identities.
All coefficients and the radius threshold precede both bootstrap exponents,
epsilon, the rectangle, and the fields. No mixed estimate is assumed. -/
theorem p52gPa_preliminary123_of_bottomJets
    (k : ℕ) (hk : 2 ≤ k) (w C : ℝ) (hw : 0 < w) (hC : 1 ≤ C) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1/2 ∧
      ∀ (δ₁ δ₂ γ κ a ε T : ℝ), 0 ≤ δ₁ → 0 ≤ δ₂ → γ ≤ δ₁ →
      0 < ε → a ≤ -ε → |a| ≤ U → 0 < T → T ≤ 1 →
      ∀ (B D : Set (ℝ × ℝ)) (r ra Ω2 Ω2a : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → ContDiffOn ℝ (k+1 : ℕ) ra D →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, (u,V) ∈ D) →
      (∀ u ∈ Icc a (-ε), ∀ i ≤ k,
        ((partialV D)^[i] ra) (u,0) = ((partialV B)^[i] r) (u,0)) →
      (∀ u ∈ Icc a (-ε), |r (u,0)+u/2| ≤ C*|u|^(w+1)) →
      (∀ u ∈ Icc a (-ε),
        |partialV B r (u,0) - (κ/2)*|u|^(w+1)| ≤ C*|u|^(w+1)*|u|^γ) →
      (∀ u ∈ Icc a (-ε), ∀ i ≤ k,
        |((partialV B)^[i] r) (u,0)| ≤ C*|u|^((i : ℝ)*w+1)) →
      (∀ u ∈ Icc a (-ε), 0 < Ω2 (u,0)) →
      (∀ u ∈ Icc a (-ε),
        C⁻¹*|u|^(w-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C*|u|^(w-1)) →
      (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          C*|u|^((j : ℝ)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, 0 < Ω2a (u,V)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i+1] ra) (u,V) - ((partialV B)^[i+1] r) (u,0)| ≤
          V*|u|^(((i : ℝ)+1)*w+1+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i] (fun p => Real.log (Ω2a p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i : ℝ)*w+δ₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        |partialV D ra (u,V) - (κ/2)*|u|^(w+1)| ≤
          (C+1)*|u|^(w+1)*|u|^γ ∧
        |ra (u,V)+u/2| ≤ (2*C+1)*|u|^(w+1) ∧
        |u|/4 ≤ ra (u,V) ∧ ra (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV D)^[i+1] ra) (u,V)| ≤ (C+1)*|u|^(((i : ℝ)+1)*w+1) ∧
          |((partialV D)^[i] ra) (u,V) - ((partialV B)^[i] r) (u,0)| ≤
            (C+1)*V*|u|^(((i : ℝ)+1)*w+1)) ∧
        ((Real.exp 1*C)⁻¹*|u|^(w-1) ≤ Ω2a (u,V) ∧
          Ω2a (u,V) ≤ (Real.exp 1*C)*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV D)^[j] (fun p => Real.log (Ω2a p))) (u,V)| ≤
            (C+1)*|u|^((j : ℝ)*w)) := by
  obtain ⟨U,hU,hU1,hrange⟩ := p52gPa_radius_range (C := 2*C+1) hw
  refine ⟨U,hU,hU1,?_⟩
  intro δ₁ δ₂ γ κ a ε T hδ₁ hδ₂ hγδ hε ha haU hT hT1 B D r ra Ω2 Ω2a
    hD hr htrace hjets h5 h7 h8 hΩ h10 h12 hΩa hA1 hA2 u hu V hV
  have hu0 : u < 0 := by linarith [hu.2]
  have ha0 : a < 0 := by linarith
  have huU : |u| ≤ U := by
    rw [abs_of_neg hu0,abs_of_neg ha0] at *
    linarith [hu.1]
  have hu1 : |u| ≤ 1 := by linarith [huU.trans hU1]
  have hVV : V ∈ Icc 0 1 := ⟨hV.1,hV.2.trans hT1⟩
  have hbound : ∀ i ≤ k-1, ∀ v ∈ Icc 0 T,
      |((partialV D)^[i+1] ra) (u,v)| ≤ (C+1)*|u|^(((i : ℝ)+1)*w+1) := by
    intro i hi v hv
    exact p52gPa_radius_derivative hu0 hu1 ⟨hv.1,hv.2.trans hT1⟩ hδ₁
      (h8 u hu) (hA1 u hu v hv) hi (by omega)
  have hinc (i : ℕ) (hi : i ≤ k-1) := p52gPa_radius_increment hT hD
    (htrace u hu) hr (hjets u hu) hbound hi (by omega) hV
  have hrAsym := p52gPa_radius_asymptotic hV.1 hVV.2 (by linarith : 0 ≤ C)
    (h5 u hu) (by simpa using hinc 0 (by omega))
  obtain ⟨hrlo,hrhi⟩ := hrange u hu0 huU (ra (u,V)) hrAsym
  refine ⟨?_,hrAsym,hrlo,hrhi,?_,?_,?_⟩
  · apply p52gPa_asymptotic_error (abs_pos.mpr hu0.ne) hu1 hV.1 hVV.2 hγδ
      (h7 u hu)
    simpa using hA1 u hu V hV 0 (by omega)
  · intro i hi
    exact ⟨hbound i hi V hV,hinc i hi⟩
  · apply p52gPa_lapse_bound (abs_pos.mpr hu0.ne) hu1 hVV hδ₂
      (hΩa u hu V hV) (hΩ u hu) (h10 u hu)
    simpa using hA2 u hu V hV 0 (by omega)
  · intro j hj hjk
    exact p52gPa_logLapse_derivative hu0 hu1 hVV hδ₂ (h12 u hu)
      (hA2 u hu V hV) hj hjk

end CriticalCollapse.Pa236
