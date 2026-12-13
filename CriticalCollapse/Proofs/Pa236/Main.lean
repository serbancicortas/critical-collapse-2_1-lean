module

public import CriticalCollapse.Proofs.Pa236.Core
public import CriticalCollapse.Proofs.Pa236.PositiveJets

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L39–46, L60–75; source L2062–2068):
the complete preliminary estimates P1–P4 for the source auxiliary development
under A1–A2 on the bootstrap rectangle. The constants precede epsilon,
delta_1, delta_2, the background, the auxiliary development and the rectangle.
The source boundary jet identities and their tangential derivatives are
proved using the landed provider; they are not additional hypotheses.
Zero-height rectangles and the outgoing characteristic edge are included. -/
theorem p52gPa
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (_hΛ : Λ < 0) (_hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ C_PA U : ℝ, 0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      ∀ T S : ℝ, 0 < T → T ≤ 1 → 0 < S →
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω2 r φ →
      (∀ u ∈ Icc uIn (-ε), |r (u,0)+u/2| ≤ C_H*|u|^(w+1)) →
      (∀ u ∈ Icc uIn (-ε), |partialU B r (u,0)+1/2| ≤ C_H*|u|^w) →
      (∀ u ∈ Icc uIn (-ε),
        |partialV B r (u,0)-(κ/2)*|u|^(w+1)| ≤
          C_H*|u|^(w+1)*|u|^(2-Elem.b0alpha n)) →
      (∀ u ∈ Icc uIn (-ε), ∀ i ≤ k,
        |((partialV B)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*w+1)) →
      (∀ u ∈ Icc uIn (-ε),
        C_H⁻¹*|u|^(w-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C_H*|u|^(w-1)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          C_H*|u|^((j:ℝ)*w)) →
      ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = r (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
      ∀ δ₁ δ₂ : ℝ, 2-Elem.b0alpha n ≤ δ₁ → δ₁ < δ₂ → δ₂ < w →
      ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, (u,V) ∈ m.domain) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV B)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i:ℝ)*w+δ₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
        |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤
          C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
        |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤
            C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
          |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] r) (u,0)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧
          m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤
            C_PA*|u|^((j:ℝ)*w)) ∧
        |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
            partialU B ((partialV B)^[i] r) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) := by
  dsimp only
  let w := Elem.b0c n^2+1
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨C,U₁,hC,hCdom,hCexp,hU₁,hU₁1,hcore⟩ := p52gPa_of_bottomJets k hk Λ w C_H hw hCH
  obtain ⟨U₀,hU₀,hU₀1,hzero⟩ := p52gPa_radius_range (C := C_H) hw
  refine ⟨C,min U₁ U₀,hC,lt_min hU₁ hU₀,(min_le_left _ _).trans hU₁1,?_⟩
  intro uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs h5 h6 h7 h8 h10 h12
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  have hab : uIn < -ε := by linarith
  have hb : ∀ u ∈ Icc uIn (-ε), (u,0) ∈ B :=
    fun u hu => ⟨hu,by constructor <;> linarith⟩
  have hd : ∀ u ∈ Icc uIn (-ε), (u,0) ∈ m.domain :=
    fun u hu => m.contains (Or.inr ⟨hu,rfl⟩)
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    have he := (Bt233.development_traces hs hS hy0 m).1 u hu |>.1
    rw [← he]
    exact m.positive (u,0) (hd u hu) (by simp)
  have hjets := p52gPa_development_bottomJets hεin hT hS hs hr0 hy hy0 hy1 m
  have hmix := p52gPa_bottom_mixedJets hab hs.2.1 m.solution.2.1 hb hd
    hs.2.2.2.1 m.solution.2.2.2.1 (fun u hu i hi => (hjets u hu).1 i (by omega))
  have huSub : Icc a (-ε) ⊆ Icc uIn (-ε) := Icc_subset_Icc ha.1 le_rfl
  have ha0 : a < 0 := by linarith [ha.2]
  have huIn0 : uIn < 0 := by linarith
  have haU : |a| ≤ U₁ := by
    have hi := huIn.trans (min_le_left U₁ U₀)
    rw [abs_of_neg ha0,abs_of_neg huIn0] at *
    linarith [ha.1]
  have hCbase : C_H ≤ C := by linarith
  have hγ : 0 < 2-Elem.b0alpha n := (Elem.b0Par_two_sub_alpha n hn).2.1
  by_cases htpos : 0 < t
  · exact hcore δ₁ δ₂ (2-Elem.b0alpha n) κ a ε t (by linarith) (by linarith) hδ₁
      hε ha.2 haU htpos (ht.2.trans hT1) B m.domain r m.radius Ω2 m.lapse m.scalar
      m.solution (p52gPa_domain_calculus hεin hT m) hrect
      (fun u hu i hi => (hjets u (huSub hu)).1 i (by omega))
      (fun u hu i hi => hmix u (huSub hu) i (by omega))
      (fun u hu => h5 u (huSub hu)) (fun u hu => h6 u (huSub hu))
      (fun u hu => h7 u (huSub hu)) (fun u hu => h8 u (huSub hu))
      (fun u hu => hs.2.2.2.2.2.1 (u,0) (hb u (huSub hu)))
      (fun u hu => h10 u (huSub hu)) (fun u hu => h12 u (huSub hu)) hA1 hA2
  · have ht0 : t = 0 := by linarith [ht.1]
    subst t
    intro u hu V hV
    have hV0 : V = 0 := by linarith [hV.1,hV.2]
    subst V
    have huB := huSub hu
    have hu0 : u < 0 := by linarith [hu.2]
    have huU : |u| ≤ U₀ := by
      have hi := huIn.trans (min_le_right U₁ U₀)
      rw [abs_of_neg hu0,abs_of_neg huIn0] at *
      linarith [huB.1]
    have hr0 : m.radius (u,0) = r (u,0) := by simpa using (hjets u huB).1 0 (by omega)
    have hΩ0 : m.lapse (u,0) = Ω2 (u,0) := (Bt233.development_traces hs hS hy0 m).1 u huB |>.2.1
    have hrr := hzero u hu0 huU (r (u,0)) (h5 u huB)
    have hC1 : C_H⁻¹ ≥ C⁻¹ := inv_anti₀ (by linarith : 0 < C_H) hCbase
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have he := (hjets u huB).1 1 (by omega)
      simp only [Function.iterate_one] at he
      rw [he]
      exact (h7 u huB).trans (by gcongr)
    · rw [hr0]
      exact (h5 u huB).trans (by gcongr)
    · rw [hr0]; exact hrr.1
    · rw [hr0]; exact hrr.2
    · intro i hi
      rw [(hjets u huB).1 (i+1) (by omega),(hjets u huB).1 i (by omega)]
      constructor
      · have hh := h8 u huB (i+1) (by omega)
        simp only [Nat.cast_add,Nat.cast_one] at hh
        exact hh.trans (by gcongr)
      · simp
    · rw [hΩ0]
      exact ⟨(by gcongr : C⁻¹*|u|^(w-1) ≤ C_H⁻¹*|u|^(w-1)).trans (h10 u huB).1,
        (h10 u huB).2.trans (by gcongr)⟩
    · intro j hj hjk
      rw [(hjets u huB).2 j (by omega)]
      exact (h12 u huB j hj hjk).trans (by gcongr)
    · have he := hmix u huB 0 (by omega)
      simp only [Function.iterate_zero_apply] at he
      rw [he]
      exact (h6 u huB).trans (by gcongr)
    · intro i hi
      rw [hmix u huB i (by omega)]
      simp

end CriticalCollapse.Pa236
