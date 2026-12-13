module

public import CriticalCollapse.Proofs.ExtOwnerA.RadiusRelative
public import CriticalCollapse.Proofs.ExtOwnerA.LowRectangleRaw
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#improve-a1
(source L2120–2125): source A2, A4 and preliminary radius/lapse estimates
give the zeroth radius increment, every higher recursive estimate and the
half-constant improvement. No A1 or A3 hypothesis is added. Constants
precede the exponents, fields, epsilon and bootstrap rectangle. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA1
    (n k : ℕ) (C_H A : ℝ) (hk : 2 ≤ k) (hCH : 0 ≤ C_H) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ uIn ε T S δ₁ δ₂ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) (y : ℝ → ℝ),
    0 < ε → ε < -uIn → |uIn| ≤ 1 → 0 < T → T ≤ 1 → 0 < S →
    δ₁ < δ₂ → δ₂ ≤ Elem.b0c n^2+1 →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ B Ω2 r φ →
    (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) → y 0 = r (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      m.radius (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤ A*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] r) (u,0)| ≤
          A*V*|u|^(((i:ℝ)+1)*w+1))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      (A⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧ m.lapse (u,V) ≤ A*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤ A*|u|^((j:ℝ)*w))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B φ m.scalar)
        (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      |partialV m.domain m.radius (u,V)-partialV B r (u,0)| ≤ C*V*|u|^(2*w+1)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, 1 ≤ i → i ≤ k-1 →
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] r) (u,0)| ≤
        C*(V*|u|^(((i:ℝ)+1)*w+δ₂+1)+
          ∑ j ∈ Finset.range i, |u|^(((i-j:ℕ):ℝ)*w)*
            |((partialV m.domain)^[j+1] m.radius) (u,V)-((partialV B)^[j+1] r) (u,0)|)) ∧
    (C*|uIn|^(δ₂-δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] r) (u,0)| ≤
          (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+δ₁)) := by
  obtain ⟨P,hP,hscalar⟩ := auxiliary_scalar_low_on_rectangle_raw n k C_H hCH
  let B₀ := A+C_H+P+1
  have hB : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hAB : A ≤ B₀ := by dsimp [B₀]; linarith
  have hHPB : C_H+P ≤ B₀ := by dsimp [B₀]; linarith
  have hPB : P ≤ B₀ := by dsimp [B₀]; linarith
  have hHB : C_H ≤ B₀ := by dsimp [B₀]; linarith
  have hB1 : 1 ≤ B₀ := by dsimp [B₀]; linarith
  obtain ⟨K,hK,htop⟩ := radius_top_increment_of_relative_differences k B₀ hk hB
  let C := max A K
  have hC : 0 < C := hK.trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro Λ uIn ε T S δ₁ δ₂ Ω2 r φ y hε hεin huIn hT hT1 hS hδ₁₂ hδ₂
  dsimp only
  intro hs h3 hy hy0 hy1 m a ha t ht hrect h2 h3r hA2 hA4
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let w := Elem.b0c n^2+1
  have huIn0 : uIn < 0 := by linarith
  have husub : Icc a (-ε) ⊆ Icc uIn (-ε) := Icc_subset_Icc ha.1 le_rfl
  have hx (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ |uIn| ∧ |u| ≤ 1 := by
    have hu0 : u < 0 := by linarith [hu.2]
    have hua : |u| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg huIn0]; linarith [(husub hu).1]
    exact ⟨abs_pos.mpr hu0.ne,hua,hua.trans huIn⟩
  have htrace := Bt233.development_traces hs hS hy0 m
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hbottom := Pa236.p52gPa_development_bottomJets hεin hT hS hs hr0 hy hy0 hy1 m
  have hmain : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] r) (u,0)| ≤
        C*V*|u|^(((i:ℝ)+1)*w+1+δ₂) := by
    by_cases htpos : 0 < t
    · have hLow := hscalar Λ uIn ε T S hε hεin huIn hT hT1 hS Ω2 r φ hs h3 y hy hy0 hy1 m
        a ha t ht htpos hrect hA4
      intro u hu V hV i hi
      have hzero : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,htpos.le⟩
      by_cases hitop : i+1 = k
      · have hφbottom (j : ℕ) (hj : j ≤ k-1) :
            ((partialV m.domain)^[j] m.scalar) (u,0) = ((partialV B)^[j] φ) (u,0) := by
          have hh := hLow u hu 0 hzero j hj
          simp only [mul_zero,zero_mul] at hh
          exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
        have hh := htop |u| w δ₂ t Λ u V m.domain m.lapse m.radius m.scalar (hx u hu).1 htpos hV m.solution
          (fun v hv => hrect ⟨hu,hv⟩)
          (by
            intro j hj
            refine ⟨?_,?_,?_⟩
            · by_cases hj0 : j = 0
              · subst j
                simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
                rw [abs_of_pos (m.positive (u,V) (hrect ⟨hu,hV⟩) (by simp))]
                exact (h2 u hu V hV).1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB1 (abs_nonneg u))
              · have hj' : j-1+1 = j := by omega
                have hjc : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
                have hh := ((h2 u hu V hV).2 (j-1) (by omega)).1
                rw [hj',hjc] at hh
                exact hh.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
            · by_cases hj0 : j = 0
              · subst j
                simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
                rw [abs_of_pos (m.positive (u,0) (hrect ⟨hu,hzero⟩) (by simp))]
                exact (h2 u hu 0 hzero).1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB1 (abs_nonneg u))
              · have hj' : j-1+1 = j := by omega
                have hjc : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
                have hh := ((h2 u hu 0 hzero).2 (j-1) (by omega)).1
                rw [hj',hjc] at hh
                exact hh.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
            · rw [(hbottom u (husub hu)).1 j (by omega)]
              have hh := ((h2 u hu V hV).2 j hj).2
              have hp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.2
                (show (j:ℝ)*w+δ₂+1 ≤ ((j:ℝ)+1)*w+1 by dsimp [w] at *; nlinarith)
              exact (hh.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hV.1))).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hV.1) (by positivity)))
          (by
            intro j hj hjk
            refine ⟨?_,?_,?_⟩
            · exact ((h3r u hu V hV).2 j hj hjk).trans (mul_le_mul_of_nonneg_right hAB (by positivity))
            · exact ((h3r u hu 0 hzero).2 j hj hjk).trans (mul_le_mul_of_nonneg_right hAB (by positivity))
            · rw [(hbottom u (husub hu)).2 j (by omega)]
              exact (hA2 u hu V hV j hjk).trans (mul_le_mul_of_nonneg_right
                (show V ≤ B₀*V by nlinarith [hV.1]) (by positivity)))
          (by
            intro j hj hjk
            refine ⟨?_,?_,?_⟩
            · have hh := ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2.2
                ⟨hV.1,hV.2.trans (ht.2.trans hT1)⟩ (by dsimp [w]; positivity : 0 ≤ w) hP.le
                (h3 u (husub hu) j hj (by omega)) (hLow u hu V hV j hjk)
              exact hh.trans (mul_le_mul_of_nonneg_right hHPB (by positivity))
            · rw [hφbottom j hjk]
              exact (h3 u (husub hu) j hj (by omega)).trans (mul_le_mul_of_nonneg_right hHB (by positivity))
            · rw [hφbottom j hjk]
              have hp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.2
                (show (j:ℝ)*w+δ₂ ≤ ((j:ℝ)+1)*w by dsimp [w] at *; nlinarith)
              exact ((hLow u hu V hV j hjk).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hP.le hV.1))).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPB hV.1) (by positivity)))
        rw [(hbottom u (husub hu)).1 k (by omega)] at hh
        rw [hitop]
        have hic : (i:ℝ)+1 = (k:ℝ) := by exact_mod_cast hitop
        rw [hic,show (k:ℝ)*w+1+δ₂ = (k:ℝ)*w+δ₂+1 by ring]
        exact hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right A K) hV.1) (by positivity))
      · have hj : i+1 ≤ k-1 := by omega
        have hh := ((h2 u hu V hV).2 (i+1) hj).2
        simp only [Nat.cast_add,Nat.cast_one] at hh
        have hp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.2
          (show ((i:ℝ)+1)*w+1+δ₂ ≤ ((i:ℝ)+1+1)*w+1 by dsimp [w] at *; nlinarith)
        exact (hh.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hV.1))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A K) hV.1) (by positivity))
    · intro u hu V hV i hi
      have ht0 : t = 0 := by linarith [ht.1]
      have hV0 : V = 0 := by linarith [hV.1,hV.2]
      subst V
      rw [(hbottom u (husub hu)).1 (i+1) (by omega)]
      simp [B]
  refine ⟨?_,?_,?_⟩
  · intro u hu V hV
    have hh := ((h2 u hu V hV).2 1 (by omega)).2
    simp only [Function.iterate_one,Nat.cast_one,one_add_one_eq_two] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A K) hV.1) (by positivity))
  · intro u hu V hV i _hi hi
    have hsum : 0 ≤ ∑ j ∈ Finset.range i, |u|^(((i-j:ℕ):ℝ)*w)*
        |((partialV m.domain)^[j+1] m.radius) (u,V)-((partialV B)^[j+1] r) (u,0)| :=
      Finset.sum_nonneg (fun j hj => by positivity)
    have hh := hmain u hu V hV i hi
    rw [show ((i:ℝ)+1)*w+1+δ₂ = ((i:ℝ)+1)*w+δ₂+1 by ring] at hh
    nlinarith [mul_nonneg hC.le hsum]
  · intro hsmall u hu V hV i hi
    have hs : C*|u|^(δ₂-δ₁) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) (hx u hu).2.1 (by linarith)) hC.le).trans hsmall
    exact p5impA1_absorption (hx u hu).1 hV.1 hs (hmain u hu V hV i hi)

end CriticalCollapse.ExtOwnerA
