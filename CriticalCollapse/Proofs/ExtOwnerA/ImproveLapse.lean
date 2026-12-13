module

public import CriticalCollapse.Proofs.ExtOwnerA.LapseRectangle
public import CriticalCollapse.Proofs.ExtOwnerA.LapseEdge
public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4, I2 and SM52): the actual
auxiliary log-lapse improvement on every bootstrap rectangle, including
zero-height rectangles and the outgoing edge. The landed PA theorem,
source data and A4 supply every analytic input internally. The constants
and threshold precede both deltas, all fields, epsilon and rectangles. -/
theorem p5impA2 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w)) ∧
    (C*|uIn|^(w-δ₂) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤
            (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂)) := by
  obtain ⟨A,U,hA,hU,hU1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨M,hM,hrectBound⟩ := lapse_on_bootstrap_rectangle n k Λ κ C_H A hk (by linarith) hA.le
  let E := (k+1:ℝ)*C_H
  let C := max M E
  have hC : 0 < C := hM.trans_le (le_max_left _ _)
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let w := Elem.b0c n^2+1
  have hab : uIn < -ε := by linarith
  have huIn0 : uIn < 0 := by linarith
  have huIn1 : |uIn| ≤ 1 := (huIn.trans hU1).trans (by norm_num)
  have hε1 : ε ≤ 1 := by rw [abs_of_neg huIn0] at huIn1; linarith
  have hδPA : 2-Elem.b0alpha n ≤ δ₁ :=
    (Elem.b0Par_two_sub_alpha n hn).2.2.le.trans hδ₁.le
  have hp := hpa uIn ε hε hεin huIn T S hT hT1 hS b.lapse b.radius b.scalar b.solution
    b.radiusValue b.radiusU b.radiusV (fun u hu j hj => b.radiusJets u hu j (by omega))
    (by simpa only [add_sub_cancel_right] using b.lapseValue)
    (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
    y hy hy0 hy1 m δ₁ δ₂ hδPA hδ₁₂ hδ₂ a ha t ht
    (fun u hu V hV => hrect ⟨hu,hV⟩)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).1)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).2.1)
  have hmain : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w) := by
    by_cases htpos : 0 < t
    · by_cases hat : a < -ε
      · have hh := hrectBound uIn ε T S hε hεin huIn1 hT hT1 hS b y hy hy0 hy1 m
          a ha t ht hat htpos hrect hp
          (fun u hu V hV i hi => (hboot u hu V hV i hi).2.2.2)
        intro u hu V hV i hi
        exact (hh u hu V hV i hi).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left M E) hV.1) (by positivity))
      · have hae : a = -ε := by linarith [ha.2]
        intro u hu V hV i hi
        have hue : u = -ε := by linarith [hu.1,hu.2]
        subst u
        have hh := auxiliary_lapse_edge_increment hε hεin hε1 hT hT1 hS (by linarith : 0 ≤ C_H)
          b hy0 m (show V ∈ Icc 0 T from ⟨hV.1,hV.2.trans ht.2⟩) hi
        have he : E ≤ C := le_max_right _ _
        simpa only [abs_neg,abs_of_pos hε] using hh.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hV.1) (by positivity))
    · have htzero : t = 0 := by linarith [ht.1]
      intro u hu V hV i hi
      have hVzero : V = 0 := by linarith [hV.1,hV.2]
      subst V
      have htrace := Bt233.development_traces b.solution hS hy0 m
      have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < b.radius (u,0) := by
        intro u hu
        rw [← (htrace.1 u hu).1]
        exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
      have hb := Pa236.p52gPa_development_bottomJets hεin hT hS b.solution hr0 hy hy0 hy1 m
      rw [(hb u ⟨ha.1.trans hu.1,hu.2⟩).2 i (by omega)]
      simp [B]
  refine ⟨hmain,?_⟩
  intro hsmall u hu V hV i hi
  have hu0 : u < 0 := by linarith [hu.2]
  have hua : |u| ≤ |uIn| := by
    rw [abs_of_neg hu0,abs_of_neg huIn0]
    linarith [ha.1,hu.1]
  have hs : C*|u|^(w-δ₂) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg u) hua (by linarith)) hC.le).trans hsmall
  exact p5impA2_absorption (abs_pos.mpr hu0.ne) hV.1 hs (hmain u hu V hV i hi)

/-- Graph node P:main-proposition-auxiliary-exterior-region#improve-a2
(source L2113–2118): the outgoing Taylor term and the uniform I2 bulk
term yield both displayed quantitative clauses and the half-constant A2
improvement. P5IMP-A2 is instantiated internally. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA2 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C*V*(ε^(((i:ℝ)+1)*w)+|u|^(((i:ℝ)+1)*w))) ∧
    (C*|uIn|^(w-δ₂) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤
            (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂)) := by
  obtain ⟨C,U,hC,hU,hU1,hbound⟩ := p5impA2 n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  have hh := hbound uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
  refine ⟨?_,hh.2⟩
  intro u hu V hV i hi
  apply (hh.1 u hu V hV i hi).trans
  have hnon : 0 ≤ C*V*ε^(((i:ℝ)+1)*(Elem.b0c n^2+1)) :=
    mul_nonneg (mul_nonneg hC.le hV.1) (Real.rpow_nonneg hε.le _)
  nlinarith

end CriticalCollapse.ExtOwnerA
