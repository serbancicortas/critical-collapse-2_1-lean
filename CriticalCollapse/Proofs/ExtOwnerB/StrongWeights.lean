module

public import CriticalCollapse.Proofs.ExtOwnerB.EndpointRadius
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.P5a288.Low
public import CriticalCollapse.Proofs.P5a288.Characteristic
public import CriticalCollapse.Proofs.P51x289.Restriction

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph node P5IMP-W (P51-P52-IMPROVE L154–171): A2w follows
from the complete I2 predecessor. A1w is derived from the actual Ray
equation, PA and the low scalar estimate obtained from A4. The full
bootstrap closure conclusion is retained, including its endpoint clauses;
the proof of A1w uses only the original A1–A4 clauses. Constants precede
both bootstrap exponents, all fields and epsilon. -/
theorem p5impW_of_inputs (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H C₃ Cw : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hC₃ : 0 ≤ C₃) :
    ∃ M U : ℝ, 0 < M ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S δ₁ δ₂ : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S → 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    (hBootstrapClosure : R ⊆ m.domain ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
    (hP5IMPA2 :
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤
          C₃*V*|u|^(((i:ℝ)+1)*w)) ∧
      (C₃*|uIn|^(w-δ₂) ≤ 1/2 →
        ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤
          (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂))) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C₃*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        M*V*|u|^(((i:ℝ)+2)*w+1) := by
  obtain ⟨A,U,hA,hU,hU1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  let Cφ := 1+1+(k+1)*C_H
  let P := C_H+Cφ
  obtain ⟨M,hM,hendpoint⟩ := radius_endpoint_of_preliminary k (A+1) A P A C₃ Cφ
    (by positivity) hA.le (by dsimp [P,Cφ]; positivity) hA.le hC₃ (by dsimp [Cφ]; positivity)
  refine ⟨M,U,hM,hU,hU1,?_⟩
  intro uIn ε T S δ₁ δ₂ hε hεin huIn hT hT1 hS hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m
  dsimp only
  intro hClosure hI2
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let R := Icc uIn (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  have hab : uIn < -ε := by linarith
  have hR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hfull : R ⊆ m.domain := hClosure.1
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hp := hpa uIn ε hε hεin huIn T S hT hT1 hS
    b.lapse b.radius b.scalar b.solution b.radiusValue b.radiusU b.radiusV
    (fun u hu j hj => b.radiusJets u hu j (by omega))
    (by simpa only [add_sub_cancel_right] using b.lapseValue)
    (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
    y hy hy0 hy1 m δ₁ δ₂
    (by have := (Elem.b0Par_two_sub_alpha n hn).2.2; linarith) hδ₁₂ hδ₂
    uIn ⟨le_rfl,hab.le⟩ T ⟨hT.le,le_rfl⟩
    (fun u hu V hV => hfull ⟨hu,hV⟩)
    (fun u hu V hV i hi => (hClosure.2.1 u hu V hV i hi).1)
    (fun u hu V hV i hi => (hClosure.2.1 u hu V hV i hi).2.1)
  have huIn1 : |uIn| ≤ 1 := (huIn.trans hU1).trans (by norm_num)
  have hLow := P5a288.mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_a4
    n k C_H 1 (by linarith) (by norm_num) hε hεin huIn1 hT hT1 hS b.solution
    b.scalarJets hy hy0 hy1 m hfull
    (fun u hu V hV i hi => by simpa only [one_mul] using (hClosure.2.1 u hu V hV i hi).2.2.2)
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < b.radius (u,0) := by
    intro u hu
    rw [← (Bt233.development_traces b.solution hS hy0 m).1 u hu |>.1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hjets := Pa236.p52gPa_development_bottomJets hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hnr (j : ℕ) (hj : j ≤ k+1) := P51x289.normal_subset hfull hR m.solution.2.1 j
    (m.solution.2.2.2.1.of_le (by exact_mod_cast hj))
  have hlog : ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) m.domain :=
    m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')
  have hnl (j : ℕ) (hj : j ≤ k) := P51x289.normal_subset hfull hR m.solution.2.1 j
    (hlog.of_le (by exact_mod_cast hj))
  have hnφ (j : ℕ) (hj : j ≤ k) := P51x289.normal_subset hfull hR m.solution.2.1 j
    (m.solution.2.2.2.2.1.of_le (by exact_mod_cast hj))
  have hscalar (u : ℝ) (hu : u ∈ Icc uIn (-ε)) (V : ℝ) (hV : V ∈ Icc 0 T)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k-1) :
      |((partialV m.domain)^[j] m.scalar) (u,V)| ≤ P*|u|^((j:ℝ)*w) := by
    have hu0 : u < 0 := by linarith [hu.2]
    have huIn0 : uIn < 0 := by linarith
    have hu1 : |u| ≤ 1 := by
      rw [abs_of_neg hu0]; rw [abs_of_neg huIn0] at huIn1; linarith [hu.1]
    have hh := scalar_weight (abs_pos.mpr hu0.ne) hu1 ⟨hV.1,hV.2.trans hT1⟩
      (by dsimp [w]; positivity : 0 ≤ w) (by dsimp [Cφ]; positivity : 0 ≤ Cφ)
      (b.scalarJets u hu j hj (by omega)) (hLow u hu V hV j hjk)
    exact hh
  have hout := hendpoint uIn ε T Λ w m.lapse m.radius m.scalar hε hab hT
    (Model2.isDoubleNullSolution_mono m.solution hfull hR)
    (fun u hu V hV j hj => by
      rw [hnr j (by omega) ⟨hu,hV⟩]
      by_cases hj0 : j=0
      · subst j
        simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
        rw [abs_of_pos ((div_pos (abs_pos.mpr (by linarith [hu.2] : u ≠ 0)) (by norm_num)).trans_le (hp u hu V hV).2.2.1)]
        exact (hp u hu V hV).2.2.2.1.trans (by nlinarith [abs_nonneg u])
      · have hh := ((hp u hu V hV).2.2.2.2.1 (j-1) (by omega)).1
        have he : ((j-1:ℕ):ℝ)+1=(j:ℝ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
        rw [show j-1+1=j by omega,he] at hh
        exact hh.trans (by gcongr; linarith))
    (fun u hu V hV j hj hjk => by rw [hnl j (by omega) ⟨hu,hV⟩]; exact (hp u hu V hV).2.2.2.2.2.2.1 j hj hjk)
    (fun u hu V hV j hj hjk => by rw [hnφ j (by omega) ⟨hu,hV⟩]; exact hscalar u hu V hV j hj hjk)
    (fun u hu V hV j hj => by
      rw [hnr j (by omega) ⟨hu,hV⟩,hnr j (by omega) ⟨hu,hz⟩,(hjets u hu).1 j (by omega)]
      exact ((hp u hu V hV).2.2.2.2.1 j hj).2)
    (fun u hu V hV j hj hjk => by
      rw [hnl j (by omega) ⟨hu,hV⟩,hnl j (by omega) ⟨hu,hz⟩,(hjets u hu).2 j (by omega)]
      exact hI2.1 u hu V hV j hjk)
    (fun u hu V hV j hj hjk => by
      rw [hnφ j (by omega) ⟨hu,hV⟩,hnφ j (by omega) ⟨hu,hz⟩]
      have hh := hLow u hu 0 hz j hjk
      simp only [mul_zero,zero_mul] at hh
      have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
      rw [he]
      exact hLow u hu V hV j hjk)
  intro u hu V hV i hi
  refine ⟨hI2.1 u hu V hV i hi,?_⟩
  have hh := hout u hu V hV i hi
  rw [hnr (i+1) (by omega) ⟨hu,hV⟩,hnr (i+1) (by omega) ⟨hu,hz⟩,
    (hjets u hu).1 (i+1) (by omega)] at hh
  exact hh

end CriticalCollapse.ExtOwnerB
