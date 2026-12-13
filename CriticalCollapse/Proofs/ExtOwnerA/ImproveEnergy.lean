module

public import CriticalCollapse.Proofs.ExtOwnerA.EnergyRectangle
public import CriticalCollapse.Proofs.ExtOwnerA.Improvements

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph nodes P5IMP-A3 and P5IMP-A4 (P51-P52-IMPROVE §§2.2–2.3):
the complete cubic incoming/outgoing energy bounds on every actual source
bootstrap rectangle, and both SM52 consequences. All analytic inputs,
including PA/FB and the highest mixed PDE derivative, are instantiated
internally. Constants precede both deltas, fields, endpoints and epsilon. -/
theorem p5impA3A4 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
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
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+2*δ₁) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+δ₁)) ∧
    (C*T*|uIn|^(2*δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
    (C*T*|uIn|^δ₁ ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨A,U,hA,hU,hU1,hpa⟩ :=
    Fb241.mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C,hC,hrectBound⟩ := energy_on_bootstrap_rectangle n k Λ κ C_H A hk (by linarith) hA.le
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let w := Elem.b0c n^2+1
  let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
  have huIn1 : |uIn| ≤ 1 := (huIn.trans hU1).trans (by norm_num)
  have hab : uIn < -ε := by linarith
  have hp := hpa uIn ε hε hεin huIn T S hT hT1 hS b.lapse b.radius b.scalar b.solution
    b.scalarJets b.scalarMixedJets b.radiusValue b.radiusU b.radiusV
    (fun u hu j hj => b.radiusJets u hu j (by omega))
    (fun u hu j hj => b.radiusMixedJets u hu j (by omega))
    (by simpa only [add_sub_cancel_right] using b.lapseValue)
    (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
    (fun u hu V hV => hrect ⟨hu,hV⟩)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).1)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).2.1)
  have htrace := Bt233.development_traces b.solution hS hy0 m
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < b.radius (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hren := renormalizedField_of_positiveCone hε hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hmain : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+2*δ₁) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+δ₁) := by
    by_cases htpos : 0 < t
    · by_cases hat : a < -ε
      · exact hrectBound uIn ε T S hε hεin huIn1 hT hT1 hS b y hy hy0 hy1 m
          δ₁ hδ₁ (hδ₁₂.trans hδ₂).le a ha t ht hat htpos hrect hp
          (fun u hu V hV i hi => (hboot u hu V hV i hi).2.2.2)
      · intro u hu V hV i hi
        have hue : u = -ε := by linarith [ha.2,hu.1,hu.2]
        have he := Bt233.bootstrap_energies_zero_of_inputs hab hT
          (fun s hs => m.contains (Or.inr ⟨hs,rfl⟩))
          (fun v hv => m.contains (Or.inl ⟨rfl,hv⟩)) hren.2.1
          (fun s hs j hj => (hren.2.2 s hs).2 j hj) hi
          (show u ∈ Icc uIn (-ε) from ⟨ha.1.trans hu.1,hu.2⟩)
          (show V ∈ Icc 0 T from ⟨hV.1,hV.2.trans ht.2⟩) (Or.inr hue)
        change exteriorFluxU m.domain ψ (-ε) i (u,V) = 0 ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) = 0 at he
        rw [he.1,he.2]
        constructor <;> exact mul_nonneg (mul_nonneg hC.le (pow_nonneg hV.1 3))
          (Real.rpow_nonneg (abs_nonneg u) _)
    · intro u hu V hV i hi
      have hVz : V = 0 := by linarith [ht.1,hV.1,hV.2]
      have he := Bt233.bootstrap_energies_zero_of_inputs hab hT
        (fun s hs => m.contains (Or.inr ⟨hs,rfl⟩))
        (fun v hv => m.contains (Or.inl ⟨rfl,hv⟩)) hren.2.1
        (fun s hs j hj => (hren.2.2 s hs).2 j hj) hi
        (show u ∈ Icc uIn (-ε) from ⟨ha.1.trans hu.1,hu.2⟩)
        (show V ∈ Icc 0 T from ⟨hV.1,hV.2.trans ht.2⟩) (Or.inl hVz)
      change exteriorFluxU m.domain ψ (-ε) i (u,V) = 0 ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) = 0 at he
      rw [he.1,he.2,hVz]
      constructor <;> simp
  have hx (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ |uIn| := by
    have hu0 : u < 0 := by linarith [hu.2]
    have huIn0 : uIn < 0 := by linarith
    refine ⟨abs_pos.mpr hu0.ne,?_⟩
    rw [abs_of_neg hu0,abs_of_neg huIn0]
    linarith [ha.1,hu.1]
  refine ⟨hmain,?_,?_⟩
  · intro hsmall u hu V hV i hi
    exact energy_absorption hC.le (hx u hu).1 (hx u hu).2 hV.1 (hV.2.trans ht.2)
      (by linarith : 0 ≤ 2*δ₁) hsmall (hmain u hu V hV i hi).1
  · intro hsmall u hu V hV i hi
    exact energy_absorption hC.le (hx u hu).1 (hx u hu).2 hV.1 (hV.2.trans ht.2)
      (by linarith : 0 ≤ δ₁) hsmall (hmain u hu V hV i hi).2

end CriticalCollapse.ExtOwnerA
