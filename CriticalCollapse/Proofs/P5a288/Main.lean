module

public import CriticalCollapse.Proofs.P5a288.Characteristic
public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region
(source L1985–1988,L2042–2163): conditional estimate assembly for a supplied development. All open
predecessor conclusions are explicit hypotheses; the preliminary estimates
are obtained from the landed provider. Constants and both smallness
thresholds precede every endpoint, background, epsilon and development.
The conclusion states the source clauses directly, including all four
bootstrap bounds, their endpoint versions, P1–P4 and F, and all five
pointwise families. -/
theorem auxiliaryExteriorEstimates_of_inputs
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (Cw Clow Cdu Ctop Clapse Cr δ₁ δ₂ K₄ K₃ C₃ M₁ U52 V52 : ℝ)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1)
    (smallnessChoice : 0 < U52 ∧ 0 < V52 ∧
      ∀ x V : ℝ, 0 < x → x ≤ U52 → 0 < V → V ≤ V52 →
        K₄*V*x^(2*δ₁) ≤ 1/2 ∧ K₃*V*x^δ₁ ≤ 1/2 ∧
        C₃*x^(Elem.b0c n^2+1-δ₂) ≤ 1/2 ∧ M₁*x^(δ₂-δ₁) ≤ 1/2) :
    ∃ C_PA U Vstar : ℝ, 0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ uIn ε T S : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    ∀ (_bootstrapClosure : R ⊆ m.domain ∧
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
          Cw*V*|u|^(((i:ℝ)+2)*w-1))),
    ∀ (_continuationArgument : R ⊆ m.domain ∧ ContDiffOn ℝ k m.scalar R ∧
      ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧ ContDiffOn ℝ (k+1:ℕ) m.radius R),
    ∀ (_pointwiseDvPhiLow : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)),
    ∀ (_pointwiseDuPhi : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)),
    ∀ (_pointwiseDvkPhi : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV {v | (v,V) ∈ m.domain} m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)),
    ∀ (_pointwiseDvkLapse : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ Clapse*|u|^((k:ℝ)*w)),
    ∀ (_pointwiseDvkR : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)),
    (R ⊆ m.domain) ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
    ContDiffOn ℝ k m.scalar R ∧ ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
    ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
    (R ⊆ m.domain ∧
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
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
        |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤
          C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
        |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤
            C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
          |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] b.radius) (u,0)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧
          m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤
            C_PA*|u|^((j:ℝ)*w)) ∧
        |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
            partialU B ((partialV B)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) ∧
        (∀ i ≤ k-1,
          |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
            (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
              C_PA*V*|u|^(((i:ℝ)+1)*w+δ₁-1))) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV {v | (v,V) ∈ m.domain} m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ Clapse*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨C,U_PA,hC,hUPA,hUPA1,hpre⟩ :=
    Fb241.mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates
      n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,min U_PA U52,min 1 V52,hC,lt_min hUPA smallnessChoice.1,
    (min_le_left _ _).trans hUPA1,lt_min zero_lt_one smallnessChoice.2.1,min_le_left _ _,?_⟩
  intro uIn ε T S hε hεin huIn hT hTstar hS b y hy hy0 hy1 m
  dsimp only
  intro bootstrapClosure continuationArgument pointwiseDvPhiLow pointwiseDuPhi
    pointwiseDvkPhi pointwiseDvkLapse pointwiseDvkR
  have hab : uIn < -ε := by linarith
  have hT1 : T ≤ 1 := hTstar.trans (min_le_left _ _)
  have hQ := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hp := hpre uIn ε hε hεin (huIn.trans (min_le_left _ _)) T S hT hT1 hS
    b.lapse b.radius b.scalar b.solution b.scalarJets b.scalarMixedJets b.radiusValue
    b.radiusU b.radiusV (fun u hu j hj => b.radiusJets u hu j (by omega))
    (fun u hu j hj => b.radiusMixedJets u hu j (by omega))
    (by simpa only [add_sub_cancel_right] using b.lapseValue) (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ uIn ⟨le_rfl,hab.le⟩ T ⟨hT.le,le_rfl⟩
    (fun u hu V hV => bootstrapClosure.1 ⟨hu,hV⟩)
    (fun u hu V hV i hi => (bootstrapClosure.2.1 u hu V hV i hi).1)
    (fun u hu V hV i hi => (bootstrapClosure.2.1 u hu V hV i hi).2.1)
  exact ⟨continuationArgument.1,
    Model2.isDoubleNullSolution_mono m.solution continuationArgument.1 hQ,
    continuationArgument.2.1,continuationArgument.2.2.1,continuationArgument.2.2.2,
    bootstrapClosure,hp,pointwiseDvPhiLow,pointwiseDuPhi,pointwiseDvkPhi,pointwiseDvkLapse,pointwiseDvkR⟩

end CriticalCollapse.P5a288
