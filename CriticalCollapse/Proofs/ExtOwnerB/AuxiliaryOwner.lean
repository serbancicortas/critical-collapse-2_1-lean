module

public import CriticalCollapse.Proofs.P5a288.Main
public import CriticalCollapse.Proofs.Data223.Main

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region
(source L1985–1988,L2042–2163): existence and all quantitative clauses
from the complete open predecessor conclusions. The auxiliary development
and its radius datum are constructed by the landed characteristic existence
theorem; they are not supplied as extra inputs. All thresholds and constants
precede every background, epsilon, radius datum and development. -/
theorem mainPropositionAuxiliaryExteriorRegion_of_inputs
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
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    (hBootstrapClosure : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      R ⊆ m.domain ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
    (hContinuationArgument : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      R ⊆ m.domain ∧ ContDiffOn ℝ k m.scalar R ∧
      ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧ ContDiffOn ℝ (k+1:ℕ) m.radius R) →
    (hPointwiseDvPhiLow : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hPointwiseDuPhi : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) →
    (hPointwiseDvkPhi : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV {v | (v,V) ∈ m.domain} m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) →
    (hPointwiseDvkLapse : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ (2*Clapse)*|u|^((k:ℝ)*w)) →
    (hPointwiseDvkR : ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) →
    ∃ y : ℝ → ℝ, ∃ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) ∧ y 0 = b.radius (-ε,0) ∧
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 ∧
    (R ⊆ m.domain) ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
    ContDiffOn ℝ k m.scalar R ∧ ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
    ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
    (R ⊆ m.domain ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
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
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ (2*Clapse)*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨C,Up,Vp,hC,hUp,hUp1,hVp,hVp1,hest⟩ :=
    P5a288.auxiliaryExteriorEstimates_of_inputs n k hn hk Λ κ C_H hΛ hκ hCH
      Cw Clow Cdu Ctop (2*Clapse) Cr δ₁ δ₂ K₄ K₃ C₃ M₁ U52 V52 hδ₁ hδ₁₂ hδ₂ smallnessChoice
  obtain ⟨Ud,hUd,_hUd1,hdata⟩ := Data223.dataOnV0Ext_of_smallBackground n k hn hk κ C_H hκ hCH
  refine ⟨C,min Up Ud,Vp,hC,lt_min hUp hUd,(min_le_left _ _).trans hUp1,hVp,hVp1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b
  dsimp only
  intro hClosure hContinuation hLow hDu hTop hLapse hRadius
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  have hab : uIn < -ε := by linarith
  have huIn0 : uIn < 0 := by linarith
  have hT1 : T ≤ 1 := hTV.trans hVp1
  have he (j : ℕ) (hj : j ≤ k) : Data223.backgroundJet S ε b.scalar j =
      ((partialV B)^[j] b.scalar) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1 b.solution.2.2.2.2.1 hj
  have hel (j : ℕ) (hj : j ≤ k) : Data223.backgroundJet S ε (fun p => Real.log (b.lapse p)) j =
      ((partialV B)^[j] (fun p => Real.log (b.lapse p))) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1
      (b.solution.2.2.1.log (fun p hp => (b.solution.2.2.2.2.2.1 p hp).ne')) hj
  have her : Data223.backgroundJet S ε b.radius 1 = partialV B b.radius (-ε,0) := by
    simpa only [Function.iterate_one] using Data223.backgroundJet_eq_partialV
      (j := 1) hab hS b.solution.2.1 b.solution.2.2.2.1 (by omega)
  have hcorner : (-ε) ∈ Icc uIn (-ε) := ⟨hab.le,le_rfl⟩
  obtain ⟨y,m,hm⟩ := hdata uIn (by simpa only [abs_of_neg huIn0] using huIn.trans (min_le_right _ _))
    ε hε hεin T hT hT1 S hS Λ b.lapse b.radius b.scalar b.solution
    (fun u hu => by simpa only [abs_of_neg (by linarith [hu.2] : u < 0)] using b.radiusValue u hu)
    (by simpa only [her,abs_neg,abs_of_pos hε] using b.radiusV (-ε) hcorner)
    (fun j hj hjk => by rw [hel j hjk]; simpa only [abs_neg,abs_of_pos hε] using b.logLapseJets (-ε) hcorner j hj hjk)
    (fun j hj hjk => by rw [he j hjk]; simpa only [abs_neg,abs_of_pos hε] using b.scalarJets (-ε) hcorner j hj hjk)
  have hy := hm.2.2.2.2.1
  have hy0 := hm.2.2.2.2.2.1
  have hy1 := hm.2.2.2.2.2.2.1
  refine ⟨y,m,hy,hy0,hy1,?_⟩
  exact hest uIn ε T S hε hεin (huIn.trans (min_le_left _ _)) hT hTV hS b y hy hy0 hy1 m
    (hClosure y hy hy0 hy1 m) (hContinuation y hy hy0 hy1 m)
    (hLow y hy hy0 hy1 m) (hDu y hy hy0 hy1 m) (hTop y hy hy0 hy1 m)
    (hLapse y hy hy0 hy1 m)
    (hRadius y hy hy0 hy1 m)

end CriticalCollapse.ExtOwnerB
