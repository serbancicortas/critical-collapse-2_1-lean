module

public import CriticalCollapse.Proofs.ExtOwnerB.Exports
public import CriticalCollapse.Proofs.ExtOwnerB.StrongWeights
public import CriticalCollapse.Proofs.ExtOwnerA.DuExport
public import CriticalCollapse.Proofs.ExtOwnerA.TopExport

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph nodes P52G-TL, P52G-TR and the pointwise-dvk-lapse/r steps
(P52-GAPS sections 2.3–2.4; source L2131–2161): derive all scalar
predecessors, TL and TR from the complete auxiliary bootstrap closure.
PA is instantiated with the landed provider. Only the full closure remains
an open predecessor; its endpoint clauses are retained but not consumed.
Every coefficient precedes both bootstrap exponents and all backgrounds. -/
theorem auxiliary_pointwise_of_bootstrap (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H Cw : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ Clow Cdu Ctop Clapse Cr U : ℝ,
      0 < Clow ∧ 0 < Cdu ∧ 0 < Ctop ∧ 0 < Clapse ∧ 0 < Cr ∧
      0 < U ∧ U ≤ 1/2 ∧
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
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc uIn (-ε)) m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤
          Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ Clapse*|u|^((k:ℝ)*w) ∧
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ Clapse*(ε^((k:ℝ)*w)+|u|^((k:ℝ)*w)) ∧
      Clapse*(ε^((k:ℝ)*w)+|u|^((k:ℝ)*w)) ≤ (2*Clapse)*|u|^((k:ℝ)*w) ∧
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ (2*Clapse)*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨A,U,hA,hU,hU1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Clow,hClow,hlow⟩ := ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow
    n k C_H 1 (by linarith) (by norm_num)
  obtain ⟨Cdu,hCdu,hdu⟩ := ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_pointwiseDuPhi
    n k C_H A 1 (by linarith) hA.le (by norm_num)
  obtain ⟨Ctop,hCtop,htop⟩ := ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_pointwiseDvkPhi_of_inputs
    n k C_H A Clow Cdu (by linarith) hA.le hClow.le hCdu.le
  obtain ⟨Clapse,hClapse,hlapse⟩ := p52gTl_of_inputs n k Λ κ C_H A Clow Cdu Ctop
    (by linarith) hClow.le hCdu.le hCtop.le
  obtain ⟨Cr,hCr,hradius⟩ := p52gTr_of_inputs n k Λ κ C_H A Clow Ctop Clapse
    (by linarith) hClow.le hCtop.le
  refine ⟨Clow,Cdu,Ctop,Clapse,Cr,U,hClow,hCdu,hCtop,hClapse,hCr,hU,hU1,?_⟩
  intro uIn ε T S δ₁ δ₂ hε hεin huIn hT hT1 hS hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m
  dsimp only
  intro hClosure
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let R := Icc uIn (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  have hab : uIn < -ε := by linarith
  have hfull : R ⊆ m.domain := hClosure.1
  have hD : m.domain = R := subset_antisymm m.sub hfull
  have huIn1 : |uIn| ≤ 1 := (huIn.trans hU1).trans (by norm_num)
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
  have hA4 : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar)
        (-ε) i (u,V) ≤ 1*V^2*|u|^(2*((i:ℝ)+1)*w) := by
    intro u hu V hV i hi
    simpa only [one_mul] using (hClosure.2.1 u hu V hV i hi).2.2.2
  have hLow := hlow Λ uIn ε T S b.lapse b.radius b.scalar y hε hεin huIn1 hT hT1 hS
    b.solution b.scalarJets hy hy0 hy1 m hfull hA4
  have h4 : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] b.scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1) := by
    intro u hu j hj
    rw [← Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) b.solution.2.1
      (b.solution.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega)))
      (show (u,0) ∈ B from ⟨hu,by constructor <;> linarith⟩)]
    exact b.scalarMixedJets u hu j (by omega)
  have h2 : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤ A*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] b.radius) (u,0)| ≤
          A*V*|u|^(((i:ℝ)+1)*w+1)) := fun u hu V hV =>
    ⟨(hp u hu V hV).2.2.1,(hp u hu V hV).2.2.2.1,(hp u hu V hV).2.2.2.2.1⟩
  have h4r : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |partialU m.domain m.radius (u,V)+1/2| ≤ A*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
          partialU B ((partialV B)^[i] b.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*w)) := fun u hu V hV =>
    ⟨(hp u hu V hV).2.2.2.2.2.2.2.1,(hp u hu V hV).2.2.2.2.2.2.2.2⟩
  have hDu := hdu Λ uIn ε T S b.lapse b.radius b.scalar y hε hεin huIn1 hT hT1 hS
    b.solution b.scalarJets h4 (fun u hu j hj => b.radiusMixedJets u hu j (by omega))
    hy hy0 hy1 m hfull h2 h4r hA4
  have heφ (j : ℕ) (hj : j ≤ k) : Data223.backgroundJet S ε b.scalar j =
      ((partialV B)^[j] b.scalar) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1 b.solution.2.2.2.2.1 hj
  have heℓ (j : ℕ) (hj : j ≤ k) : Data223.backgroundJet S ε (fun p => Real.log (b.lapse p)) j =
      ((partialV B)^[j] (fun p => Real.log (b.lapse p))) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1
      (b.solution.2.2.1.log (fun p hp => (b.solution.2.2.2.2.2.1 p hp).ne')) hj
  have ht := (Bt233.development_traces b.solution hS hy0 m).2
  have hφedge : ∀ V ∈ Icc 0 T, m.scalar (-ε,V) =
      Ode.taylorPoly k (fun j => ((partialV B)^[j] b.scalar) (-ε,0)) V := by
    intro V hV
    rw [(ht V hV).1]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    rw [heφ j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
  have hℓedge : ∀ V ∈ Icc 0 T, Real.log (m.lapse (-ε,V)) =
      Ode.taylorPoly k (fun j => ((partialV B)^[j] (fun p => Real.log (b.lapse p))) (-ε,0)) V := by
    intro V hV
    rw [(ht V hV).2.1]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    rw [heℓ j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
  have hs : IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar := by
    rw [← hD]; exact m.solution
  have hTop := htop uIn ε T Λ B b.radius b.scalar m.lapse m.radius m.scalar
    hε hab huIn1 hT hT1 hs b.scalarJets h4
    (fun u hu j hj => b.radiusMixedJets u hu j (by omega)) hφedge
    (by simpa only [hD] using h2) (by simpa only [hD] using h4r)
    (by simpa only [hD] using hLow) (by simpa only [hD] using hDu)
  have hPA := hp
  rw [hD] at hPA
  have hLapse := hlapse uIn ε T B b.lapse b.radius b.scalar m.lapse m.radius m.scalar
    hε hab huIn1 hT hT1 hs b.scalarJets h4 b.logLapseJets hℓedge hPA
    (by simpa only [hD] using hLow) (by simpa only [hD] using hDu) hTop
  have hRadius := hradius uIn ε T B b.radius b.scalar m.lapse m.radius m.scalar
    hε hab huIn1 hT hT1 hs b.scalarJets hPA
    (by simpa only [hD] using hLow) hTop hLapse
  refine ⟨hLow,hDu,?_,?_,?_⟩
  · simpa only [hD] using hTop
  · intro u hu V hV
    rw [hD]
    exact ⟨hLapse u hu V hV,
      mainPropositionAuxiliaryExteriorRegion_pointwiseDvkLapse_of_inputs n k Clapse hClapse.le hε hLapse u hu V hV⟩
  · simpa only [hD] using hRadius

end CriticalCollapse.ExtOwnerB
