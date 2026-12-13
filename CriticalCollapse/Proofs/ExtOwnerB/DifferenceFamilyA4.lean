module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyCommon
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyDpre
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA4Coefficients
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyLogRadius
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyEndpoint

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Graph nodes P5IMP-DA4
(source L2218–2228): the full raw energy estimate and SM51 half bound
for the actual auxiliary family. All auxiliary coefficients, the complete
difference system, endpoint closure and four-clause D-PRE export are
instantiated internally. Every closed bootstrap rectangle is allowed. -/
theorem p5impDa4
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ K U Vstar : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a₀ a δ ε T t χ η₁ η₂ η₃ η₄ : ℝ,
    0 < δ → δ < ε → ε < -a₀ → |a₀| ≤ U → 0 < T → T ≤ Vstar →
    a ∈ Icc a₀ (-ε) → t ∈ Icc 0 T →
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    ∀ B : ExteriorBackground k n Λ κ C_H a₀,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a₀ ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let Δr := fun p => F.radius δ p-F.radius ε p
    let Δℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Δℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
        K*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
        (1/2:ℝ)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) := by
  obtain ⟨A,C,Uc,Vc,hA,_hC,hUc,hUc1,hVc,hVc1,hcommon⟩ :=
    exteriorAuxiliaryFamily_commonEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ud,Vd,Cd,hUd,hVd,hCd,_hUd1,_hVd1,hdpre⟩ :=
    exteriorAuxiliaryFamily_dpre n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨L,Ul,Vl,hL,hUl,_hUl1,hVl,_hVl1,hlog⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_commonLogRadiusBounds n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Caux,Uaux,Vaux,haux,hUaux,_hUaux1,hVaux,_hVaux1,hendpoint⟩ :=
    exteriorAuxiliaryFamily_endpointClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K,Ue,hK,hUe,_hUe1,himprove⟩ := difference_a4_of_coefficient_bounds
    n k hn Λ κ C_H A L Cd Caux hκ hA.le hL.le (by linarith) haux.le
  let U := min Uc (min Ud (min Ul (min Ue Uaux)))
  let Vstar := min Vc (min Vd (min Vl Vaux))
  refine ⟨K,U,Vstar,hK,lt_min hUc (lt_min hUd (lt_min hUl (lt_min hUe hUaux))),(min_le_left _ _).trans hUc1,
    lt_min hVc (lt_min hVd (lt_min hVl hVaux)),(min_le_left _ _).trans hVc1,?_⟩
  intro a₀ a δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hεin haU hT hTV ha ht
    hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w B F
  dsimp only
  intro hboot
  have hLimits : |a₀| ≤ Uc ∧ |a₀| ≤ Ud ∧ |a₀| ≤ Ul ∧ |a₀| ≤ Ue ∧ |a₀| ≤ Uaux := by
    simpa only [U,le_min_iff] using haU
  obtain ⟨haUc,haUd,haUl,haUe,haUaux⟩ := hLimits
  have hLimitsT : T ≤ Vc ∧ T ≤ Vd ∧ T ≤ Vl ∧ T ≤ Vaux := by
    simpa only [Vstar,le_min_iff] using hTV
  obtain ⟨hTVc,hTVd,hTVl,hTVaux⟩ := hLimitsT
  have hε : 0 < ε := hδ.trans hδε
  have ha₀ : a₀ < -ε := by linarith
  have ha₀0 : a₀ < 0 := by linarith
  have hT1 : T ≤ 1 := hTVc.trans hVc1
  let D := exteriorAux a₀ ε T
  let E := exteriorAux a₀ δ T
  have hsε := F.solution ε hε hεin
  have hsδoriginal := F.solution δ hδ (hδε.trans hεin)
  have hsub : D ⊆ E := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsδoriginal hsub hsε.2.1
  have hbδ := hcommon a₀ δ ε T hδ hδε.le hεin haUc hT hTVc B F
  have hbε := hcommon a₀ ε ε T hε le_rfl hεin haUc hT hTVc B F
  have hpre := hdpre a₀ T haUd ha₀0 hT hTVd B F δ ε hδ hδε hεin a ha t ht χ η₁ η₂
    hη₁₂.le (by linarith)
    (fun u hu V hV j hj => ⟨(hboot u hu V hV j hj).1,(hboot u hu V hV j hj).2.1⟩)
  have hlr := hlog a₀ δ ε T hδ hδε hεin haUl hT hTVl B F
  refine himprove a₀ a δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hε ha₀ haUe hT hT1 ha ht
    hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w B
    (F.lapse δ) (F.radius δ) (F.scalar δ) (F.lapse ε) (F.radius ε) (F.scalar ε) hsδoriginal hsε ?_ ?_ ?_
    (exteriorAuxiliaryFamily_differenceSystem B F hδ hδε hεin hT)
    (hendpoint a₀ δ T hδ (hδε.trans hεin) haUaux hT hTVaux B F)
    hboot hpre
  · intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hbδ.1 (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,
      fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  · intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hbε.1 (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,
      fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  · intro u hu V hV
    exact ⟨(hlr.2 (u,V) ⟨hu,hV⟩).2,(hlr.2 (u,V) ⟨hu,hV⟩).1⟩

end CriticalCollapse.ExtOwnerB
