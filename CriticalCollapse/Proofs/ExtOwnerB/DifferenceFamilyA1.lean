module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyCommon
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyDpre
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA1

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Graph nodes P5IMP-DA1 and difference-improve-a1
(source L2247–2256): all printed raw radius-difference bounds and the
SM51 improvement on the actual auxiliary family. Every PA, scalar,
difference-system and D-PRE predecessor is instantiated internally.
The bootstrap rectangle may be degenerate. -/
theorem p5impDa1_and_differenceImproveA1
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
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      |partialV D Δr (u,V)| ≤ K*ε^χ*V^(3/2:ℝ)*|u|^(w+1)*(|u|^η₄+|u|^w)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ K*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₂)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ (1/2:ℝ)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) := by
  obtain ⟨A,C,Uc,Vc,hA,hC,hUc,hUc1,hVc,hVc1,hcommon⟩ :=
    exteriorAuxiliaryFamily_commonEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ud,Vd,Cd,hUd,hVd,hCd,hUd1,hVd1,hdpre⟩ :=
    exteriorAuxiliaryFamily_dpre n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K,hK,himprove⟩ := p5impDa1_and_differenceImproveA1_of_inputs
    n k κ C_H A C Cd (by linarith) hA.le hC.le (by linarith)
  refine ⟨K,min Uc Ud,min Vc Vd,hK,lt_min hUc hUd,
    (min_le_left _ _).trans hUc1,lt_min hVc hVd,(min_le_left _ _).trans hVc1,?_⟩
  intro a₀ a δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hεin haU hT hTV ha ht
    hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w B F
  dsimp only
  intro hboot
  have hε : 0 < ε := hδ.trans hδε
  have ha₀ : a₀ < -ε := by linarith
  have ha₀0 : a₀ < 0 := by linarith
  have ha1 : |a₀| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUc1)).trans (by norm_num)
  have hT1 : T ≤ 1 := (hTV.trans (min_le_left _ _)).trans hVc1
  let D := exteriorAux a₀ ε T
  let E := exteriorAux a₀ δ T
  have hsε := F.solution ε hε hεin
  have hsδoriginal := F.solution δ hδ (hδε.trans hεin)
  have hsub : D ⊆ E := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsδoriginal hsub hsε.2.1
  have hbδ := hcommon a₀ δ ε T hδ hδε.le hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  have hbε := hcommon a₀ ε ε T hε le_rfl hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  have hpre := hdpre a₀ T (haU.trans (min_le_right _ _)) ha₀0 hT
    (hTV.trans (min_le_right _ _)) B F δ ε hδ hδε hεin a ha t ht χ η₁ η₂
    hη₁₂.le (by linarith)
    (fun u hu V hV j hj => ⟨(hboot u hu V hV j hj).1,(hboot u hu V hV j hj).2.1⟩)
  refine himprove a₀ a ε T t Λ χ η₁ η₂ η₃ η₄ B.domain B.radius B.scalar
    (F.lapse δ) (F.radius δ) (F.scalar δ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    hε ha₀ ha1 hT hT1 ha ht hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w hsδ hsε
    (fun u hu j hj hjk => B.h3 u ⟨hu.1,by linarith [hu.2]⟩ j hj hjk)
    ?_ ?_ ?_ ?_ (exteriorAuxiliaryFamily_differenceSystem B F hδ hδε hεin hT) hboot hpre
  · intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hbδ.1 (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,
      fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  · intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hbε.1 (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,
      fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  · exact fun u hu V hV i hi => (hbδ.2 (u,V) ⟨hu,hV⟩ i (by omega)).1
  · exact fun u hu V hV i hi => (hbε.2 (u,V) ⟨hu,hV⟩ i (by omega)).1

end CriticalCollapse.ExtOwnerB
