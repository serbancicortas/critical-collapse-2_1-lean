module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA4Coefficients
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyCommon
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyDpre
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyEndpoint
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyLogRadius

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P5IMP-DA4
(main-2026-12-04.tex L2218–2228; P51-P52-IMPROVE L186–194):
the actual auxiliary family satisfies the full raw A4 improvement and
its half-bound under complete SM51 on every bootstrap subrectangle.
All source predecessors, including the four-clause DPRE, original-domain
PA, logarithmic coefficients, edge flux and finite induction, are
instantiated internally. No predecessor remains open. -/
theorem p5impDa4_actualFamily
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ K U Vstar : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a₀ δ ε T χ η₁ η₂ η₃ η₄ : ℝ,
    0 < δ → δ < ε → ε < -a₀ → |a₀| ≤ U → 0 < T → T ≤ Vstar →
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    ∀ B : ExteriorBackground k n Λ κ C_H a₀,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a₀ ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    ∀ a ∈ Icc a₀ (-ε), ∀ t ∈ Icc 0 T,
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a₀ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      outgoingDifferenceEnergy D Φ ε i u V ≤ K*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) := by
  obtain ⟨A,C,Up,Vp,hA,_hC,hUp,hUp1,hVp,hVp1,hcommon⟩ :=
    ExtOwnerB.exteriorAuxiliaryFamily_commonEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨L,Ul,Vl,hL,hUl,hUl1,hVl,hVl1,hlogs⟩ :=
    exteriorAuxiliaryFamily_commonLogRadiusBounds n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ud,Vd,C_D,hUd,hVd,hCD,hUd1,hVd1,hdpre⟩ :=
    ExtOwnerB.exteriorAuxiliaryFamily_dpre n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Caux,Uc,Vc,haux,hUc,hUc1,hVc,hVc1,hendpoint⟩ :=
    ExtOwnerB.exteriorAuxiliaryFamily_endpointClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K,Ue,hK,hUe,_hUe1,hA4⟩ := ExtOwnerB.difference_a4_of_coefficient_bounds
    n k hn Λ κ C_H A L C_D Caux hκ hA.le hL.le (by linarith) haux.le
  let U := min Up (min Ul (min Ud (min Uc Ue)))
  let Vstar := min Vp (min Vl (min Vd Vc))
  have hU : 0 < U := lt_min hUp (lt_min hUl (lt_min hUd (lt_min hUc hUe)))
  have hV : 0 < Vstar := lt_min hVp (lt_min hVl (lt_min hVd hVc))
  refine ⟨K,U,Vstar,hK,hU,(min_le_left _ _).trans hUp1,hV,(min_le_left _ _).trans hVp1,?_⟩
  intro a₀ δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin haU hT hTV hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F
  dsimp only
  intro a ha t ht hboot
  have haP : |a₀| ≤ Up := haU.trans (min_le_left _ _)
  have haL : |a₀| ≤ Ul := haU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haD : |a₀| ≤ Ud := haU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haC : |a₀| ≤ Uc := haU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have haE : |a₀| ≤ Ue := haU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hTP : T ≤ Vp := hTV.trans (min_le_left _ _)
  have hTL : T ≤ Vl := hTV.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTD : T ≤ Vd := hTV.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTC : T ≤ Vc := hTV.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε : 0 < ε := hδ.trans hδε
  have ha₀ : a₀ < -ε := by linarith
  have ha00 : a₀ < 0 := by linarith
  have hpδ := (hcommon a₀ δ ε T hδ hδε.le hεin haP hT hTP B F).1
  have hpε := (hcommon a₀ ε ε T hε le_rfl hεin haP hT hTP B F).1
  have hlog := (hlogs a₀ δ ε T hδ hδε hεin haL hT hTL B F).2
  have hsys := ExtOwnerB.exteriorAuxiliaryFamily_differenceSystem B F hδ hδε hεin hT
  have hcl := hendpoint a₀ δ T hδ (hδε.trans hεin) haC hT hTC B F
  have hpre := hdpre a₀ T haD ha00 hT hTD B F δ ε hδ hδε hεin a ha t ht χ η₁ η₂
    hη₁₂.le (by linarith)
  have hpδ' : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV (exteriorAux a₀ ε T) (F.radius δ) (u,V)-(κ/2)*|u|^(Elem.b0c n^2+1+1)| ≤
          A*|u|^(Elem.b0c n^2+1+1)*|u|^(2-Elem.b0alpha n) ∧
      |F.radius δ (u,V)+u/2| ≤ A*|u|^(Elem.b0c n^2+1+1) ∧
      |u|/4 ≤ F.radius δ (u,V) ∧ F.radius δ (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV (exteriorAux a₀ ε T))^[i+1] (F.radius δ)) (u,V)| ≤ A*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1) ∧
        |((partialV (exteriorAux a₀ ε T))^[i] (F.radius δ)) (u,V)-((partialV B.domain)^[i] B.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1)) ∧
      (A⁻¹*|u|^(Elem.b0c n^2+1-1) ≤ F.lapse δ (u,V) ∧ F.lapse δ (u,V) ≤ A*|u|^(Elem.b0c n^2+1-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → |((partialV (exteriorAux a₀ ε T))^[j] (fun p => Real.log (F.lapse δ p))) (u,V)| ≤ A*|u|^((j:ℝ)*(Elem.b0c n^2+1))) ∧
      |partialU (exteriorAux a₀ ε T) (F.radius δ) (u,V)+1/2| ≤ A*|u|^(Elem.b0c n^2+1) ∧
      (∀ i ≤ k-1,
        |partialU (exteriorAux a₀ ε T) ((partialV (exteriorAux a₀ ε T))^[i] (F.radius δ)) (u,V)-partialU B.domain ((partialV B.domain)^[i] B.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1))) := by
    intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hpδ (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  have hpε' : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV (exteriorAux a₀ ε T) (F.radius ε) (u,V)-(κ/2)*|u|^(Elem.b0c n^2+1+1)| ≤
          A*|u|^(Elem.b0c n^2+1+1)*|u|^(2-Elem.b0alpha n) ∧
      |F.radius ε (u,V)+u/2| ≤ A*|u|^(Elem.b0c n^2+1+1) ∧
      |u|/4 ≤ F.radius ε (u,V) ∧ F.radius ε (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV (exteriorAux a₀ ε T))^[i+1] (F.radius ε)) (u,V)| ≤ A*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1) ∧
        |((partialV (exteriorAux a₀ ε T))^[i] (F.radius ε)) (u,V)-((partialV B.domain)^[i] B.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1)) ∧
      (A⁻¹*|u|^(Elem.b0c n^2+1-1) ≤ F.lapse ε (u,V) ∧ F.lapse ε (u,V) ≤ A*|u|^(Elem.b0c n^2+1-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → |((partialV (exteriorAux a₀ ε T))^[j] (fun p => Real.log (F.lapse ε p))) (u,V)| ≤ A*|u|^((j:ℝ)*(Elem.b0c n^2+1))) ∧
      |partialU (exteriorAux a₀ ε T) (F.radius ε) (u,V)+1/2| ≤ A*|u|^(Elem.b0c n^2+1) ∧
      (∀ i ≤ k-1,
        |partialU (exteriorAux a₀ ε T) ((partialV (exteriorAux a₀ ε T))^[i] (F.radius ε)) (u,V)-partialU B.domain ((partialV B.domain)^[i] B.radius) (u,0)| ≤ A*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1))) := by
    intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hpε (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  have hh := hA4 a₀ a δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hε ha₀ haE hT (hTP.trans hVp1) ha ht
    hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B
    (F.lapse δ) (F.radius δ) (F.scalar δ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    (F.solution δ hδ (hδε.trans hεin)) (F.solution ε hε hεin) hpδ' hpε'
    (fun u hu V hV => ⟨(hlog (u,V) ⟨hu,hV⟩).2,(hlog (u,V) ⟨hu,hV⟩).1⟩) hsys hcl
    (fun u hu V hV i hi => hboot u hu V hV i (by omega))
    (hpre (fun u hu V hV i hi => (hboot u hu V hV i (by omega)).1 |> fun h =>
      ⟨h,(hboot u hu V hV i (by omega)).2.1⟩))
  exact ⟨fun u hu V hV i hi => hh.1 u hu V hV i (by omega),
    fun hSM u hu V hV i hi => hh.2 hSM u hu V hV i (by omega)⟩

end CriticalCollapse.ExtOwnerC
