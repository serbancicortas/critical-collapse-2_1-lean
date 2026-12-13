module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyCommon
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyDpre
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA2
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyEndpoint

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Graph nodes P5IMP-DA2 and difference-improve-a2
(source L2239–2245): the printed raw lapse-difference bound and SM51
half bound for the actual auxiliary family. All PA/scalar bounds, both
W instances and the complete D-PRE conclusion are proved internally.
The coefficient may depend on the fixed positive exponent η₄. -/
theorem p5impDa2_and_differenceImproveA2
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (η₄ : ℝ) (hη₄ : 0 < η₄) :
    ∃ K U Vstar : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a₀ a δ ε T t χ η₁ η₂ η₃ : ℝ,
    0 < δ → δ < ε → ε < -a₀ → |a₀| ≤ U → 0 < T → T ≤ Vstar →
    a ∈ Icc a₀ (-ε) → t ∈ Icc 0 T →
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    ∀ B : ExteriorBackground k n Λ κ C_H a₀,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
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
      |((partialV D)^[i] Δℓ) (u,V)| ≤
        K*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*|u|^(((i:ℝ)+1)*w)+
          ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δℓ) (u,V)| ≤ (1/2:ℝ)*ε^χ*V*|u|^((i:ℝ)*w+η₂)) := by
  obtain ⟨A,C,Uc,Vc,hA,hC,hUc,hUc1,hVc,hVc1,hcommon⟩ :=
    exteriorAuxiliaryFamily_commonEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ap,Ctop,Lt,Rt,Ut,Vt,_hAp,hCtop,_hLt,_hRt,hUt,_hUt1,hVt,_hVt1,htop⟩ :=
    exteriorAuxiliaryFamily_bounds n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ud,Vd,Cd,hUd,hVd,hCd,_hUd1,_hVd1,hdpre⟩ :=
    exteriorAuxiliaryFamily_dpre n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Caux,Uaux,Vaux,haux,hUaux,_hUaux1,hVaux,_hVaux1,hendpoint⟩ :=
    exteriorAuxiliaryFamily_endpointClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K,hK,himprove⟩ := p5impDa2_and_differenceImproveA2_of_inputs
    n k Λ κ C_H A C C Ctop Cd Caux Caux η₄
    (by linarith) hC.le hC.le hCtop.le (by linarith) haux.le hη₄
  let U := min Uc (min Ud (min Ut Uaux))
  let Vstar := min Vc (min Vd (min Vt Vaux))
  refine ⟨K,U,Vstar,hK,lt_min hUc (lt_min hUd (lt_min hUt hUaux)),(min_le_left _ _).trans hUc1,
    lt_min hVc (lt_min hVd (lt_min hVt hVaux)),(min_le_left _ _).trans hVc1,?_⟩
  intro a₀ a δ ε T t χ η₁ η₂ η₃ hδ hδε hεin haU hT hTV ha ht
    hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w B F
  dsimp only
  intro hboot
  have hLimits : |a₀| ≤ Uc ∧ |a₀| ≤ Ud ∧ |a₀| ≤ Ut ∧ |a₀| ≤ Uaux := by
    simpa only [U,le_min_iff] using haU
  obtain ⟨haUc,haUd,haUt,haUaux⟩ := hLimits
  have hLimitsT : T ≤ Vc ∧ T ≤ Vd ∧ T ≤ Vt ∧ T ≤ Vaux := by
    simpa only [Vstar,le_min_iff] using hTV
  obtain ⟨hTVc,hTVd,hTVt,hTVaux⟩ := hLimitsT
  have hε : 0 < ε := hδ.trans hδε
  have ha₀ : a₀ < -ε := by linarith
  have ha₀0 : a₀ < 0 := by linarith
  have ha1 : |a₀| ≤ 1 := (haUc.trans hUc1).trans (by norm_num)
  have hT1 : T ≤ 1 := hTVc.trans hVc1
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let E := Icc a₀ (-δ) ×ˢ Icc 0 T
  have hsε := F.solution ε hε hεin
  have hsδoriginal := F.solution δ hδ (hδε.trans hεin)
  have hsub : D ⊆ E := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsδoriginal hsub hsε.2.1
  have hbδ := hcommon a₀ δ ε T hδ hδε.le hεin haUc hT hTVc B F
  have hbε := hcommon a₀ ε ε T hε le_rfl hεin haUc hT hTVc B F
  have hpre := hdpre a₀ T haUd ha₀0 hT hTVd B F δ ε hδ hδε hεin a ha t ht χ η₁ η₂
    hη₁₂.le (by linarith)
    (fun u hu V hV j hj => ⟨(hboot u hu V hV j hj).1,(hboot u hu V hV j hj).2.1⟩)
  have hcδ := hendpoint a₀ δ T hδ (hδε.trans hεin) haUaux hT hTVaux B F
  have hcε := hendpoint a₀ ε T hε hεin haUaux hT hTVaux B F
  have hlogδ := hsδoriginal.2.2.1.log (fun p hp => (hsδoriginal.2.2.2.2.2.1 p hp).ne')
  have hn (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f E) (hj : j ≤ N)
      (p : ℝ × ℝ) (hp : p ∈ D) := normal_subset hsub hsε.2.1 hsδoriginal.2.1 j
        (hf.of_le (by exact_mod_cast hj)) hp
  refine himprove a₀ a ε T t χ η₁ η₂ η₃ B.domain B.lapse B.radius B.scalar
    (F.lapse δ) (F.radius δ) (F.scalar δ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    hε ha₀ ha1 hT hT1 ha ht hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w hsδ hsε
    (fun u hu j hj hjk => B.h3 u ⟨hu.1,by linarith [hu.2]⟩ j hj hjk)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hboot hpre
  · intro u hu j hj
    have huB : u ∈ Ico a₀ 0 := ⟨hu.1,by linarith [hu.2]⟩
    by_cases hj0 : j=0
    · subst j
      simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one]
        using (B.h2 u huB).2
    · rw [← mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a₀ 0) j
        (B.solution.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega))) huB B.cone]
      exact B.h4 u huB j (by omega) (by omega)
  · intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hbδ.1 (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,
      fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  · intro u hu V hV
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hbε.1 (u,V) ⟨hu,hV⟩
    exact ⟨h1,h2,h3,h4,fun i hi => h5 i (by omega),h6,
      fun j hj hjk => h7 j hj (by omega),h8,fun i hi => h9 i (by omega)⟩
  · exact fun u hu V hV i hi => (hbε.2 (u,V) ⟨hu,hV⟩ i (by omega)).1
  · exact fun u hu V hV i hi => (hbδ.2 (u,V) ⟨hu,hV⟩ i (by omega)).2
  · exact fun u hu V hV => (htop a₀ ε T hε hεin haUt hT hTVt B F).2.2.1 (u,V) ⟨hu,hV⟩
  · intro u hu V hV i hi
    have hp : (u,V) ∈ D := ⟨hu,hV⟩
    rw [hn k i _ hlogδ (by omega) (u,V) hp,
      hn (k+1) (i+1) _ hsδoriginal.2.2.2.1 (by omega) (u,V) hp]
    exact ⟨(hcδ.2 u (hsub hp).1 V hV i hi).2.1,(hcδ.2 u (hsub hp).1 V hV i hi).1⟩
  · exact fun u hu V hV i hi => ⟨(hcε.2 u hu V hV i hi).2.1,(hcε.2 u hu V hV i hi).1⟩

end CriticalCollapse.ExtOwnerB
