module

public import CriticalCollapse.Proofs.C3Fwd.ActualClassicalSolution
public import CriticalCollapse.Proofs.C3Fwd.NormalReferenceRates

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- P53G-CONV (P52-GAPS L268–273): the actual full classical solution
has all the uniform normal rates. Pointwise uniqueness identifies it
with the normal construction; no second limit is used in the result. -/
theorem p53gConv_classical_normal_rates
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ C U Vstar : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∃ φE lE rE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior a T) (fun p => Real.exp (lE p)) rE φE ∧
      (∀ p ∈ exterior a T, |p.1|/4 ≤ rE p) ∧
      (∀ ε₀ ∈ Ioo 0 (-a), ∀ j ≤ 1,
        let K := exteriorAux a ε₀ T
        TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F.scalar ε) K)
          (iteratedFDerivWithin ℝ j φE K) (𝓝[>] (0:ℝ)) K ∧
        TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (fun p => Real.log (F.lapse ε p)) K)
          (iteratedFDerivWithin ℝ j lE K) (𝓝[>] (0:ℝ)) K ∧
        TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F.radius ε) K)
          (iteratedFDerivWithin ℝ j rE K) (𝓝[>] (0:ℝ)) K) ∧
      (∀ ε : ℝ, 0 < ε → ε < -a → ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        |iteratedDerivWithin j (fun W => F.scalar ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => φE (u,W)) (Icc 0 T) V|+
        |iteratedDerivWithin j (fun W => Real.log (F.lapse ε (u,W))) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => lE (u,W)) (Icc 0 T) V|+
        |iteratedDerivWithin m (fun W => F.radius ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin m (fun W => rE (u,W)) (Icc 0 T) V| ≤ C*ε^χ) ∧
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        iteratedDerivWithin j (fun V => φE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] B.scalar) (u,0) ∧
        iteratedDerivWithin j (fun V => lE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0) ∧
        iteratedDerivWithin m (fun V => rE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[m] B.radius) (u,0)) := by
  obtain ⟨Uc,Vc,hUc,hUc1,hVc,hVc1,hclass⟩ :=
    p53gConv_actual_classical_solution n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨C,Un,Vn,hC,hUn,_hUn1,hVn,_hVn1,hnormal⟩ :=
    p53gConv_actual_normal_limits n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨C,min Uc Un,min Vc Vn,hC,lt_min hUc hUn,(min_le_left _ _).trans hUc1,
    lt_min hVc hVn,(min_le_left _ _).trans hVc1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hsol,hlow,hfirst,hmatch⟩ := hclass a T ha
    (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F
  obtain ⟨φN,lN,rN,_hreg,hconv,hrate,_hmatchN⟩ := hnormal a T ha
    (haU.trans (min_le_right _ _)) hT (hTV.trans (min_le_right _ _)) B F
  have eqSlice (u : ℝ) (hu : u ∈ Ico a 0) :
      EqOn (fun V => φE (u,V)) (fun V => φN (u,V)) (Icc 0 T) ∧
      EqOn (fun V => lE (u,V)) (fun V => lN (u,V)) (Icc 0 T) ∧
      EqOn (fun V => rE (u,V)) (fun V => rN (u,V)) (Icc 0 T) := by
    have he : -u/2 ∈ Ioo 0 (-a) :=
      ⟨by linarith only [hu.2],by linarith only [hu.1,hu.2]⟩
    have hF := hfirst (-u/2) he 0 (by omega)
    have hN := hconv u hu 0 0 (by omega) (by omega)
    have hpoint (V : ℝ) (hV : V ∈ Icc 0 T) : (u,V) ∈ exteriorAux a (-u/2) T :=
      ⟨⟨hu.1,by linarith only [hu.2]⟩,hV⟩
    refine ⟨fun V hV => ?_,fun V hV => ?_,fun V hV => ?_⟩
    · have h1 := (p53gConv_zero_jet_limit hF.1).tendsto_at (hpoint V hV)
      have h2 := hN.1.tendsto_at hV
      simpa only [iteratedDerivWithin_zero] using tendsto_nhds_unique h1 h2
    · have h1 := (p53gConv_zero_jet_limit hF.2.1).tendsto_at (hpoint V hV)
      have h2 := hN.2.1.tendsto_at hV
      simpa only [iteratedDerivWithin_zero] using tendsto_nhds_unique h1 h2
    · have h1 := (p53gConv_zero_jet_limit hF.2.2).tendsto_at (hpoint V hV)
      have h2 := hN.2.2.tendsto_at hV
      simpa only [iteratedDerivWithin_zero] using tendsto_nhds_unique h1 h2
  refine ⟨φE,lE,rE,hsol,hlow,hfirst,?_,hmatch⟩
  intro ε hε hεa u hu V hV j m hj hm
  have huE : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have he := eqSlice u huE
  rw [iteratedDerivWithin_congr (n := j) he.1 hV,
    iteratedDerivWithin_congr (n := j) he.2.1 hV,
    iteratedDerivWithin_congr (n := m) he.2.2 hV]
  exact hrate ε hε hεa u hu V hV j m hj hm

end CriticalCollapse.C3Fwd
