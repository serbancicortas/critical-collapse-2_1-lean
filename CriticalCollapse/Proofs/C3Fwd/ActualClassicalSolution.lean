module

public import CriticalCollapse.Proofs.C3Fwd.ActualClassicalWave
public import CriticalCollapse.Proofs.C3Fwd.SolutionFirstLimit
public import CriticalCollapse.Proofs.C3Fwd.ExteriorLimitGlue

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, classical solution and matching clauses
(P52-GAPS L268–273): one actual-family limit is a frozen classical Ck
double-null solution on the FULL exterior, with radius C(k+1), squared
lapse exp(l_E), r_E>=|u|/4 and all incoming normal jets. Values and first
joint jets converge uniformly on every closed compact rectangle.
The higher joint-jet Cauchy/convergence clauses remain separate. -/
theorem p53gConv_actual_classical_solution
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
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
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        iteratedDerivWithin j (fun V => φE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] B.scalar) (u,0) ∧
        iteratedDerivWithin j (fun V => lE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0) ∧
        iteratedDerivWithin m (fun V => rE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[m] B.radius) (u,0)) := by
  obtain ⟨Uc,Vc,hUc,hUc1,hVc,hVc1,hclass⟩ :=
    p53gConv_actual_classical_wave_limits n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨M,Uh,Vh,_hM,hUh,_hUh1,hVh,_hVh1,hhigh⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_highBounds n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨min Uc Uh,min Vc Vh,lt_min hUc hUh,(min_le_left _ _).trans hUc1,
    lt_min hVc hVh,(min_le_left _ _).trans hVc1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hK,hmatch⟩ :=
    hclass a T ha (haU.trans (min_le_left _ _)) hT
      (hTV.trans (min_le_left _ _)) B F
  have hsolK (ε₀ : ℝ) (hε₀ : ε₀ ∈ Ioo 0 (-a)) :
      IsDoubleNullSolution k Λ (exteriorAux a ε₀ T) (fun p => Real.exp (lE p)) rE φE := by
    have hab : a < -ε₀ := by linarith only [hε₀.2]
    let K := exteriorAux a ε₀ T
    have hKU : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
    obtain ⟨hφ,hl,hr,hfirst,_hwave,_hlo⟩ := hK ε₀ hε₀
    have hsub (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) : K ⊆ exteriorAux a ε T :=
      prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl
    have hsol (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :
        IsDoubleNullSolution k Λ K (F.lapse ε) (F.radius ε) (F.scalar ε) :=
      Model2.isDoubleNullSolution_mono
        (F.solution ε hε.1 (hε.2.trans hε₀.2)) (hsub ε hε) hKU
    have hlow (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) (p : ℝ × ℝ) (hp : p ∈ K) :
        ε₀/4 ≤ F.radius ε p := by
      have hh := (hhigh a ε ε₀ T hε.1 hε.2.le hε₀.2
        (haU.trans (min_le_right _ _)) hT (hTV.trans (min_le_right _ _)) B F p hp).1
      have hεx : ε₀ ≤ |p.1| := by
        rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε₀.1))]
        linarith only [hp.1.2]
      linarith only [hh,hεx]
    exact (p53gConv_solution_of_first_jet_limits hk hab hT hε₀.1
      (div_pos hε₀.1 (by norm_num) : 0 < ε₀/4) hsol hl hr hφ
      (fun j hj => (hfirst j hj).2.1)
      (fun j hj => (hfirst j hj).2.2)
      (fun j hj => (hfirst j hj).1) hlow).1
  refine ⟨φE,lE,rE,p53gConv_solution_on_exterior hk hT hsolK,?_,?_,hmatch⟩
  · intro p hp
    have hε : -p.1/2 ∈ Ioo 0 (-a) :=
      ⟨by linarith only [hp.1.2],by linarith only [hp.1.1,hp.1.2]⟩
    exact (hK (-p.1/2) hε).2.2.2.2.2 p
      ⟨⟨hp.1.1,by linarith only [hp.1.2]⟩,hp.2⟩
  · intro ε₀ hε₀ j hj
    exact (hK ε₀ hε₀).2.2.2.1 j hj

end CriticalCollapse.C3Fwd
