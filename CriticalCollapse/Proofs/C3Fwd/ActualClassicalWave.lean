module

public import CriticalCollapse.Proofs.C3Fwd.ClassicalWaveLimit
public import CriticalCollapse.Proofs.C3Fwd.FirstJointLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289 Goursat

/-- Graph node P53G-CONV, classical wave part of C2 and full C3
(P52-GAPS L268–273): the same actual-family limit fields are jointly
classical Ck/Ck/C(k+1) on every closed compact rectangle, satisfy the
reduced wave system there, retain the source radius bound and every
incoming normal jet. Their first joint jets converge uniformly. All
inputs are instantiated from the actual background/family; no higher
mixed convergence or regularity premise is added. -/
theorem p53gConv_actual_classical_wave_limits
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∃ φE lE rE : ℝ × ℝ → ℝ,
      (∀ ε₀ ∈ Ioo 0 (-a),
        let K := exteriorAux a ε₀ T
        ContDiffOn ℝ k φE K ∧ ContDiffOn ℝ k lE K ∧
        ContDiffOn ℝ (k+1:ℕ) rE K ∧
        (∀ j ≤ 1,
          TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F.scalar ε) K)
            (iteratedFDerivWithin ℝ j φE K) (𝓝[>] (0:ℝ)) K ∧
          TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (fun p => Real.log (F.lapse ε p)) K)
            (iteratedFDerivWithin ℝ j lE K) (𝓝[>] (0:ℝ)) K ∧
          TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F.radius ε) K)
            (iteratedFDerivWithin ℝ j rE K) (𝓝[>] (0:ℝ)) K) ∧
        IsC1WaveSolution Λ a (-ε₀) 0 T (fun p => (rE p,lE p,φE p))
          (fun p => (partialU K rE p,partialU K lE p,partialU K φE p))
          (fun p => (partialV K rE p,partialV K lE p,partialV K φE p)) ∧
        ∀ p ∈ K, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        iteratedDerivWithin j (fun V => φE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] B.scalar) (u,0) ∧
        iteratedDerivWithin j (fun V => lE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0) ∧
        iteratedDerivWithin m (fun V => rE (u,V)) (Icc 0 T) 0 =
          ((partialV B.domain)^[m] B.radius) (u,0)) := by
  obtain ⟨Uj,Vj,hUj,hUj1,hVj,hVj1,hjoint⟩ :=
    p53gConv_actual_joint_C1_limits n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨M,Uh,Vh,_hM,hUh,_hUh1,hVh,_hVh1,hhigh⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_highBounds n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨min Uj Uh,min Vj Vh,lt_min hUj hUh,(min_le_left _ _).trans hUj1,
    lt_min hVj hVh,(min_le_left _ _).trans hVj1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hj,hnormal,hmatch⟩ :=
    hjoint a T ha (haU.trans (min_le_left _ _)) hT
      (hTV.trans (min_le_left _ _)) B F
  refine ⟨φE,lE,rE,?_,hmatch⟩
  intro ε₀ hε₀
  dsimp only
  let K := exteriorAux a ε₀ T
  have hab : a < -ε₀ := by linarith only [hε₀.2]
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  obtain ⟨_hφ1,_hl1,_hr1,C,_hC,hfirst⟩ := hj ε₀ hε₀
  have hφU (j : ℕ) (hj : j ≤ 1) := (hfirst j hj).1
  have hlU (j : ℕ) (hj : j ≤ 1) := (hfirst j hj).2.1
  have hrU (j : ℕ) (hj : j ≤ 1) := (hfirst j hj).2.2.1
  have hsub (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) : K ⊆ exteriorAux a ε T :=
    prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl
  have hsol (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :
      IsDoubleNullSolution k Λ K (F.lapse ε) (F.radius ε) (F.scalar ε) :=
    Model2.isDoubleNullSolution_mono
      (F.solution ε hε.1 (hε.2.trans hε₀.2)) (hsub ε hε) hK
  have hlow (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) (p : ℝ × ℝ) (hp : p ∈ K) :
      |p.1|/4 ≤ F.radius ε p :=
    (hhigh a ε ε₀ T hε.1 hε.2.le hε₀.2 (haU.trans (min_le_right _ _)) hT
      (hTV.trans (min_le_right _ _)) B F p hp).1
  have hεlow (p : ℝ × ℝ) (hp : p ∈ K) : ε₀ ≤ |p.1| := by
    rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε₀.1))]
    linarith only [hp.1.2]
  obtain ⟨hwave,_hrho⟩ := p53gConv_wave_of_first_limits hab hT hε₀.1
    (div_pos hε₀.1 (by norm_num) : 0 < ε₀/4) hsol
    (fun ε hε p hp => (by linarith only [hεlow p hp] : ε₀/4 ≤ |p.1|/4).trans (hlow ε hε p hp))
    hlU hrU hφU
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε₀.1).filter_mono nhdsWithin_le_nhds] with ε hε hεup
    exact ⟨hε,hεup⟩
  have hrLower (p : ℝ × ℝ) (hp : p ∈ K) : |p.1|/4 ≤ rE p :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      ((p53gConv_first_jet_limits hK hrU).1.tendsto_at hp)
      (hsmall.mono (fun ε hε => hlow ε hε p hp))
  have hpos (p : ℝ × ℝ) (hp : p ∈ K) : 0 < rE p :=
    (div_pos (hε₀.1.trans_le (hεlow p hp)) (by norm_num)).trans_le (hrLower p hp)
  have hcone (u : ℝ) (hu : u ∈ Icc a (-ε₀)) : (u,0) ∈ B.domain :=
    B.cone u ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε₀.1)⟩
  have hedge (u : ℝ) (hu : u ∈ Icc a (-ε₀)) :
      φE (u,0)=B.scalar (u,0) ∧ lE (u,0)=Real.log (B.lapse (u,0)) ∧
      rE (u,0)=B.radius (u,0) := by
    have hh := hmatch u ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε₀.1)⟩ 0 0 (by omega) (by omega)
    simpa only [iteratedDerivWithin_zero,Function.iterate_zero_apply] using hh
  have hBR : ContDiffOn ℝ (k+1:ℕ) (fun u => rE (u,0)) (Icc a (-ε₀)) :=
    (B.solution.2.2.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) hcone).congr
      (fun u hu => (hedge u hu).2.2)
  have hBL : ContDiffOn ℝ k (fun u => lE (u,0)) (Icc a (-ε₀)) :=
    ((B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')).comp
      (contDiffOn_id.prodMk contDiffOn_const) hcone).congr
      (fun u hu => (hedge u hu).2.1)
  have hBP : ContDiffOn ℝ k (fun u => φE (u,0)) (Icc a (-ε₀)) :=
    (B.solution.2.2.2.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) hcone).congr
      (fun u hu => (hedge u hu).1)
  have hleft := hnormal a ⟨le_rfl,ha⟩
  obtain ⟨hl,hr,hφ⟩ := p53gConv_classical_wave_limit hk hab hT hwave hpos
    ((hBR.of_le (by exact_mod_cast Nat.le_succ k)).prodMk (hBL.prodMk hBP))
    ((hleft.2.2.of_le (by exact_mod_cast Nat.le_succ k)).prodMk
      (hleft.2.1.prodMk hleft.1)) hBR hleft.2.2
  exact ⟨hφ,hl,hr,fun j hj => ⟨hφU j hj,hlU j hj,hrU j hj⟩,hwave,hrLower⟩

end CriticalCollapse.C3Fwd
