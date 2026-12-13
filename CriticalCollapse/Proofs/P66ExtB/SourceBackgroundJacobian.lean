module

public import CriticalCollapse.Proofs.P66ExtB.PhysicalPaperBackground
public import CriticalCollapse.Proofs.P66ExtB.SourcePositivity
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 B0x287 Elem NCData P51x289
open scoped ContDiff

private theorem sourceNegativeRectangle (n : ℕ) (hn : 4 ≤ n) {Λ a ε₀ : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hε₀ : 0 < ε₀)
    (haP : |a| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) :
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    ∃ θ > 0, θ ≤ ε₀ ∧ ∀ ε ∈ Ioo 0 θ, vneg ε < 0 ∧
      Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  intro vneg
  have hbase : |a| < (curveCoeffEps (b0c n) Λ 0) ^ (-(1 / (b0c n ^ 2 + 1))) := by
    simpa [curveCoeffEps,zEps,cEps,b0K,b0z] using haP
  obtain ⟨σ,hσ,hOrder⟩ := exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' hbase
  obtain ⟨θ,hθ,hCut⟩ :=
    cutoff_uniform_threshold (abs_pos.mpr ha.ne) (lt_min hε₀ hσ)
  refine ⟨θ,hθ.1,hθ.2.trans ((min_le_left _ _).trans (min_le_left _ _)),?_⟩
  intro ε hε
  obtain ⟨hεmin,_,hAbs⟩ := hCut ε hε
  have heNeg := uEps_neg hε.1
  have hae : a < uEps ε := by
    rw [abs_of_neg heNeg,abs_of_neg ha] at hAbs
    linarith
  obtain ⟨hce,hs⟩ := hOrder ε hε.1 (hεmin.2.trans_le (min_le_right _ _))
  have hve := vCurveEps_neg (b0c n) Λ ε (uEps ε) hΛ hce heNeg
  have hgt := vCurveEps_gt_u_onInterval hΛ hce ha heNeg hs (uEps ε) ⟨hae.le,le_rfl⟩
  refine ⟨b0Vchart_neg hve,?_⟩
  intro p hp
  have hp1 := hp.1.2.trans_lt heNeg
  have hl := (b0Vchart_le_iff (by omega : 1 ≤ n) hp1 hve).2 (hp.1.2.trans hgt.le)
  exact ⟨hp.1.1,hp1,hl.trans hp.2.1,hp.2.2⟩

/-- Graph node P66-JAC (P66-BOOTSTRAP L389–405). The complete Jacobian
rows on each B0 source solution with the Proposition 5.1 limit on its
exterior. The source data coefficient is fixed before the cone. -/
theorem p66Jac_from_source_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
      let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
      let I := Ico a (0 : ℝ)
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        let u := Elem.uEps ε
        let U := |u|
        let S := Icc (vneg ε) V₀
        let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
        let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
        let T := Icc (F (vneg ε)) (F V₀)
        let V := Function.invFunOn F S
        let l := fun v => Real.log (γ v)
        let κJ := 128*A^2
        u ∈ I ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (vneg ε) < F V₀ ∧ F '' S = T ∧
        ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
        LeftInvOn V F S ∧ RightInvOn V F T ∧
        MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
        κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀ ∧
        ContDiffOn ℝ 4 (fun v => r (u,v)) S ∧ ContDiffOn ℝ 3 l S ∧
        ∀ w ∈ Icc 0 (F V₀),
          let J := derivWithin V T w
          κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
          iteratedDerivWithin 2 V T w = ε*(2-ε)*J^2*derivWithin l S (V w) ∧
          |iteratedDerivWithin 2 V T w| ≤ 4*ε*κJ^2*A^2*U^(q+1) ∧
          iteratedDerivWithin 3 V T w = ε*(2-ε)*J^3*
            (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
          |iteratedDerivWithin 3 V T w| ≤ 22*ε*κJ^3*A^4*U^(2*(q+1)) := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UR,VR,CE,hUR,hVR,hCE,hRows⟩ :=
    sourceRows_from_landed_limit n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UP,hUP,_,hP⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  have hα := (b0Par_two_sub_alpha n hn).2.1
  let UPos := min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUPos : 0 < UPos := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hκ (mul_pos (by norm_num) (by linarith))) _)
  refine ⟨min UR (min UP UPos),VR,CE,lt_min hUR (lt_min hUP hUPos),hVR,hCE,?_⟩
  intro q A a V₀ ε₀ ha haU hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hΩ hr hφ vneg I
  let P := b0P n a V₀
  let D := exterior a V₀
  have hDP : D ⊆ P := fun _ hp =>
    ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hDu : UniqueDiffOn ℝ D := (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hV₀)
  have hsPos := Model2.isDoubleNullSolution_mono hSol.1 hDP hDu
  have hAllRows := hRows a V₀ (haU.trans (min_le_left _ _)) ha hV₀ hV₀E
    B F₀ Ω r φ hsPos hΩ hr hφ
  have hConePos := exteriorPositivity_from_source_rows (by linarith : 0 < CE) hκ hα
    a V₀ r φ Ω hAllRows a ⟨le_rfl,ha⟩
    ((haU.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ ha hV₀ hSol
  obtain ⟨_,hPaper⟩ := B0ChainB.paperChart_solutionAndPartialV hn ha hV₀ hSol.1
  have hSlope : ∀ p ∈ P, 0 < partialV P r p := by
    intro p hp
    by_cases hp₂ : 0 ≤ p.2
    · have hExt : p ∈ D := ⟨⟨hp.1,hp.2.1⟩,hp₂,hp.2.2.2⟩
      rw [← Model2.partialV_subset hDP hDu hExt
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ hp)]
      exact (hConePos p hExt).2.trans_le (hConePos p hExt).1
    · have hneg : p.2 < 0 := lt_of_not_ge hp₂
      have hW := b0vOfV_neg (n := n) hneg
      have hChart := b0Vchart_b0vOfV (by omega : 1 ≤ n) hneg
      have hle : p.1 ≤ b0vOfV n p.2 := by
        apply (b0Vchart_le_iff (by omega : 1 ≤ n) hp.2.1 hW).mp
        rw [hChart]
        exact hp.2.2.1
      have hm : (p.1,b0vOfV n p.2) ∈ b0D a := ⟨hp.1,hle,hW⟩
      have hLower := (hMono _ hm).2.1
      rw [hPaper _ hm] at hLower
      have hPoint : toUV n (p.1,b0vOfV n p.2) = p := Prod.ext rfl hChart
      rw [hPoint] at hLower
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hDen : 0 < 2*(n : ℝ)*|b0VGamma n (b0vOfV n p.2)|^(2*(n : ℝ)-1) := by
        change 0 < 2*(n : ℝ)*|b0Vchart n (b0vOfV n p.2)|^(2*(n : ℝ)-1)
        rw [hChart]
        exact mul_pos (mul_pos two_pos hnR)
          (Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) _)
      exact (div_pos_iff_of_pos_right hDen).mp (half_pos one_pos |>.trans_le hLower)
  have hJets : ∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV P)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV P)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV P)^[j] r) (u,0)) := by
    intro u hu
    have hp : (u,0) ∈ D := ⟨hu,le_rfl,hV₀.le⟩
    have hlog := hSol.1.2.2.1.log (fun p hp => (hSol.1.2.2.2.2.2.1 p hp).ne')
    refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
    · intro j hj
      exact Ren227.iterate_partialV_subset hDP hDu hSol.1.2.1 hSol.1.2.2.2.2.1 hj hp
    · intro j hj
      exact Ren227.iterate_partialV_subset hDP hDu hSol.1.2.1 hlog hj hp
    · intro j hj
      exact Ren227.iterate_partialV_subset hDP hDu hSol.1.2.1 hSol.1.2.2.2.1 hj hp
  obtain ⟨θ,hθ,hθε,hDomain⟩ := sourceNegativeRectangle n hn hΛ ha hε₀
    (physicalCurveCutoff n hΛ ha (hP a ((haU.trans (min_le_right _ _)).trans (min_le_left _ _))))
  have hDomainP (ε : ℝ) (he : ε ∈ Ioo 0 θ) :
      vneg ε < 0 ∧ Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆ P := by
    obtain ⟨hv,hsub⟩ := hDomain ε he
    exact ⟨hv,fun p hp => by
      have hh := hsub hp
      exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.trans hV₀.le⟩⟩
  obtain ⟨δ,hδ,hJac⟩ := p66Jac_from_background_rows hCE hκ (sq_nonneg (b0c n))
    (b0Par_c_sq_mem n hn).1.2.le hα a V₀ θ Λ ha hV₀ hθ Ω r φ vneg P
    hsPos hSol.1 hDomainP hSlope hAllRows hJets
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨hu,heθ,rest⟩ := hJac ε he
  exact ⟨hu,heθ.trans_le hθε,rest⟩

/-- Graph node P66-VSHARP-POS (P66-BOOTSTRAP L433–451). The half-width
from the Jacobian bound for the same arbitrary B0 source background is
chosen before epsilon. -/
theorem p66VSharpPos_from_source_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
      let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
      let κ₁ := (128*A^2)⁻¹
      let VSharp := κ₁*V₀/2
      0 < κ₁ ∧ 0 < VSharp ∧
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        let u := uEps ε
        let S := Icc (vneg ε) V₀
        let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
        let F := fun v => ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))
        κ₁*V₀ ≤ F V₀ ∧ VSharp < F V₀ := by
  intro κ
  obtain ⟨U,W,CE,hU,hW,hCE,hJac⟩ := p66Jac_from_source_background n hn Λ hΛ C_H hCH
  refine ⟨U,W,CE,hU,hW,hCE,?_⟩
  intro q A a V₀ ε₀ ha haU hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hΩ hr hφ
  obtain ⟨δ,hδ,hJ⟩ := hJac a V₀ ε₀ ha haU hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hΩ hr hφ
  have hA : 1 ≤ A := le_max_right _ _
  have hk : 0 < (128*A^2)⁻¹ := by positivity
  have hw := mul_pos hk hV₀
  refine ⟨hk,half_pos hw,δ,hδ,?_⟩
  intro ε he
  have hl := (hJ ε he).2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hl,(half_lt_self hw).trans_le hl⟩

end CriticalCollapse.P66ExtB
