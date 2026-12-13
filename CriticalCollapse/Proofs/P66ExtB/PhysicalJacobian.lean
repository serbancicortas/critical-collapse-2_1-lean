module

public import CriticalCollapse.Proofs.P66ExtB.PhysicalLimit
public import CriticalCollapse.Proofs.P66ExtB.SourceMixedRestriction
public import CriticalCollapse.Proofs.P66ExtB.SourceFieldAssembly
public import CriticalCollapse.Proofs.P66ExtB.JacobianFromRows
public import CriticalCollapse.Proofs.NCData.Regions

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set P51x289 B0 Elem NCData

private theorem physicalNegativeRectangle (n : ℕ) (hn : 4 ≤ n) {Λ a ε₀ : ℝ}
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

/-- Graph node P66-JAC (P66-BOOTSTRAP L389–405). Construct the background
on the source domain and prove all Jacobian, inverse, regularity and width
clauses on the chart with the actual endpoint from TeX L2494 and L2634. -/
theorem p66Jac_on_physical_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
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
  obtain ⟨UB,VB,C_H,hUB,hVB,hCH,hBackground⟩ := physicalLimit_for_p66 n hn Λ hΛ
  obtain ⟨UR,VR,CE,hUR,hVR,hCE,hRows⟩ :=
    sourceRows_from_landed_limit n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UP,hUP,_,hP⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  refine ⟨min UP (min UB UR),min VB VR,CE,lt_min hUP (lt_min hUB hUR),lt_min hVB hVR,hCE,?_⟩
  intro q A a V₀ ε₀ ha haU hV₀ hV₀E hε₀
  have haB := (haU.trans (min_le_right _ _)).trans (min_le_left UB UR)
  have haR := (haU.trans (min_le_right _ _)).trans (min_le_right UB UR)
  have haP := hP a (haU.trans (min_le_left _ _))
  obtain ⟨B,F,ΩE,rE,φE,Ωm,rm,φm,Ω,r,φ,_,_,hs,hΩ,hr,hφ,_,_,_,_,hsm,hSlopeM,eM,eE,hGlobal⟩ :=
    hBackground a V₀ ha haB hV₀ (hV₀E.trans (min_le_left _ _))
  refine ⟨Ω,r,φ,hGlobal,?_⟩
  intro vneg I
  let D := exterior a V₀
  let Dm := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let P := b0P n a V₀
  have hDP : D ⊆ P := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hMP : Dm ⊆ P := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV₀.le⟩
  have hsPos := GarfProv.solution_congr eE.1 eE.2.1 eE.2.2 hs
  have hsNeg := GarfProv.solution_congr eM.1 eM.2.1 eM.2.2 hsm
  have hSlope : ∀ p ∈ Dm, 0 < partialV Dm r p := by
    intro p hp
    rw [Calc.partialV_congr eM.2.1 hp]
    exact hSlopeM p hp
  have eJet {f : ℝ × ℝ → ℝ} {k j : ℕ} (hf : ContDiffOn ℝ k f P) (hj : j ≤ k)
      {u : ℝ} (hu : u ∈ I) :
      ((partialV D)^[j] f) (u,0) = ((partialV Dm)^[j] f) (u,0) := by
    have hp : (u,0) ∈ D := ⟨hu,le_rfl,hV₀.le⟩
    have hm : (u,0) ∈ Dm := ⟨hu.1,hu.2,(b0Vchart_neg (n := n) hu.2).le,le_rfl⟩
    exact (Ren227.iterate_partialV_subset hDP hsPos.2.1 hGlobal.2.1 hf hj hp).trans
      (Ren227.iterate_partialV_subset hMP hsNeg.2.1 hGlobal.2.1 hf hj hm).symm
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) P :=
    hGlobal.2.2.1.log (fun p hp => (hGlobal.2.2.2.2.2.1 p hp).ne')
  have hJets : ∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Dm)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Dm)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Dm)^[j] r) (u,0)) :=
    fun _ hu => ⟨rfl,rfl,rfl,fun _ hj => eJet hGlobal.2.2.2.2.1 hj hu,
      fun _ hj => eJet hlog hj hu,fun _ hj => eJet hGlobal.2.2.2.1 hj hu⟩
  have hAllRows := hRows a V₀ haR ha hV₀ (hV₀E.trans (min_le_right _ _)) B F Ω r φ hsPos
    (sourceLimit_congr eE.1 hΩ) (sourceLimit_congr eE.2.1 hr) (sourceLimit_congr eE.2.2 hφ)
  obtain ⟨θ,hθ,hθε,hDomain⟩ := physicalNegativeRectangle n hn hΛ ha hε₀
    (physicalCurveCutoff n hΛ ha haP)
  have hq := (b0Par_c_sq_mem n hn).1
  obtain ⟨δ,hδ,hJac⟩ := p66Jac_from_background_rows hCE hκ (by linarith [hq.1] : 0 ≤ b0c n^2)
    hq.2.le (b0Par_two_sub_alpha n hn).2.1
    a V₀ θ Λ ha hV₀ hθ Ω r φ vneg Dm hsPos hsNeg hDomain hSlope hAllRows hJets
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨hu,hε,rJac⟩ := hJac ε he
  exact ⟨hu,hε.trans_le hθε,rJac⟩

/-- Graph node P66-VSHARP-POS (P66-BOOTSTRAP L433–451).
Project the full physical Jacobian and choose one strictly positive common
half-width before epsilon. -/
theorem p66VSharpPos_on_physical_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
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
  obtain ⟨U,V,CE,hU,hV,hCE,hJac⟩ := p66Jac_on_physical_background n hn Λ hΛ
  refine ⟨U,V,CE,hU,hV,hCE,?_⟩
  intro q A a V₀ ε₀ ha haU hV₀ hV₀E hε₀
  obtain ⟨Ω,r,φ,hs,δ,hδ,hJ⟩ := hJac a V₀ ε₀ ha haU hV₀ hV₀E hε₀
  have hA : 1 ≤ A := le_max_right _ _
  have hk : 0 < (128*A^2)⁻¹ := by positivity
  have hw := mul_pos hk hV₀
  refine ⟨Ω,r,φ,hs,hk,half_pos hw,δ,hδ,?_⟩
  intro ε he
  have hl := (hJ ε he).2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hl,(half_lt_self hw).trans_le hl⟩

end CriticalCollapse.P66ExtB
