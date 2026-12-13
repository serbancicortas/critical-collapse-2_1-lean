module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditSecondScalarBoundarySource
public import CriticalCollapse.Proofs.RiiOwnerB.AuditSecondScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarPointwise
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarExtension
public import CriticalCollapse.Proofs.RiiOwnerB.SmoothActualSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1794–1804):
the complete differentiated transport, vanishing boundary term, both sharp
bounds and both joint extensions for the actual source solution, with
uniform constants before source fields and initial times at a fixed sign. -/
theorem dV2Phi_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P,
        partialV P (fun q => Real.sqrt (R q)*partialV P Φ q) p =
        partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)-
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          partialV P (fun q => (1/(2*Real.sqrt (R q)))*partialV P R q*partialU P Φ q) (t,p.2)) ∧
      (∀ p ∈ P,
        |partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ C*|p.2|^((n:ℝ)-2)) ∧
      (∃ T₀ : ℝ × ℝ → ℝ, ContinuousOn T₀ (P ∪ coneC0Minus uIn) ∧
        EqOn T₀ (fun p => partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)) P ∧ (∀ p ∈ coneC0Minus uIn, T₀ p = 0)) ∧
      (∀ p ∈ P,
        |Real.sqrt (R p)*partialV P (partialV P Φ) p| ≤ C*(|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+5/2)) ∧
        |partialU P (partialV P (partialV P Φ)) p| ≤
          C*(|p.1|^(-(3/2):ℝ)*|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+1))) ∧
      ∃ S₀ M₀ : ℝ × ℝ → ℝ, ContinuousOn S₀ (P ∪ coneC0Minus uIn) ∧
        EqOn S₀ (partialV P (partialV P Φ)) P ∧ ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧
        EqOn M₀ (partialU P (partialV P (partialV P Φ))) P := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨UB,hUB,B,hB,HB⟩ := dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨UR,hUR,C2,hC2,HR⟩ := radiusSecond_of_centerData n hn Λ hΛ A hA
  obtain ⟨UI,hUI,D2,hD2,HI⟩ := riiD2Phi_of_centerData n hn Λ hΛ A hA
  obtain ⟨UT,hUT,T,hT,HT⟩ := secondScalar_boundary_fixedC n hn Λ hΛ A hA c hc
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨US,hUS,HS⟩ := smooth3_of_centerData n hn Λ hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨Ymax,hYmax,HYmax⟩ := regionII_monomial_bounded hn hc hΛ (a := 0) (b := 1)
    (by norm_num) (by simpa using hβ.1.le)
  let K := Real.sqrt (Riid288.curveK c Λ)
  have hK : 0 < K := Real.sqrt_pos.mpr (Riid288.curveK_pos c hΛ)
  let S := T+D2*(1+K)+C0*B*(1+Ymax+K^2+K*Ymax)
  let M := 2*(3*C0*B*(1+Ymax+K^2+K*Ymax)+C0*B*(1+Ymax)+
    (C0+1)*(2*S)+C2*(1+P0)*(1+D2+K))
  let C := T+S+M
  have hS : 0 < S := by dsimp [S]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hTC : T ≤ C := by dsimp [C]; linarith only [hS,hM]
  have hSC : S ≤ C := by dsimp [C]; linarith only [hT,hM]
  have hMC : M ≤ C := by dsimp [C]; linarith only [hT,hS]
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UD,UB,UR,UI,UT,UG,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P R Φ
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith only [huIn.1,HU UC (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith only [huIn.1,HU UD (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith only [huIn.1,HU UB (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1,HU UR (by simp)],huIn.2⟩
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith only [huIn.1,HU UI (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith only [huIn.1,HU UT (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith only [huIn.1,HU UG (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith only [huIn.1,HU US (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith only [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have HDu := HD c hc uIn huD Ω2 r φ hSol hData hCurve
  have Hφ := HB c hc uIn huB Ω2 r φ hSol hData hCurve
  have HRad := HR c hc uIn huR Ω2 r φ hSol hData hCurve
  have HI2 := HI c hc uIn huI Ω2 r φ hSol hData hCurve
  have HTrace := HT uIn huT Ω2 r φ hSol hData hCurve
  obtain ⟨_,_,hRII,hcurve,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have h3 := Model2.isDoubleNullSolution_mono (HS c hc uIn huS Ω2 r φ hSol hData) hRIIData hRII.2.1
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 3 h3
  have hrad (p : ℝ × ℝ) (hp : p ∈ P) : 0 < R p := (H0.1.1 p hp).1.2.2
  have Hformula := fun p (hp : p ∈ P) => regionII_scalarSecond_integral hn hc hΛ _ R Φ hchart hrad hp
  obtain ⟨R0,U0,hR0,eR0,hU0,eU0,HR0⟩ := H0.1.2
  obtain ⟨_,_,V0,_,UV0,_,_,_,_,_,_,hV0,eV0,_,_,_,_,hUV0,eUV0,_⟩ := H0.2
  obtain ⟨A0,hA0,eA0,_⟩ := HDu.2.2
  obtain ⟨B0,H0φ,hB0,eB0,hH0φ,eH0φ⟩ := Hφ.2.2
  obtain ⟨VV0,_,hVV0,eVV0,_,_⟩ := HRad.2
  obtain ⟨I0,hI0,eI0⟩ := HI2.1.2
  obtain ⟨T0,S0,M0,hT0,eT0,zT0,hS0,eS0,hM0,eM0⟩ := finalScalar_continuous_extensions
    hn hc hΛ hT.le hchart hR0 hU0 hV0 hUV0 hVV0 hA0 hB0 hH0φ hI0
    (fun p hp => (HR0 p hp).2.2.1) eR0 eU0 eV0 eUV0 eVV0 eA0 eB0 eH0φ eI0 HTrace
  refine ⟨Hformula,?_,⟨T0,hT0,eT0,zT0⟩,?_,S0,M0,hS0,eS0,hM0,eM0⟩
  · intro p hp
    exact (HTrace p hp).trans (mul_le_mul_of_nonneg_right hTC (by positivity))
  · intro p hp
    have HY := HYmax uIn hu1 p (Or.inl hp)
    simp only [Real.rpow_one,Real.rpow_zero,mul_one] at HY
    have hr := H0.1.1 p hp
    have hx : 0 < |p.1| := hr.1.2.2.trans_le hr.1.2.1
    have hvpos : 0 < partialV P R p :=
      (by positivity : 0 < C0⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1))).trans_le hr.2.2.1.1
    have hrv : |partialV P R p| ≤ C0*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) := by rw [abs_of_pos hvpos]; exact hr.2.2.1.2
    have H := finalScalar_region_pointwise hn hc hΛ hu1 hC0 hP0 hB hC2 hD2 hT hYmax
      hchart hrad hp HY hr.1.1 hrv hr.2.2.2.2.1 hr.2.2.2.2.2 (HDu.2.1 p hp)
      (Hφ.2.1 p hp).1 (Hφ.2.1 p hp).2 (HRad.1 p hp).1 (HI2.1.1 p hp) (HI2.2 p hp) (HTrace p hp)
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_right hSC (by positivity)),
      H.2.trans (mul_le_mul_of_nonneg_right hMC (by positivity))⟩

end CriticalCollapse.RiiOwnerB.AuditFix
