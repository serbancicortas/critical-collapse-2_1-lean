module

public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingRadiusBound
public import CriticalCollapse.Proofs.RiiOwnerB.AuditLapseVClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1783–1789): the full three-term outgoing second-radius bound and
joint extension for the actual source solution at a fixed canonical sign.
Every C0, scalar and lapse predecessor is instantiated internally. -/
theorem outgoingRadius_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P, |partialV P (partialV P R) p| ≤ C*
        (|p.1|^(2*c^2+3)+|p.1|^(c^2+2)*(|p.2|^((n:ℝ)-1)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))+|p.2|^(2*(n:ℝ)-2))) ∧
      ∃ E : ℝ × ℝ → ℝ, ContinuousOn E (P ∪ coneC0Minus uIn) ∧ EqOn E (partialV P (partialV P R)) P := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨US,hUS,B,hB,HS⟩ := dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨UL,hUL,L,hL,HL⟩ := lapseFirstDerivativeV_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨Ymax,hYmax,HYmax⟩ := regionII_monomial_bounded hn hc hΛ (a := 0) (b := 1) (by norm_num) (by simpa using hβ.1.le)
  have heq := (Riia291.choiceDelta_parameters hn hc).1
  have hex := secondScalar_majorant_exponents (n:ℝ) hnR
  dsimp only at hex
  rw [← hc,← heq] at hex
  obtain ⟨K,hK,HK⟩ := regionII_monomial_bounded hn hc hΛ (a := (-(1/2):ℝ)) (b := (n:ℝ))
    (by positivity) (by nlinarith [hex.2.2.2.1,hβ.1])
  let C := C0*L*(1+Ymax+K)+2*B^2
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,US,UL,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,by dsimp [C]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P R
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have Hφ := HS c hc uIn huS Ω2 r φ hSol hData hCurve
  have HLV := HL c hc uIn huL Ω2 r φ hSol hData hCurve
  obtain ⟨_,_,hRII,_,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  obtain ⟨R₀,_,V₀,_,_,hR,eR,_,_,_,_,hV,eV,_,_,_,_,_,_,_⟩ := H0.2
  obtain ⟨B₀,_,hB₀,eB₀,_,_⟩ := Hφ.2.2
  obtain ⟨L₀,hL₀,eL₀⟩ := HLV.2.2.2
  refine ⟨?_,fun p => L₀ p*V₀ p-R₀ p*B₀ p^2,(hL₀.mul hV).sub (hR.mul (hB₀.pow 2)),?_⟩
  · intro p hp
    have hgeom := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    have hx : 0 < |p.1| := abs_pos.mpr hgeom.2.1.ne
    have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hgeom.2.1]; linarith [hu1.1,hgeom.1]
    have hy : 0 < |p.2| := abs_pos.mpr hgeom.2.2.2.ne
    have hh := regionIIV_horizontal hn hc hΛ hp
    have ht := hh.2 _ ⟨hh.1,le_rfl⟩
    have hm : 0 < |uCurve c Λ (-|p.2|^(2*n))| := abs_pos.mpr
      ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn _).1 ht).2.1.ne
    have HY := HYmax uIn hu1 p (Or.inl hp)
    simp only [Real.rpow_one,Real.rpow_zero,mul_one] at HY
    have hr := H0.1.1 p hp
    have hvpos : 0 < partialV P R p :=
      (by positivity : 0 < C0⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1))).trans_le hr.2.2.1.1
    apply outgoingRadius_second_bound hx hx1 hy hm (sq_nonneg c) hr.1.2.2.le hr.1.2.1 hC0.le hB.le hL.le hK.le hYmax.le HY
      (HK uIn hu1 _ (Or.inl ht))
      (by rw [abs_of_pos hvpos]; exact hr.2.2.1.2) (Hφ.2.1 p hp).1 ?_ (raychaudhuri_secondPartials hchart hp).2
    have H := HLV.2.2.1 p hp
    nlinarith only [H,abs_nonneg (partialV P (fun q => Real.log ((2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n q)))
      (uCurve c Λ (-|p.2|^(2*n)),p.2))]
  · intro p hp
    change L₀ p*V₀ p-R₀ p*B₀ p^2 = _
    rw [eL₀ hp,eV hp,eR hp,eB₀ hp]
    exact (raychaudhuri_secondPartials hchart hp).2.symm

end CriticalCollapse.RiiOwnerB.AuditFix
