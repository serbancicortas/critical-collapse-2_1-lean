module

public import CriticalCollapse.Proofs.RrChainD.GRegionIITrace
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.SmoothActualSource
public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedScalarThird

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RiiOwnerB

/-- STRIP2-CLOSE §3.1. On the Region II portion of the actual
outgoing cone the complete landed scalar estimates give the first
three full-cone scalar jets, including the zero endpoint. -/
theorem strip2G_regionIIScalarCone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
      ∀ {uEnd eps vC VC V0 : ℝ}
        {D : NonCollapsingInteriorData uEnd eps Λ}
        (E : NonCollapsingExteriorData D vC VC V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      ∀ {mid : ℝ}, VC ≤ mid → mid < 0 → 0 ≤ V0 →
      (∀ V ∈ Ico mid 0, (uEnd,V) ∈ regionIIV n c Λ uIn) →
      (∀ V ∈ Ico mid 0, E.phi (uEnd,V) = D.phi (Eiib299.chartW n (uEnd,V))) →
      (∀ V ∈ Ico mid 0, E.radius (uEnd,V) = D.radius (Eiib299.chartW n (uEnd,V))) →
      ∀ V ∈ Icc mid 0,
      let T := |uEnd|
      let I := Icc VC V0
      let f := fun x => E.phi (uEnd,x)
      |iteratedDerivWithin 1 f I V| ≤ C*(T^(c^2+1)+|V|^((n : ℝ)-1)*T^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 2 f I V| ≤ C*(T^(2*c^2+2)+|V|^((n : ℝ)-2)*T^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 3 f I V| ≤ C*(T^(3*c^2+3)+|V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2)+
        |V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1)) ∧
      |E.radius (uEnd,V)| ≤ T := by
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := dV2Phi_of_centerData n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := RiiOwnerC.mainPropositionRegionII_dV3Phi n hn Λ hΛ
  obtain ⟨UR,hUR,CR,hCR,HR⟩ := c0EstimatesII_of_centerData n hn Λ hΛ A hA
  obtain ⟨US,hUS,HS⟩ := smooth3_of_centerData n hn Λ hΛ
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let K := (4 : ℝ)^(-2-1/(2*q))*|Λ|^(1/q)
  let Q := K^(1/(2*(q+2)))
  let C := C1+2*C2+2*C3*(1+Q)
  have hQ : 0 ≤ Q := by dsimp [Q,K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨U,hU,hCuts⟩ := RiiOwnerA.common_positive_cutoff [U1,U2,U3,UR,US,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn uEnd eps vC VC V0 D E S hSol hData hCurve mid hleft hmid hV0 hseg hsource hSourceRadius
  have cut {Z : ℝ} (hZ : Z ∈ [U1,U2,U3,UR,US,UG]) : uIn ∈ Ico (-Z) 0 :=
    ⟨by linarith only [huIn.1,hCuts Z hZ],huIn.2⟩
  have hSol3 := HS c hc uIn (cut (by simp)) D.OmegaSq D.radius D.phi hSol hData
  have hGeo := HG c hc uIn (cut (by simp)) D.OmegaSq D.radius D.phi hSol hData hCurve
  have hFirst := H1 c hc uIn (cut (by simp)) D.OmegaSq D.radius D.phi hSol hData hCurve
  have hSecond := H2 c hc uIn (cut (by simp)) D.OmegaSq D.radius D.phi hSol hData hCurve
  have hThird := H3 c hc uIn (cut (by simp)) D.OmegaSq D.radius D.phi hSol hData
  have hRadius := HR c hc uIn (cut (by simp)) D.OmegaSq D.radius D.phi hSol hData hCurve
  let P := regionIIV n c Λ uIn
  let Φ := fun p : ℝ × ℝ => D.phi (Eiib299.chartW n p)
  let R := fun p : ℝ × ℝ => D.radius (Eiib299.chartW n p)
  let f := fun x => E.phi (uEnd,x)
  let T := |uEnd|
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hT : 0 < T := abs_pos.mpr D.ha.ne
  have hRiiS : regionII c Λ uIn ⊆ S := fun p hp =>
    ⟨hp.1,(hGeo.2.2.2.1 p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hRii := Model2.isDoubleNullSolution_mono hSol3 hRiiS hGeo.2.2.1.2.1
  have hChart := regionII_source_chart_solution hn1 3 hRii
  have hPath : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) (Icc VC V0) := by fun_prop
  have hCone : ContDiffOn ℝ 3 f (Icc VC V0) := E.solution.2.2.2.2.1.comp hPath E.cone
  have hExp : 0 ≤ (n : ℝ)-2-(n : ℝ)/(c^2+2) := by
    have hc0 := (Phia285.canonicalParameter_bounds hn hc).1
    have h := mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith) (show 0 ≤ c^2+1 by positivity)
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [h,hc0]
  have hPow (e : ℝ) (he : 0 ≤ e) : Continuous (fun V : ℝ => |V|^e) :=
    continuous_abs.rpow_const (fun _ => Or.inr he)
  have sqrt_scale (V : ℝ) (hV : V ∈ Ico mid 0) :
      1 ≤ (2*T^(-(1 : ℝ)/2))*Real.sqrt (R (uEnd,V)) := by
    have hr : T/4 ≤ R (uEnd,V) := (hRadius.2.1 _ (hseg V hV)).1.1
    have hs : Real.sqrt (T/4) ≤ Real.sqrt (R (uEnd,V)) := Real.sqrt_le_sqrt hr
    have he : (2*T^(-(1 : ℝ)/2))*Real.sqrt (T/4) = 1 := by
      rw [Real.sqrt_div hT.le,show Real.sqrt (4 : ℝ) = 2 by norm_num,
        Real.sqrt_eq_rpow,show -(1 : ℝ)/2 = -((1 : ℝ)/2) by ring,
        Real.rpow_neg hT.le]
      have ht : T^((1 : ℝ)/2) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
      field_simp
    calc
      (1 : ℝ) = (2*T^(-(1 : ℝ)/2))*Real.sqrt (T/4) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have divide_sqrt {x B W V : ℝ} (hV : V ∈ Ico mid 0)
      (hx : |Real.sqrt (R (uEnd,V))*x| ≤ B*W) : |x| ≤ 2*B*(T^(-(1 : ℝ)/2)*W) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    calc
      _ ≤ ((2*T^(-(1 : ℝ)/2))*Real.sqrt (R (uEnd,V)))*|x| := by
        simpa using mul_le_mul_of_nonneg_right (sqrt_scale V hV) (abs_nonneg x)
      _ = (2*T^(-(1 : ℝ)/2))*(Real.sqrt (R (uEnd,V))*|x|) := by ring
      _ ≤ (2*T^(-(1 : ℝ)/2))*(B*W) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  have hC1' : C1 ≤ C := by
    dsimp only [C]
    linarith only [hC2,show 0 ≤ 2*C3*(1+Q) by positivity]
  have hC2' : 2*C2 ≤ C := by
    dsimp only [C]
    linarith only [hC1,show 0 ≤ 2*C3*(1+Q) by positivity]
  have hC3' : 2*C3 ≤ C := by
    dsimp only [C]
    nlinarith only [hC1,hC2,mul_nonneg hC3.le hQ]
  have hCQ : 2*C3*Q ≤ C := by dsimp only [C]; linarith only [hC1,hC2,hC3]
  have b1 (V : ℝ) (hV : V ∈ Ico mid 0) :
      |((partialV P)^[1] Φ) (uEnd,V)| ≤ C*(T^(c^2+1)+|V|^((n : ℝ)-1)*T^(-(1 : ℝ)/2)) := by
    have H := (hFirst.2.1 _ (hseg V hV)).1
    change |((partialV P)^[1] Φ) (uEnd,V)| ≤
      C1*(|V|^((n : ℝ)-1)*T^(-(1/2) : ℝ)+T^(c^2+1)) at H
    rw [add_comm,← neg_div] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC1' (by positivity))
  have b2 (V : ℝ) (hV : V ∈ Ico mid 0) :
      |((partialV P)^[2] Φ) (uEnd,V)| ≤ C*(T^(2*c^2+2)+|V|^((n : ℝ)-2)*T^(-(1 : ℝ)/2)) := by
    have H := divide_sqrt hV (hSecond.2.2.2.1 _ (hseg V hV)).1
    change |((partialV P)^[2] Φ) (uEnd,V)| ≤
      2*C2*(T^(-(1 : ℝ)/2)*(|V|^((n : ℝ)-2)+T^(2*c^2+5/2))) at H
    rw [mul_add,← Real.rpow_add hT,show -(1 : ℝ)/2 + (2*c^2+5/2) = 2*c^2+2 by ring,
      add_comm, mul_comm (T^(-(1 : ℝ)/2))] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC2' (by positivity))
  have b3 (V : ℝ) (hV : V ∈ Ico mid 0) :
      |((partialV P)^[3] Φ) (uEnd,V)| ≤ C*(T^(3*c^2+3)+|V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2)+
        |V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1)) := by
    have hW : 0 < |V| := abs_pos.mpr hV.2.ne
    have H := divide_sqrt hV (hThird.1 _ (hseg V hV)).2
    change |((partialV P)^[3] Φ) (uEnd,V)| ≤
      2*C3*(T^(-(1 : ℝ)/2)*(T^(3*c^2+7/2)+|V|^((n : ℝ)-3)+
        |V|^((n : ℝ)-2)*|uCurve c Λ (-|V|^(2*n))|^(-(1 : ℝ)/2)*T^(c^2+3/2))) at H
    rw [strip2G_curveInverseSqrt hn hc hΛ (hseg V hV)] at H
    change |((partialV P)^[3] Φ) (uEnd,V)| ≤
      2*C3*(T^(-(1 : ℝ)/2)*(T^(3*c^2+7/2)+|V|^((n : ℝ)-3)+
        |V|^((n : ℝ)-2)*(Q*|V|^(-(n : ℝ)/(c^2+2)))*T^(c^2+3/2))) at H
    calc
      _ ≤ _ := H
      _ = 2*C3*T^(3*c^2+3)+2*C3*(|V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2))+
          (2*C3*Q)*(|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1)) := by
        rw [show 3*c^2+3 = -(1 : ℝ)/2+(3*c^2+7/2) by ring,
          Real.rpow_add hT (-(1 : ℝ)/2) (3*c^2+7/2),
          sub_eq_add_neg ((n : ℝ)-2),Real.rpow_add hW ((n : ℝ)-2) (-( (n : ℝ)/(c^2+2))),neg_div,
          show c^2+1 = -(1 : ℝ)/2+(c^2+3/2) by ring,Real.rpow_add hT (-(1 : ℝ)/2) (c^2+3/2)]
        ring
      _ ≤ C*T^(3*c^2+3)+C*(|V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2))+
          C*(|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC3' (by positivity))
          (mul_le_mul_of_nonneg_right hC3' (by positivity)))
          (mul_le_mul_of_nonneg_right hCQ (by positivity))
      _ = _ := by ring
  have weight (j b : ℝ) (hj : 0 ≤ j) :
      Continuous (fun V : ℝ => T^b+|V|^j*T^(-(1 : ℝ)/2)) :=
    continuous_const.add ((hPow j hj).mul continuous_const)
  have w3 : Continuous (fun V : ℝ =>
      C*(T^(3*c^2+3)+|V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2)+
        |V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1))) :=
    ((weight _ _ (by linarith only [hnR])).add ((hPow _ hExp).mul continuous_const)).const_mul C
  have hRadiusReg : ContDiffOn ℝ 3 E.radius E.domain :=
    E.solution.2.2.2.1.of_le (by norm_num)
  have hRadiusCone : ContinuousOn (fun V => |E.radius (uEnd,V)|) (Icc mid 0) :=
    ((hRadiusReg.comp hPath E.cone).continuousOn.abs).mono (Icc_subset_Icc hleft hV0)
  have hRadiusNeg : ∀ V ∈ Ico mid 0, |E.radius (uEnd,V)| ≤ T := by
    intro V hV
    rw [hSourceRadius V hV]
    have H := (hRadius.2.1 _ (hseg V hV)).1
    rw [abs_of_nonneg (le_trans (by positivity : 0 ≤ T/4) H.1)]
    exact H.2
  have hcl : closure (Ico mid 0) = Icc mid 0 := closure_Ico hmid.ne
  intro V hV
  have hSize := le_on_closure hRadiusNeg (hcl.symm ▸ hRadiusCone)
    continuousOn_const (hcl.symm ▸ hV)
  exact ⟨strip2G_regionIITraceBound hleft hmid hV0 hChart.2.1 hChart.2.2.2.2.1 hCone
      (by norm_num) hseg hsource ((weight _ _ (by linarith only [hnR])).const_mul C).continuousOn b1 V hV,
    strip2G_regionIITraceBound hleft hmid hV0 hChart.2.1 hChart.2.2.2.2.1 hCone
      (by norm_num) hseg hsource ((weight _ _ (by linarith only [hnR])).const_mul C).continuousOn b2 V hV,
    strip2G_regionIITraceBound hleft hmid hV0 hChart.2.1 hChart.2.2.2.2.1 hCone
      (by norm_num) hseg hsource w3.continuousOn b3 V hV,hSize⟩

end CriticalCollapse.RrChainD
