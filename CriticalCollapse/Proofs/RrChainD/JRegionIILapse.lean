module

public import CriticalCollapse.Proofs.RrChainD.GTraceJets
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedLapseThird
public import CriticalCollapse.Proofs.RiiOwnerB.GlobalBootstrapData
public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerB.SmoothActualSource
public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RiiOwnerB

/-- STRIP2J-CLOSE §2.1, Region II portion of the actual background
outgoing cone. The landed complete third-lapse theorem is instantiated
on the given center-data solution. The matching-curve exponent and
within-domain trace identification give the source J3 datum weight. -/
theorem strip2J_regionIILapseCone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
      (∀ V ∈ Ico mid 0, E.OmegaSq (uEnd,V) =
        (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (uEnd,V))) →
      ∀ V ∈ Icc mid 0,
      |iteratedDerivWithin 3 (fun x => Real.log (E.OmegaSq (uEnd,x))) (Icc VC V0) V| ≤
        C*(|uEnd|^(3*c^2+3)+|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+
          |V|^((n : ℝ)-3)*|uEnd|^(-(1 : ℝ)/2)) := by
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := RiiOwnerC.mainPropositionRegionII_dV3LapseCancellation n hn Λ hΛ
  obtain ⟨US,hUS,HS⟩ := smooth3_of_centerData n hn Λ hΛ
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let K := (4 : ℝ)^(-2-1/(2*q))*|Λ|^(1/q)
  let C := CL*(1+K^(1/(2*(q+2))))
  let U := min UL (min US UG)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,lt_min hUL (lt_min hUS hUG),C,hC,?_⟩
  intro c hc uIn huIn uEnd eps vC VC V0 D E S hSol hData hCurve mid hleft hmid hV0 hseg hsource
  have cut {Z : ℝ} (hz : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨by linarith only [huIn.1,hz],huIn.2⟩
  have hSol3 := HS c hc uIn (cut ((min_le_right _ _).trans (min_le_left _ _)))
    D.OmegaSq D.radius D.phi hSol hData
  have hG := HG c hc uIn (cut ((min_le_right _ _).trans (min_le_right _ _)))
    D.OmegaSq D.radius D.phi hSol hData hCurve
  have hL := HL c hc uIn (cut (min_le_left _ _)) D.OmegaSq D.radius D.phi hSol hData
  let P := regionIIV n c Λ uIn
  let O := fun p : ℝ × ℝ => (2*(n : ℝ)*|p.2|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n p)
  let I := Icc VC V0
  let L := fun x => Real.log (E.OmegaSq (uEnd,x))
  let T := |uEnd|
  have hRIIS : regionII c Λ uIn ⊆ S := fun p hp =>
    ⟨hp.1,(hG.2.2.2.1 p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hRII := Model2.isDoubleNullSolution_mono hSol3 hRIIS hG.2.2.1.2.1
  have hchart := regionII_source_chart_solution hn1 3 hRII
  have hLogP : ContDiffOn ℝ 3 (fun p => Real.log (O p)) P :=
    hchart.2.2.1.log (fun p hp => (hchart.2.2.2.2.2.1 p hp).ne')
  have hpath : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) I := by fun_prop
  have hLog : ContDiffOn ℝ 3 L I := (E.solution.2.2.1.comp hpath E.cone).log
    (fun x hx => (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne')
  have hKC : Riid288.curveK c Λ = K := by unfold Riid288.curveK zC K; rw [hc]
  have hKbound : 0 ≤ K^(1/(2*(q+2))) := by positivity
  have hL1 : CL ≤ C := by dsimp only [C]; nlinarith only [hCL,hKbound,mul_nonneg hCL.le hKbound]
  have hL2 : CL*K^(1/(2*(q+2))) ≤ C := by dsimp only [C]; nlinarith only [hCL]
  have hT : 0 < T := abs_pos.mpr D.ha.ne
  have hneg : ∀ V ∈ Ico mid 0,
      |iteratedDerivWithin 3 L I V| ≤
        C*(T^(3*c^2+3)+|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+
          |V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2)) := by
    intro V hV
    let W := |V|
    let Z := |uCurve c Λ (-|V|^(2*n))|
    let J := Icc V (V/2)
    have hW : 0 < W := abs_pos.mpr hV.2.ne
    have hJ : V < V/2 := by linarith [hV.2]
    have hJP : ∀ x ∈ J, (uEnd,x) ∈ P := fun x hx =>
      hseg x ⟨hV.1.trans hx.1,hx.2.trans_lt (by linarith only [hV.2])⟩
    have hJI : J ⊆ I := fun x hx =>
      ⟨hleft.trans (hV.1.trans hx.1),hx.2.trans (by linarith only [hV.2,hV0])⟩
    have hVJ : V ∈ J := ⟨le_rfl,hJ.le⟩
    have heq : EqOn L (fun x => Real.log (O (uEnd,x))) J := fun x hx =>
      congrArg Real.log (hsource x ⟨hV.1.trans hx.1,hx.2.trans_lt (by linarith only [hV.2])⟩)
    have hj : iteratedDerivWithin 3 L I V =
        ((partialV P)^[3] (fun p => Real.log (O p))) (uEnd,V) := by
      have hd : iteratedDerivWithin 3 L J V = iteratedDerivWithin 3 L I V := by
        unfold iteratedDerivWithin
        rw [iteratedFDerivWithin_subset hJI (uniqueDiffOn_Icc hJ)
          (uniqueDiffOn_Icc E.hVCV0) hLog hVJ]
      rw [← hd,iteratedDerivWithin_congr heq hVJ]
      exact strip2G_traceJets hJ hchart.2.1 hLogP hJP (by norm_num : 3 ≤ 3) V hVJ
    have hp := hseg V hV
    have H := hL.2.2.1 _ hp
    change |((partialV P)^[3] (fun p => Real.log (O p))) (uEnd,V)| ≤
      CL*(T^(3*c^2+3)+W^(n-2)*Z^(-(1 : ℝ)/2)+W^(n-3)*T^(-(1 : ℝ)/2)) at H
    rw [← hj,← Real.rpow_natCast W (n-2),← Real.rpow_natCast W (n-3),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 3 ≤ n)] at H
    have hcurve := matching_curve_power hn hc hΛ hp
    change W^(2*(n : ℝ)) = Riid288.curveK c Λ*Z^(c^2+2) at hcurve
    rw [hKC] at hcurve
    have hZ : 0 < Z := by
      by_contra! h
      have hz : Z = 0 := le_antisymm h (abs_nonneg _)
      rw [hz,Real.zero_rpow (by positivity : c^2+2 ≠ 0),mul_zero] at hcurve
      exact (Real.rpow_pos_of_pos hW _).ne' hcurve
    have hexp : (c^2+2)*(-(1/(2*(c^2+2)))) = -(1 : ℝ)/2 := by field_simp
    have eq : Z^(-(1 : ℝ)/2) = K^(1/(2*(q+2)))*W^(-(n : ℝ)/(c^2+2)) := by
      have power := congrArg (fun x : ℝ => x^(-(1/(2*(c^2+2))))) hcurve
      change (W^(2*(n : ℝ)))^(-(1/(2*(c^2+2)))) =
        (K*Z^(c^2+2))^(-(1/(2*(c^2+2)))) at power
      rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hZ.le,hexp,
        ← Real.rpow_mul hW.le] at power
      have ee : 2*(n : ℝ)*(-(1/(2*(c^2+2)))) = -(n : ℝ)/(c^2+2) := by field_simp
      rw [ee] at power
      have hk : K^(-(1/(2*(c^2+2))))*K^(1/(2*(q+2))) = 1 := by
        rw [hc,← Real.rpow_add hK,neg_add_cancel,Real.rpow_zero]
      calc
        _ = (K^(-(1/(2*(c^2+2))))*Z^(-(1 : ℝ)/2))*K^(1/(2*(q+2))) := by
          rw [mul_right_comm,hk,one_mul]
        _ = _ := by rw [← power,mul_comm]
    rw [eq] at H
    calc
      _ ≤ CL*(T^(3*c^2+3)+W^((n : ℝ)-2)*(K^(1/(2*(q+2)))*W^(-(n : ℝ)/(c^2+2)))+
          W^((n : ℝ)-3)*T^(-(1 : ℝ)/2)) := by simpa only [Nat.cast_ofNat] using H
      _ = CL*T^(3*c^2+3)+(CL*K^(1/(2*(q+2))))*W^((n : ℝ)-2-(n : ℝ)/(c^2+2))+
          CL*(W^((n : ℝ)-3)*T^(-(1 : ℝ)/2)) := by
        rw [sub_eq_add_neg ((n : ℝ)-2) ((n : ℝ)/(c^2+2)),Real.rpow_add hW,neg_div]
        ring
      _ ≤ C*T^(3*c^2+3)+C*W^((n : ℝ)-2-(n : ℝ)/(c^2+2))+
          C*(W^((n : ℝ)-3)*T^(-(1 : ℝ)/2)) := by
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hL1 (Real.rpow_nonneg hT.le _))
          (mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg hW.le _)))
          (mul_le_mul_of_nonneg_right hL1
            (mul_nonneg (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hT.le _)))
      _ = _ := by dsimp only [W]; ring
  have hExp : (0 : ℝ) ≤ (n : ℝ)-2-(n : ℝ)/(c^2+2) := by
    have hc0 := (Phia285.canonicalParameter_bounds hn hc).1
    have h := mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith) (show 0 ≤ c^2+1 by positivity)
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [h,hc0]
  have hcon : ContinuousOn (fun V => |iteratedDerivWithin 3 L I V|) (Icc mid 0) :=
    (hLog.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) (uniqueDiffOn_Icc E.hVCV0)).abs.mono
      (Icc_subset_Icc hleft hV0)
  have hpw (s : ℝ) (hs : 0 ≤ s) : Continuous (fun x : ℝ => |x|^s) :=
    continuous_abs.rpow_const (fun _ => Or.inr hs)
  have hWeight : Continuous (fun V : ℝ =>
      C*(T^(3*c^2+3)+|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))+
        |V|^((n : ℝ)-3)*T^(-(1 : ℝ)/2))) :=
    ((continuous_const.add (hpw _ hExp)).add ((hpw _ (by linarith [hnR])).mul
      continuous_const)).const_mul C
  have hcl : closure (Ico mid 0) = Icc mid 0 := closure_Ico hmid.ne
  intro V hV
  exact le_on_closure hneg (hcl.symm ▸ hcon) hWeight.continuousOn (hcl.symm ▸ hV)

end CriticalCollapse.RrChainD
