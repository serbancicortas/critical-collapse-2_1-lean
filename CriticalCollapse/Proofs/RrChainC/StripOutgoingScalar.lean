module

public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource
public import CriticalCollapse.Proofs.RrChainC.DTRegionIUniform
public import CriticalCollapse.Proofs.B0x287.Radius

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem GammaCe Rrx294 RrChainA Ria279 B0

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.2): the actual outgoing
scalar datum satisfies the uniform first-derivative bound on the closed
negative strip interval. Region I supplies the overlap, and the landed
Region II scalar theorem supplies the remaining negative points. The
curve-data constant is a standing parameter. -/
theorem strip2B_outgoingScalar_of_curveData (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.phi (uEps eps,V) = D.phi (Eiib299.chartW n (uEps eps,V))) →
      ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
        |partialV E.domainEps E.phiEps (uEps eps,V)| ≤
          C*(|uEps eps|^(c^2+1)+|V|^((n : ℝ)-1)*|uEps eps|^(-(1/2 : ℝ))) := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := strip2Dt_regionIJets n hn Λ hΛ
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UII,hUII,CII,hCII,HII⟩ :=
    RiiOwnerB.dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := RiiOwnerB.globalBootstrap_of_centerData n hn Λ hΛ A hA
  let U := min (min UI UR) (min UII UG)
  let C := CI+CII
  refine ⟨U,lt_min (lt_min hUI hUR) (lt_min hUII hUG),C,add_pos hCI hCII,?_⟩
  intro c hc uIn huIn eps he he1 hu V0 hV0 D E S hSol hData hCurve hScalar
  have cut (Q : ℝ) (hQ : U ≤ Q) : uIn ∈ Ico (-Q) 0 :=
    ⟨by linarith only [huIn.1,hQ],huIn.2⟩
  have huI := cut UI ((min_le_left _ _).trans (min_le_left _ _))
  have huR := cut UR ((min_le_left _ _).trans (min_le_right _ _))
  have huII := cut UII ((min_le_right _ _).trans (min_le_left _ _))
  have huG := cut UG ((min_le_right _ _).trans (min_le_right _ _))
  have hn1 : 1 ≤ n := by omega
  have hEnd := uEps_neg he
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hcurve0 := Riixi300.xi_vCurve_neg_of_neg hcne hΛ hEnd
  have hRID : regionI c Λ uIn ⊆ S := fun p hp =>
    ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
      (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  have hRI := HR c hc uIn huR S D.OmegaSq D.radius D.phi hRID hSol
  have hRIData := RiiOwnerB.centerData_restrict hSol hRI.2.1 hRID hData
  have hGeo := HG c hc uIn huG D.OmegaSq D.radius D.phi hSol hData hCurve
  have hChart := RiiOwnerB.regionII_source_chart_solution hn1 2 hGeo.2.2.1
  have Hscalar := HII c hc uIn huII D.OmegaSq D.radius D.phi hSol hData hCurve
  let VC := epsilonVSeam n c Λ eps
  let q := inverseOutgoingChart n
  let P := regionIIV n c Λ uIn
  let F : ℝ × ℝ → ℝ := fun p => D.phi (Eiib299.chartW n p)
  let weight := fun V : ℝ => |uEps eps|^(c^2+1)+|V|^((n : ℝ)-1)*|uEps eps|^(-(1/2 : ℝ))
  have hVC : VC < 0 := (rrP_actualVSeamUnit D E he).1
  have hq0 : epsilonSeam c Λ eps = q VC := rr651_inverseSeam hn1 E.hvC.2
  have hqmono : MonotoneOn q (Iic 0) := by
    intro x hx y hy hxy
    change -(-x)^(2*n) ≤ -(-y)^(2*n)
    exact neg_le_neg (pow_le_pow_left₀ (neg_nonneg.mpr hy) (neg_le_neg hxy) _)
  have hMap : ∀ V ∈ Ico VC 0, (uEps eps,q V) ∈ S := by
    intro V hV
    refine ⟨hu,E.hvC.1.trans (hq0.trans_le (hqmono hVC.le hV.2.le hV.1)),?_⟩
    change -(-V)^(2*n) < 0
    exact neg_neg_of_pos (pow_pos (neg_pos.mpr hV.2) _)
  have hChartData {V : ℝ} (hV : V ∈ Ico VC 0) :
      E.phi (uEps eps,V) = D.phi (uEps eps,q V) := by
    simpa only [Eiib299.chartW,q,inverseOutgoingChart,abs_of_neg hV.2] using
      hScalar V (Ico_subset_Icc_self hV) hV.2
  have hOnNeg : ∀ V ∈ Ico VC 0, |partialV E.domain E.phi (uEps eps,V)| ≤ C*weight V := by
    intro V hV
    obtain ⟨_,hbase,hqneg⟩ := hMap V hV
    by_cases hside : vCurve c Λ (uEps eps) ≤ q V
    · have hp : (uEps eps,V) ∈ P := by
        refine ⟨(uEps eps,q V),⟨hu,hEnd,hside,hqneg⟩,Prod.ext rfl ?_⟩
        change coordV n (q V) = V
        rw [show q = inverseOutgoingChart n from rfl,inverseOutgoingChart_eq_b0vOfV]
        exact b0Vchart_b0vOfV hn1 hV.2
      let b := V/2
      have hb : b < 0 := by dsimp [b]; linarith only [hV.2]
      have hVb : V < b := by dsimp [b]; linarith only [hV.2]
      have hPV := (RiiOwnerB.regionIIV_vertical hn1 hp).1
      have hseg : ∀ y ∈ Icc V b, (uEps eps,y) ∈ P := fun y hy =>
        (SmallB151.regionIIV_iff hn1 c Λ uIn _).mpr ⟨hu,hEnd,hPV.trans hy.1,hy.2.trans_lt hb⟩
      have hsegE : ∀ y ∈ Icc V b, (uEps eps,y) ∈ E.domain := fun y hy =>
        E.cone y ⟨hV.1.trans hy.1,(hy.2.trans_lt hb).le.trans hV0⟩
      have heq : partialV E.domain E.phi (uEps eps,V) = partialV P F (uEps eps,V) := by
        simpa only [one_mul] using partialV_eq_of_scaled_cone_data (c := 1) hVb hseg hsegE
          (hChart.2.2.2.2.1.differentiableOn (by norm_num))
          (E.solution.2.2.2.2.1.differentiableOn (by norm_num))
          (fun y hy => by
            rw [one_mul]
            exact hScalar y ⟨hV.1.trans hy.1,(hy.2.trans_lt hb).le⟩ (hy.2.trans_lt hb))
          (left_mem_Icc.mpr hVb.le)
      rw [heq]
      have hh := (Hscalar.2.1 _ hp).1
      change |partialV P F (uEps eps,V)| ≤ CII *
        (|V|^((n : ℝ)-1)*|uEps eps|^(-(1/2 : ℝ))+|uEps eps|^(c^2+1)) at hh
      rw [add_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCI.le) (by positivity))
    · let b := b0Vchart n (vCurve c Λ (uEps eps))
      have hb : b < 0 := b0Vchart_neg hcurve0
      have hqV : b0Vchart n (q V) = V := by
        rw [show q = inverseOutgoingChart n from rfl,inverseOutgoingChart_eq_b0vOfV]
        exact b0Vchart_b0vOfV hn1 hV.2
      have hVb : V < b := hqV ▸ (b0Vchart_lt_iff hn1 hqneg hcurve0).mpr (lt_of_not_ge hside)
      have hqb : q b = vCurve c Λ (uEps eps) := by
        rw [show q = inverseOutgoingChart n from rfl,inverseOutgoingChart_eq_b0vOfV]
        exact B0x287.b0vOfV_b0Vchart hn hcurve0
      have hseg (y : ℝ) (hy : y ∈ Icc V b) : y ∈ Ico VC 0 :=
        ⟨hV.1.trans hy.1,hy.2.trans_lt hb⟩
      have hsegI (y : ℝ) (hy : y ∈ Icc V b) : (uEps eps,q y) ∈ regionI c Λ uIn :=
        ⟨hu,hEnd,(hMap y (hseg y hy)).2.1,(hqmono (hseg y hy).2.le hb.le hy.2).trans_eq hqb⟩
      have H := HI c hc uIn huI D.OmegaSq D.radius D.phi hRI hRIData
        (uEps eps) V b (fun y => D.radius (uEps eps,q y)) (fun y => E.phi (uEps eps,y))
        hVb hb hsegI
      have hsegE : ∀ y ∈ Icc V b, (uEps eps,y) ∈ E.domain :=
        fun y hy => E.cone y ⟨(hseg y hy).1,(hseg y hy).2.le.trans hV0⟩
      have hD := trace_hasDerivWithinAt hsegE
        (E.solution.2.2.2.2.1.differentiableOn (by norm_num) _
          (hsegE V (left_mem_Icc.mpr hVb.le)))
      have heq := hD.derivWithin (uniqueDiffOn_Icc hVb V (left_mem_Icc.mpr hVb.le))
      have hbound := (H
        (fun _ _ => rfl)
        (fun y hy => hChartData (hseg y hy)) V (left_mem_Icc.mpr hVb.le)).2.2.2.1
      rw [iteratedDerivWithin_succ,iteratedDerivWithin_zero,heq] at hbound
      calc
        _ ≤ CI*|V|^((n : ℝ)-1)*|uEps eps|^(-(1/2 : ℝ)) := by simpa only [neg_div] using hbound
        _ ≤ C*weight V := by
          rw [mul_assoc]
          exact mul_le_mul (le_add_of_nonneg_right hCII.le)
            (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
            (by positivity) (add_pos hCI hCII).le
  have hclose : closure (Ico VC 0) = Icc VC 0 := closure_Ico hVC.ne
  have htrace : MapsTo (fun V : ℝ => (uEps eps,V)) (Icc VC 0) E.domain :=
    fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩
  have hcont : ContinuousOn (fun V => |partialV E.domain E.phi (uEps eps,V)|) (Icc VC 0) :=
    ((DoubleNull.contDiffOn_partialV (n := 1) (E.solution.2.2.2.2.1.of_le (by norm_num))
      E.solution.2.1).continuousOn.comp (by fun_prop) htrace).abs
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 0 ≤ (n : ℝ)-1 := by linarith only [hnR]
  have hweight : ContinuousOn weight (Icc VC 0) :=
    continuousOn_const.add ((continuous_abs.continuousOn.rpow_const
      (fun _ _ => Or.inr hexp)).mul continuousOn_const)
  intro V hV
  have hb := le_on_closure hOnNeg (hclose.symm ▸ hcont) (hclose.symm ▸ hweight.const_mul C) (hclose.symm ▸ hV)
  rw [E.dPhi_eq ⟨hV.1,hV.2.trans hV0⟩,abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he])).trans hb

end CriticalCollapse.RrChainC
