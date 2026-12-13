module

public import CriticalCollapse.Proofs.RrChainD.ActualBulkTransfer
public import CriticalCollapse.Proofs.RrChainD.PhysicalIncomingZeroOrder
public import CriticalCollapse.Proofs.RrChainD.ActualStripEdgeBounds
public import CriticalCollapse.Proofs.RrChainD.JUniformFamily

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC DoubleNull

/-- STRIP2-CLOSE §§4–5 and STRIP2J-CLOSE §2. On a closed physical strip,
transfer the zeroth-order geometry and the incoming scalar bound to the
renormalized chart, then apply the closed-strip derivative estimates.
The outgoing jets come from the prescribed data. -/
theorem strip2GJ_fromPhysicalIncoming {n : ℕ} {c Λ C_N : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (hCN : 0 ≤ C_N) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ), ∃ CJ ≥ (1 : ℝ), ∃ CK > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ eps
      let _v := epsilonSeam c Λ eps
      let t := uEps eps
      let G := strip2 uIn t vE
      let gEnd := fun V => E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V)
      let vaEnd := fun V => partialV E.domain E.radius (t,V)
      let a := (cEps c eps)^2
      let ga := stripGammaA Λ a t gEnd
      let va := stripDvRA Λ a t gEnd vaEnd
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.phi (t,V) = D.phi (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc vE 0, V < 0 →
        E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t,
        |partialU G E.phiEps (u,vE)| ≤ C_N*|u|^(-1 : ℝ) ∧
        |E.radiusEps (u,vE)-|u|/2| ≤ C_N*|u|^(c^2+2) ∧
        |partialU G E.radiusEps (u,vE)+1/2| ≤ C_N*|u|^2) →
      (∀ p ∈ G,
        0 < partialV E.domainEps E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV E.domainEps E.radiusEps p/va p)| ≤ 1/2) →
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
    (ContDiffOn ℝ 3 φw (Dw) ∧
      ContDiffOn ℝ 3 Lw (Dw) ∧
      ContDiffOn ℝ 4 rw (Dw) ∧
      ∀ p ∈ Dw,
        CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
        partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
        (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
        |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
        |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(2*m-3)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) ∧
        |partialU (Dw) φw p| ≤ CG*|p.1|^(-1 : ℝ)) ∧
      (∀ p ∈ Dw,
        |partialV (Dw) (partialV (Dw) (partialV (Dw) Lw)) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(3*a0+3)+|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) (partialV (Dw) rw))) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(4*a0+5)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)+
            (|p.1|^(a0+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        ∀ epsA : ℝ, 0 < epsA → epsA ≤ eps →
          |partialV Dw (partialV Dw (partialV Dw Lw)) p| +
          |partialV Dw (partialV Dw (partialV Dw (partialV Dw rw))) p| ≤
            CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ∧
          CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ≤ CK*(2 : ℝ)^(4/(7*epsA))) := by
  obtain ⟨UZ,hUZ,_,eZ,heZ,heZ1,BZ,hBZ,B0,hB0,zRows⟩ :=
    strip2Z0_fromPhysicalIncoming hn hΛ hc hCN
  let CZ := max (2*BZ) (max (4*BZ^2)
    (max (2*BZ*(2+B0)) (BZ+|Λ|/2*(4*BZ^2)*(1/2+2*BZ*(2+B0)))))
  have hCZ : 1 ≤ CZ := (by linarith only [hBZ] : 1 ≤ 2*BZ).trans (le_max_left _ _)
  obtain ⟨UW,hUW,B,hB,wRows⟩ := strip2G_actualJacobianComparisons n hn Λ hΛ
  obtain ⟨UE,hUE,hUE1,eE,heE,heE1,K,hK,CE,hCE,eRows⟩ :=
    strip2GJ_actualStripEdgeBounds n hn Λ hΛ A hA
  let m : ℝ := n
  let L := 4*(B*CZ*B^(2*m-1))
  let C := max (max CE C_N) L
  have hCEC : CE ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCNC : C_N ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := hCE.trans hCEC
  have hCZ0 := one_pos.trans_le hCZ
  have hm : 4 ≤ m := by
    change (4 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hm1 : 0 ≤ 2*m-1 := by linarith
  have hc0 := (rrP_sourceParameterBounds hn hc).1
  have ha : (3 : ℝ)/4 ≤ c^2 := by linarith only [hc0]
  have hd : 0 ≤ (1 : ℝ)/(4*m-2) := div_nonneg zero_le_one (by linarith)
  obtain ⟨UG,hUG,_,CG,hCG,gRows⟩ :=
    strip2G_uniformAnalyticClosure (Λ := Λ) ha hm hK hC
  obtain ⟨UJ,hUJ,_,CJ,hCJ,jRows⟩ :=
    strip2J_uniformAnalyticClosure (Λ := Λ) ha hm hK hC hd
  let U := min (1/2) (min UZ (min UW (min UE (min UG (min UJ (4*CZ)⁻¹)))))
  let e := min (eZ/2) eE
  have hU0 : 0 < U := lt_min (by norm_num) (lt_min hUZ (lt_min hUW
    (lt_min hUE (lt_min hUG (lt_min hUJ (by positivity))))))
  have hU1 : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,hU0,hU1.trans (by norm_num),e,lt_min (half_pos heZ) heE,
    (min_le_left _ _).trans ((half_le_self heZ.le).trans heZ1),CG,hCG,CJ,hCJ,8*CJ,by positivity,?_⟩
  intro uIn huIn eps he heB he1 V0 hV0 D E S vE v t G gEnd vaEnd a ga va
    hD hCenter hR hCurve hF hO hcover hN hLogs a0 m' T γ w wE fi Dw Ωw rw φw Lw
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hu1 : -1 < uIn := by linarith only [huIn.1,hU1]
  have hu : uIn < t := ((bn01_between_iff huIn.2 hu1 he).mpr he1).1
  have hVC : vE < 0 := (rrP_actualVSeamUnit D E he).1
  have hAll := huAbs
  simp only [U, le_min_iff] at hAll
  obtain ⟨_,hUZ',hUW',hUE',hUG',hUJ',hSmall⟩ := hAll
  have admissible {V : ℝ} (hV : |uIn| ≤ V) : uIn ∈ Ico (-V) 0 := by
    refine ⟨?_,huIn.2⟩
    rw [abs_of_neg huIn.2] at hV
    linarith only [hV]
  have eZ' : eps < eZ := (heB.trans (min_le_left _ _)).trans_lt (half_lt_self heZ)
  have eE' := heB.trans (min_le_right (eZ/2) eE)
  have hUniq := strip2_uniqueDiffOn hu hVC
  have hRestr := Model2.isDoubleNullSolution_mono E.solutionEps hcover hUniq
  have hvJet (p : ℝ × ℝ) (hp : p ∈ G) :
      partialV G E.radiusEps p = partialV E.domainEps E.radiusEps p :=
    Model2.partialV_subset hcover hUniq hp
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  have huJet (p : ℝ × ℝ) (hp : p ∈ G) :
      partialU G E.radiusEps p = partialU E.domainEps E.radiusEps p :=
    Model2.partialU_subset hcover hUniq hp
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  let E0 : NonCollapsingExteriorData D v vE 0 :=
    { E with
      hVCV0 := hVC
      cone := fun x hx => E.cone x (Icc_subset_Icc le_rfl hV0 hx)
      coneEps := fun x hx => E.coneEps x (Icc_subset_Icc le_rfl hV0 hx)
      radius_data := fun x hx => E.radius_data x (Icc_subset_Icc le_rfl hV0 hx)
      scalar_data := fun x hx => E.scalar_data x (Icc_subset_Icc le_rfl hV0 hx)
      dRadius_pos := fun x hx => E.dRadius_pos x (Icc_subset_Icc le_rfl hV0 hx) }
  have hBulk0 := zRows uIn (admissible hUZ') eps he eZ' he1 hu.le D E0
    hD hCenter hR hO uIn ⟨le_rfl,hu⟩ E.OmegaEpsSq E.radiusEps E.phiEps hRestr
    (fun u h => (hN u h).2)
    (fun p hp => by
      change 0 < partialV G E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV G E.radiusEps p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV G E.radiusEps p/va p)| ≤ 1/2
      rw [hvJet p hp]
      exact hLogs p hp)
  have hBulk (p : ℝ × ℝ) (hp : p ∈ G) :
      CZ⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*m-1)) ≤ partialV E.domainEps E.radiusEps p ∧
      partialV E.domainEps E.radiusEps p ≤ CZ*(|p.1|^(c^2+2)+|p.2|^(2*m-1)) ∧
      CZ⁻¹*|p.1|^(c^2) ≤ E.OmegaEpsSq p ∧ E.OmegaEpsSq p ≤ CZ*|p.1|^(c^2) ∧
      |E.radiusEps p-|p.1|/2| ≤ CZ*|p.1|^(c^2+2) ∧
      |partialU E.domainEps E.radiusEps p+1/2| ≤ CZ*|p.1|^(c^2+1) := by
    obtain ⟨hL,hRv,_,_,hOL,hOR,hErr,hErrU⟩ := hBulk0 p hp
    rw [hvJet p hp] at hL hRv
    rw [huJet p hp] at hErrU
    have h1 : 2*BZ ≤ CZ := le_max_left _ _
    have hRest := le_max_right (2*BZ) (max (4*BZ^2)
      (max (2*BZ*(2+B0)) (BZ+|Λ|/2*(4*BZ^2)*(1/2+2*BZ*(2+B0)))))
    have h2 : 4*BZ^2 ≤ CZ := (le_max_left _ _).trans hRest
    have h3 : 2*BZ*(2+B0) ≤ CZ := (le_max_left _ _).trans ((le_max_right _ _).trans hRest)
    have h4 : BZ+|Λ|/2*(4*BZ^2)*(1/2+2*BZ*(2+B0)) ≤ CZ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hRest)
    have up {x y z : ℝ} (hz : 0 ≤ z) (hxy : x ≤ y) : x*z ≤ y*z :=
      mul_le_mul_of_nonneg_right hxy hz
    have low {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
        y⁻¹*z ≤ z/x := by
      rw [div_eq_mul_inv,mul_comm z]
      exact up hz (inv_anti₀ hx hxy)
    exact ⟨(low (by positivity) h1 (by positivity)).trans hL,
      hRv.trans (up (by positivity) h1),
      (low (by positivity) h2 (by positivity)).trans hOL,
      hOR.trans (up (by positivity) h2),hErr.trans (up (by positivity) h3),
      hErrU.trans (up (by positivity) h4)⟩
  have hCompare := wRows c eps uIn V0 hc he (eZ'.trans_le (heZ1.trans (by norm_num)))
    (admissible hUW') hu.le hV0 D E hD hCenter hR hO
  obtain ⟨hw,hW1,hWidth,hWidthPow,hSol,hEdges⟩ :=
    eRows c hc uIn (admissible hUE') eps ⟨he,eE'⟩ hu V0 hV0 D E
      hD hCenter hCurve hR hF hO hcover
  obtain ⟨hL,hChartBulk⟩ := strip2G_actualBulkRows E hu hVC hV0 hcover
    (show 0 ≤ c^2 by positivity) hm1 hB hCZ hSmall hCompare hBulk
  have hInv := inv_anti₀ (one_pos.trans_le hL) (le_max_right (max CE C_N) L)
  have up {b x y : ℝ} (hb : b ≤ C) (hy : 0 ≤ y) (hx : x ≤ b*y) : x ≤ C*y :=
    hx.trans (mul_le_mul_of_nonneg_right hb hy)
  have hRad (p : ℝ × ℝ) (hp : p ∈ Dw) : |p.1| ≤ C*rw p := by
    have hPos := lt_of_lt_of_le (abs_pos.mpr (hp.2.1.trans_lt (uEps_neg he)).ne)
      (hChartBulk p hp).1
    have hr0 : 0 ≤ rw p :=
      ((mul_pos_iff.mp hPos).resolve_right (fun h => (one_pos.trans_le hL).not_gt h.1)).2.le
    exact up (le_max_right _ _) hr0 (hChartBulk p hp).1
  have hTangential (u : ℝ) (hu' : u ∈ Icc uIn t) :
      |partialU Dw φw (u,wE)| ≤ C*|u|^(-1 : ℝ) := by
    have hEq : partialU Dw φw (u,wE) = partialU E.domainEps E.phiEps (u,vE) :=
      (strip2G_actualChartTangential (a := c^2) E hu hVC hV0 hcover).2 u hu'
    rw [hEq]
    have hp : (u,vE) ∈ G := ⟨hu'.1,hu'.2,le_rfl,hVC.le⟩
    rw [← Model2.partialU_subset hcover hUniq hp
      (E.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) (u,vE) (hcover hp))]
    exact up hCNC (by positivity) (hN u hu').1
  have hEdge1 (y : ℝ) (hy : y ∈ Icc wE 0) := up hCEC
    (by positivity) (hEdges y hy).2.2.2.1
  have hEdge2 (y : ℝ) (hy : y ∈ Icc wE 0) := up hCEC
    (by positivity) (hEdges y hy).2.2.2.2.1
  have hEdge3 (y : ℝ) (hy : y ∈ Icc wE 0) := up hCEC
    (by positivity) (hEdges y hy).2.2.2.2.2.1
  have hLapse1 (y : ℝ) (hy : y ∈ Icc wE 0) := up hCEC
    (by positivity) (hEdges y hy).2.2.2.2.2.2.1
  have hLapse2 (y : ℝ) (hy : y ∈ Icc wE 0) := up hCEC
    (by positivity) (hEdges y hy).2.2.2.2.2.2.2.1
  have hLapse3 (y : ℝ) (hy : y ∈ Icc wE 0) := up hCEC
    (by positivity) (hEdges y hy).2.2.2.2.2.2.2.2
  have hSize (p : ℝ × ℝ) (hp : p ∈ Dw) := up (le_max_right (max CE C_N) L) (abs_nonneg _)
    (hChartBulk p hp).2.1
  have hRu (p : ℝ × ℝ) (hp : p ∈ Dw) := (hChartBulk p hp).2.2.1.trans (le_max_right (max CE C_N) L)
  have hRvLo (p : ℝ × ℝ) (hp : p ∈ Dw) :=
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hChartBulk p hp).2.2.2.1
  have hRvHi (p : ℝ × ℝ) (hp : p ∈ Dw) := up (le_max_right (max CE C_N) L) (by positivity)
    (hChartBulk p hp).2.2.2.2.1
  have hΩLo (p : ℝ × ℝ) (hp : p ∈ Dw) :=
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hChartBulk p hp).2.2.2.2.2.1
  have hΩHi (p : ℝ × ℝ) (hp : p ∈ Dw) := up (le_max_right (max CE C_N) L) (by positivity)
    (hChartBulk p hp).2.2.2.2.2.2
  have hG := gRows hu (uEps_neg he) hw hUG' hW1 hSol hWidth hWidthPow
    hRad hSize hRu hRvLo hRvHi hΩLo hΩHi hEdge1 hEdge2 hEdge3 hLapse1 hLapse2 hTangential
  obtain ⟨_,_,_,hJ⟩ := jRows hu (uEps_neg he) hw hUJ' hW1 hSol hWidth hWidthPow
    hRad hSize hRu hRvLo hRvHi hΩLo hΩHi hEdge1 hEdge2 hEdge3 hLapse1 hLapse2 hTangential
    (by intro y hy; simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, mul_assoc]
      using hLapse3 y hy)
  refine ⟨hG,?_⟩
  intro p hp
  refine ⟨(hJ p hp).1,(hJ p hp).2,?_⟩
  intro epsA heA heAE
  have hpU : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.2.1.trans_lt (uEps_neg he))]
    linarith only [hp.1,huIn.1,hU1]
  have hpW : |p.2| ≤ 1 := by
    rw [abs_of_nonpos hp.2.2.2]
    rw [abs_of_neg hw] at hW1
    linarith only [hp.2.2.1,hW1]
  exact Rrx294.strip2J_compactBound_of_weighted hn hc0 heA heAE (abs_nonneg _) hpU
    (abs_nonneg _) hpW (by linarith only [hCJ])
    (by simpa only [neg_div] using (hJ p hp).1)
    (by simpa only [neg_div] using (hJ p hp).2)

end CriticalCollapse.RrChainD
