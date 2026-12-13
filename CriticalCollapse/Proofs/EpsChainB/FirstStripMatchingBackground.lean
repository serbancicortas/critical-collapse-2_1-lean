module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveJets
public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull Elem NCData Rrx294 RrChainA Ri211 Riabc272
  GammaCe CentreExt Geom LocRi191 MiscBGB Gcc258 B0 B0x287 RrChainB RrChainC BnChainA

/-- RR-64-A and RR-F1-T2 (RR-64A-CLOSE §1.3). The reference matching
development and the standing background have the same prescribed radius,
outgoing radius derivative and scalar on the entire initial cone segment. -/
theorem firstStrip_matchingBackgroundTrace {n : ℕ} {Λ uIn a b eps : ℝ}
    (hΛ : Λ < 0) (hb : b < 0)
    (D : NonCollapsingSolutionData a b eps Λ)
    (hD : D.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0/4) uIn)
    (hCentreD : HasCenterData D.domain (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ)
    (hc : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ) :
    ∀ v ∈ Icc a b,
      D.radiusEps (a,v) = r (a,v) ∧ D.phiEps (a,v) = (1-eps)*φ (a,v) ∧
      partialV D.domain D.radius (a,v) = partialV (b0D uIn) r (a,v) := by
  have ha : uIn ≤ a := by
    have hp := D.cone a ⟨le_rfl,D.hab.le⟩
    rw [hD] at hp
    exact hp.1
  have hCone (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ b0D uIn :=
    ⟨ha,hv.1,hv.2.trans_lt hb⟩
  have hPos {S : Set (ℝ × ℝ)} {O R P : ℝ × ℝ → ℝ}
      (h : HasCenterData S (phiCenterLog (b0c n)) O R P)
      (q : ℝ × ℝ) (hq : q ∈ S) (hlt : q.1 < q.2) : 0 < R q :=
    lt_of_le_of_ne (h.1 q hq).1 (fun he => hlt.ne ((h.1 q hq).2.mp he.symm))
  have hDiag {S : Set (ℝ × ℝ)} {O R P : ℝ × ℝ → ℝ}
      (h : HasCenterData S (phiCenterLog (b0c n)) O R P)
      (t : ℝ) (ht : (t,t) ∈ S) :
      R (t,t) = 0 ∧ partialV S R (t,t) = 1/2 ∧ O (t,t) = 1 ∧
        P (t,t) = phiCenterLog (b0c n) t := by
    have hd := h.2 (t,t) ht rfl
    exact ⟨(h.1 (t,t) ht).2.mpr rfl,hd.1,hd.2.2.2.2.1,hd.2.1⟩
  have hEq (v : ℝ) (hv : v ∈ Icc a b) :
      D.OmegaSq (a,v) = Ω (a,v) ∧ D.radius (a,v) = r (a,v) ∧
        D.phi (a,v) = φ (a,v) := by
    have hp := D.cone v hv
    rw [hD] at hp
    have hTri : centreTriangle a v ⊆ D.domain := by
      rw [hD]
      exact riaEs_region_triangle (sq_nonneg _) (div_pos (rrP_curveCoefficient_pos hΛ)
        (by norm_num)) hp
    have hTri' : centreTriangle a v ⊆ b0D uIn :=
      fun q hq => ⟨ha.trans hq.1,hq.2.1,hq.2.2.trans_lt (hv.2.trans_lt hb)⟩
    exact gtContC_compareAt hΛ D.solution hs hv.1 hTri hTri'
      (hPos hCentreD) (hPos hc)
      (fun t ht => hDiag hCentreD t (hTri ⟨ht.1,le_rfl,ht.2⟩))
      (fun t ht => hDiag hc t (hTri' ⟨ht.1,le_rfl,ht.2⟩))
  intro v hv
  have h := hEq v hv
  have hd := trace_hasDerivWithinAt D.cone
    (D.solution.2.2.2.1.differentiableOn (by norm_num) _ (D.cone v hv))
  have hr := trace_hasDerivWithinAt hCone
    (hs.2.2.2.1.differentiableOn (by norm_num) _ (hCone v hv))
  exact ⟨(D.radius_data v hv).trans h.2.1,
    (D.scalar_data v hv).trans (congrArg (fun f => (1-eps)*f) h.2.2),
    (uniqueDiffOn_Icc D.hab v hv).eq_deriv _ hd
      (hr.congr_of_mem (fun x hx => (hEq x hx).2.1) hv)⟩

/-- RR-F1-T2, matching boundary of the corrected first-strip estimates.
The outgoing radius, scalar and lapse estimates apply to the prescribed
development in the chart built from the standing background radius.
The derivatives at the anomaly seam use the closed left fibre. -/
theorem firstStrip_matchingJetsOnPrescribedDevelopment {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let a := uEps eps
      let b := epsilonSeam c Λ eps
      let ce := cEps c eps
      let m := firstStripIndex c eps
      let G := regionIEps uIn a c Λ eps
      ∀ {Ω r φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ →
      ∀ {X : ℝ} {Ωdata rdata φdata : ℝ × ℝ → ℝ}
        (M : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X)
          centerLine (phiCenterLog ce) Ωdata rdata φdata),
      IsDoubleNullSolution 3 Λ G M.lapse M.radius M.scalar →
      HasCenterData G (phiCenterLog ce) M.lapse M.radius M.scalar →
      (∀ v ∈ Icc a b, M.radius (a,v) = r (a,v) ∧ M.scalar (a,v) = (1-eps)*φ (a,v)) →
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let v := outgoingPowerInverse m
      let H := fun t => eps*(2-eps)*Real.log (2*partialV (b0D uIn) r (a,t))
      let E := fun t => if Q a < t then H (v t) else H (v (Q a))
      let F := renormalizedV E (Q b)
      ∀ u ∈ Icc uIn a,
        let p := (u,vCurveEps c Λ eps u)
        let l := if a < p.2 then a else u
        let V := Q p.2
        let J := Icc (Q l) V
        let K := Icc (F (Q l)) (F V)
        let w := Function.invFunOn F J
        let L := fun t => Real.log ((2*m*|t|^(2*m-1)*M.lapse (u,v t))*Real.exp (-E t))
        let R := fun t => M.radius (u,v t)
        let P := fun t => M.scalar (u,v t)
        let T := |u|
        let W := |V|
        let lead := 4*ce^2*iteratedDerivWithin 3
          (fun t => Real.log (1+|t|^m*T^(-1/2:ℝ))) J V
        p ∈ G ∧
        |derivWithin (L ∘ w) K (F V)| ≤ C*T^(-1/2:ℝ)*W^(m-1) ∧
        |iteratedDerivWithin 2 L J V| ≤ C*T^(-1/2:ℝ)*W^(m-2) ∧
        |iteratedDerivWithin 3 L J V-lead| ≤ C*W^(m-2) ∧
        |iteratedDerivWithin 3 (L ∘ w) K (F V)-Real.exp (-3*E V)*lead| ≤
          C*T^(-1/2:ℝ)*W^(m-2) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (R ∘ w) K (F V)| ≤ C*W^(2*m-j) ∧
          Real.sqrt (M.radius p)*|iteratedDerivWithin j (P ∘ w) K (F V)| ≤ C*W^(m-j)) := by
  obtain ⟨U₀,hU₀,e₀,he₀,C,hC,Hrow⟩ := rrF1T2_matchingCurveJets hn hΛ 1 ⟨one_pos,le_rfl⟩
  obtain ⟨_,_,Hchart⟩ := rrF1T2_matchingCurveChartFibre hn hΛ
  let A := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps
    (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)
  let U₁ := min (rr63RegionICutoff hn hΛ) (min 1 A)
  let e₁ := min (1/16:ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  have hA : 0 < A := (rr64A_sourceCurveCutoff hn hΛ).1
  have hU₁ : 0 < U₁ := lt_min
    (Classical.choose_spec (rrF1ChDef_uniformRegionIAnomaly hn hΛ)).1 (lt_min one_pos hA)
  have he₁ : 0 < e₁ := by dsimp [e₁]; positivity
  refine ⟨min U₀ U₁,lt_min hU₀ hU₁,min e₀ e₁,lt_min he₀ he₁,C,hC,?_⟩
  intro uIn huIn eps he c a b ce m G Ω r φ hs hc X Ωdata rdata φdata M hSolM hCentre hTrace
  have hU₀' : uIn ∈ Ico (-U₀) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1,huIn.2⟩
  have hU₁' : uIn ∈ Ico (-U₁) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1,huIn.2⟩
  have he₀' : eps ∈ Ioo 0 (min e₀ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have he₁' : eps ∈ Ioo 0 (min e₁ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
  have hcSq := b0c_sq_eq n hn
  have he₁'' : eps ∈ Ioc 0 e₁ := ⟨he.1,(he₁'.2.trans_le (min_le_left _ _)).le⟩
  have hU₂ : uIn ∈ Ico (-(min 1 A)) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans hU₁'.1,huIn.2⟩
  obtain ⟨D,hDB,hDG,hDC,hDE,hRows⟩ := Hrow c hcSq uIn hU₀' eps he₀'
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hcSq
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le (he₁''.2.trans (min_le_left _ _))
  have hxlo : (3/4:ℝ) < ce^2 := hPar.2.2.2.1
  have hxhi : ce^2 < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hm : 0 < m := div_pos one_pos (mul_pos (by norm_num) (sub_pos.mpr hxhi))
  have ha : a < 0 := uEps_neg he.1
  have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ (sq_pos_iff.mp (by linarith only [hxlo])) ha
  have hIn : uIn ≤ a := by
    have hp := D.coneEps a ⟨le_rfl,D.hab.le⟩
    rw [hDG] at hp
    exact hp.1
  have hBgTrace (t : ℝ) (ht : t ∈ Icc a b) :
      D.radiusEps (a,t) = r (a,t) ∧ D.phiEps (a,t) = (1-eps)*φ (a,t) ∧
        partialV D.domain D.radius (a,t) = partialV (b0D uIn) r (a,t) :=
    firstStrip_matchingBackgroundTrace hΛ hb D hDB hDC hs hc t ht
  have hSol : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact D.solutionEps
  have hFields := r63b4_prescribedRegionI_eq hΛ ha hIn D.hab hSolM hSol hCentre hDE
    (fun t ht => (hTrace t ht).1.trans (hBgTrace t ht).1.symm)
    (fun t ht => (hTrace t ht).2.trans (hBgTrace t ht).2.1.symm)
    (fun t ht => by
      rw [← hDG, D.dRadius_eq ht]
      exact D.dRadius_pos t ht)
  intro Q v H E F u hu p l V J K w L R P T W lead
  let H₀ := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
  let E₀ := fun t => if Q a < t then H₀ (v t) else H₀ (v (Q a))
  let F₀ := renormalizedV E₀ (Q b)
  let K₀ := Icc (F₀ (Q l)) (F₀ V)
  let w₀ := Function.invFunOn F₀ J
  let L₀ := fun t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E₀ t))
  let R₀ := fun t => D.radiusEps (u,v t)
  let P₀ := fun t => D.phiEps (u,v t)
  obtain ⟨_,hlp,hp0,hpb,hlV,hFibre,_,_⟩ :=
    rrF1T2_matchingCurveSideFibre hn hΛ hcSq hU₂ he₁'' hu D hDG
  have hQMono {s t : ℝ} (hs : s < 0) (ht : t < 0) (hst : s ≤ t) : Q s ≤ Q t := by
    apply neg_le_neg
    rw [abs_of_neg hs,abs_of_neg ht]
    exact Real.rpow_le_rpow (neg_nonneg.mpr ht.le) (neg_le_neg hst) (by positivity)
  have hQNeg {t : ℝ} (ht : t < 0) : Q t < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hvQ {t : ℝ} (ht : t < 0) : v (Q t) = t :=
    rrF1ChDef_powerInverse_left hm ht
  have hQV : V ≤ Q b := hQMono hp0 hb hpb
  have hSide : V ≤ Q a ∨ Q a ≤ Q l := by
    by_cases hr : a < p.2
    · right
      simp only [l,ite_eq_left hr,le_refl]
    · exact Or.inl (hQMono hp0 ha (le_of_not_gt hr))
  have hJp : V ∈ J := ⟨hlV.le,le_rfl⟩
  have hInvMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
  have hMap (t : ℝ) (ht : t ∈ J) : (u,v t) ∈ G := by
    have hNeg : t < 0 := ht.2.trans_lt (hQNeg hp0)
    apply hFibre
    refine ⟨?_,?_⟩
    · rw [← hvQ (hlp.trans hp0)]
      exact hInvMono (hQNeg (hlp.trans hp0)) hNeg ht.1
    · rw [← hvQ hp0]
      exact hInvMono hNeg (hQNeg hp0) ht.2
  have hE₀ : EqOn E E₀ (Icc (Q l) (Q b)) := by
    intro t ht
    dsimp only [E,E₀]
    split
    next hr =>
      have ht0 : t < 0 := ht.2.trans_lt (hQNeg hb)
      have hMem : v t ∈ Icc a b := by
        refine ⟨?_,?_⟩
        · rw [← hvQ ha]
          exact hInvMono (hQNeg ha) ht0 hr.le
        · rw [← hvQ hb]
          exact hInvMono ht0 (hQNeg hb) ht.2
      simp only [H,H₀,(hBgTrace _ hMem).2.2]
    next _ =>
      simp only [hvQ ha,H,H₀,(hBgTrace a ⟨le_rfl,D.hab.le⟩).2.2]
  have hEJ : EqOn E E₀ J := hE₀.mono (Icc_subset_Icc_right hQV)
  have hFJ : EqOn F F₀ J := by
    intro t ht
    unfold F F₀ renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge (ht.2.trans hQV)]
    exact fun y hy => congrArg Real.exp (hE₀ ⟨ht.1.trans hy.1,hy.2⟩)
  have hLeft : Q l ∈ J := ⟨le_rfl,hlV.le⟩
  have hK : K = K₀ := by
    dsimp only [K,K₀]
    rw [hFJ hLeft,hFJ hJp]
  obtain ⟨heDiff,hfDiff⟩ := Hchart c hcSq uIn hU₁' eps he₁' D hDB hDC
    (Q l) V hlV hQV hSide
  have hd := rrF1ChDef_subintervalDiffeomorphism hlV 2 heDiff
    (fun t ht => (hfDiff t ht).1)
  have hMaps : MapsTo w₀ K J := hK ▸ hd.mapsTo_inv
  have hInj : InjOn F J := fun x hx y hy h => hd.strictMonoOn.injOn hx hy
    ((hFJ hx).symm.trans (h.trans (hFJ hy)))
  have hw : EqOn w w₀ K := by
    intro y hy
    have hy₀ : y ∈ K₀ := hK ▸ hy
    have hr : F (w₀ y) = y :=
      (hFJ (hMaps hy)).trans (hd.rightInvOn hy₀)
    exact (congrArg w hr).symm.trans (hInj.leftInvOn_invFunOn (hMaps hy))
  have hL : EqOn L L₀ J := by
    intro t ht
    have htF := (hFields _ (hMap t ht)).1
    simp only [L,L₀,htF,hEJ ht]
  have hR : EqOn R R₀ J := fun t ht => (hFields _ (hMap t ht)).2.1
  have hP : EqOn P P₀ J := fun t ht => (hFields _ (hMap t ht)).2.2
  have hComp {f f₀ : ℝ → ℝ} (hf : EqOn f f₀ J) : EqOn (f ∘ w) (f₀ ∘ w₀) K :=
    fun t ht => (congrArg f (hw ht)).trans (hf (hMaps ht))
  have hKp : F V ∈ K := by
    rw [hFJ hJp,hK]
    exact hd.mapsTo hJp
  obtain ⟨hp,h₁,h₂,h₃,h₄,_,h₅⟩ := hRows u hu
  have g₁ := derivWithin_congr (hComp hL) (hComp hL hKp)
  have g₂ := iteratedDerivWithin_congr (n := 2) hL hJp
  have g₃ := iteratedDerivWithin_congr (n := 3) hL hJp
  have g₄ := iteratedDerivWithin_congr (n := 3) (hComp hL) hKp
  refine ⟨hp,?_,?_,?_,?_,?_⟩
  · rw [g₁,hK,hFJ hJp]
    exact h₁
  · rw [g₂]
    exact h₂
  · rw [g₃]
    exact h₃
  · rw [g₄,hK,hFJ hJp,hEJ hJp]
    exact h₄
  · intro j hj hj₃
    rw [iteratedDerivWithin_congr (hComp hR) hKp,iteratedDerivWithin_congr (hComp hP) hKp,
      hK,hFJ hJp,(hFields p hp).2.1]
    exact h₅ j hj hj₃

/-- P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps
(RIIE1-CLOSE §3.1, E1 and the RR-F1-T2 matching boundary).
On the maximal development of the prescribed data, the first strip is
classical and the corrected matching jets hold with uniform coefficients. -/
theorem firstStrip_prescribedExistenceAndMatchingJets
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Cγ > 0, ∃ Cr > 0, ∃ Cu > 0, ∃ Cφ > 0, ∃ C > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          let RI := regionIEps uIn a (b0c n) Λ eps
          RI ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ RI d.lapse d.radius d.scalar ∧
          HasCenterData RI (phiCenterLog (cEps (b0c n) eps)) d.lapse d.radius d.scalar ∧
          (∃ M > 0, ∀ p ∈ RI, (p.2-p.1)/2 ≤ d.radius p ∧ d.lapse p ≤ M) ∧
          let P₀ := kM uIn a vEnd
          let S := firstStrip (b0c n) Λ uIn eps
          let cε := cEps (b0c n) eps
          P₀ ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar ∧
          (∀ p ∈ S,
            |d.radius p-|p.1|/2| ≤ Cr*|p.1|^(cε^2+2) ∧
            |partialU S d.radius p+1/2| ≤ Cu*|p.1|^2 ∧
            abs (partialU S d.scalar p-cε/|p.1|) ≤ Cφ*|p.1|^(1-alphaC cε) ∧
            |(d.lapse p/partialV S d.radius p)/gammaA cε Λ p-1| ≤ Cγ*|p.1|^(2-alphaC cε)) ∧
          (∀ v ∈ Icc a vEnd, H (b0Vchart n v) = v ∧
            d.radius (a,v) = radius (a,b0Vchart n v) ∧
            d.scalar (a,v) = (1-eps)*scalar (a,b0Vchart n v)) ∧
          let m := firstStripIndex (b0c n) eps
          let Q := fun v : ℝ => -|v|^(1/(2*m))
          let v := outgoingPowerInverse m
          let H := fun t => eps*(2-eps)*Real.log (2*partialV (b0D uIn) (fun p => radius (toUV n p)) (a,t))
          let E := fun t => if Q a < t then H (v t) else H (v (Q a))
          let F := renormalizedV E (Q vEnd)
          ∀ u ∈ Icc uIn a,
            let p := (u,vCurveEps (b0c n) Λ eps u)
            let l := if a < p.2 then a else u
            let V := Q p.2
            let J := Icc (Q l) V
            let K := Icc (F (Q l)) (F V)
            let w := Function.invFunOn F J
            let L := fun t => Real.log ((2*m*|t|^(2*m-1)*d.lapse (u,v t))*Real.exp (-E t))
            let R := fun t => d.radius (u,v t)
            let P := fun t => d.scalar (u,v t)
            let T := |u|
            let W := |V|
            let lead := 4*cε^2*iteratedDerivWithin 3
              (fun t => Real.log (1+|t|^m*T^(-1/2:ℝ))) J V
            p ∈ RI ∧
            |derivWithin (L ∘ w) K (F V)| ≤ C*T^(-1/2:ℝ)*W^(m-1) ∧
            |iteratedDerivWithin 2 L J V| ≤ C*T^(-1/2:ℝ)*W^(m-2) ∧
            |iteratedDerivWithin 3 L J V-lead| ≤ C*W^(m-2) ∧
            |iteratedDerivWithin 3 (L ∘ w) K (F V)-Real.exp (-3*E V)*lead| ≤
              C*T^(-1/2:ℝ)*W^(m-2) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |iteratedDerivWithin j (R ∘ w) K (F V)| ≤ C*W^(2*m-j) ∧
              Real.sqrt (d.radius p)*|iteratedDerivWithin j (P ∘ w) K (F V)| ≤ C*W^(m-j)) := by
  obtain ⟨U₀,hU₀,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,H⟩ :=
    rr64b1_sourceIncomingRows n hn Λ hΛ
  obtain ⟨U₁,hU₁,e,he,C,hC,Hjets⟩ := firstStrip_matchingJetsOnPrescribedDevelopment hn hΛ
  let U := min U₀ (min U₁ 1)
  refine ⟨U,lt_min hU₀ (lt_min hU₁ one_pos),Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,C,hC,?_⟩
  intro uIn hu V0 hV0
  have hu₀ : uIn ∈ Ioo (-U₀) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have hu₁ : uIn ∈ Ico (-U₁) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have huAbs : |uIn| < 1 := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hConeCap : 0 < eps1 uIn := by
    unfold eps1
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using huAbs)))
  obtain ⟨epsCap,hCap,Hsrc⟩ := H uIn hu₀ V0 hV0
  refine ⟨min epsCap (min e (eps1 uIn)),lt_min hCap (lt_min he hConeCap),?_⟩
  intro κ Ω r φ hSol hExt hCentre eps hE a L vEnd
  have hE₀ : eps ∈ Ioo 0 epsCap := ⟨hE.1,hE.2.trans_le (min_le_left _ _)⟩
  have hE₁ : eps ∈ Ioo 0 (min e (eps1 uIn)) := ⟨hE.1,hE.2.trans_le (min_le_right _ _)⟩
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hData,hJac,δ,hδ,Ωc,rc,φc,hMix,d,hMax,
    hRI,hSolI,hCentreI,hBound,hCover,hStrip,hRows,hTrace⟩ :=
    Hsrc κ Ω r φ hSol hExt hCentre eps hE₀
  have hPhysical := (Prio9.bn06_backgroundChart hn hu.2 hV0.1 hSol.1).1
  have hJets := Hjets uIn hu₁ eps hE₁ hPhysical hCentre d hSolI hCentreI
    (fun v hv => (hTrace v hv).2)
  exact ⟨vStar,hvStar,O,R,P,G,hO,hData,hJac,δ,hδ,Ωc,rc,φc,hMix,d,hMax,
    hRI,hSolI,hCentreI,hBound,hCover,hStrip,hRows,hTrace,hJets⟩

end CriticalCollapse.EpsChainB
