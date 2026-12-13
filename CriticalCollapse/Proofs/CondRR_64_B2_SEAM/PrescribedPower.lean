module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.FrontierSeam.RegionISeam
public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.Ri211.BndPos
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom GammaCe DoubleNull B0 B0x287 NCData Elem EpsChainB Ri211 Rrx294
  RrChainA RrChainB RrChainC LocRi191 FrontierSeam

set_option autoImplicit false

private theorem positiveRadiusOfCone {a t X Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0)
    (hs : IsDoubleNullSolution 2 Λ (kM a t X) Ω r φ)
    (hcentre : ∀ u ∈ Icc a t, r (u,u) = 0 ∧ partialV (kM a t X) r (u,u) = 1/2)
    (hcone : ∀ v ∈ Icc t X, 0 < partialV (kM a t X) r (t,v)) :
    ∀ p ∈ kM a t X, p.1 < p.2 → 0 < r p := by
  let K := kM a t X
  let rv := partialV K r
  have hr₂ : ContDiffOn ℝ 2 r K := hs.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) hr₂ hs.2.1).continuousOn
  have lowerRadius (p : ℝ × ℝ) (hp : p ∈ K)
      (h : ∀ v ∈ Ioo p.1 p.2, 0 < rv (p.1,v)) :
      0 ≤ r p ∧ (p.1 < p.2 → 0 < r p) := by
    have hseg : ∀ v ∈ Icc p.1 p.2, (p.1,v) ∈ K :=
      fun v hv => ⟨hp.1,hp.2.1,hv.1,hv.2.trans hp.2.2.2⟩
    have hd (v : ℝ) (hv : v ∈ Icc p.1 p.2) :
        HasDerivWithinAt (fun w => r (p.1,w)) (rv (p.1,v)) (Icc p.1 p.2) v :=
      trace_hasDerivWithinAt hseg (hr₂.differentiableOn (by norm_num) _ (hseg v hv))
    have hc := (hcentre p.1 ⟨hp.1,hp.2.1⟩).1
    rcases hp.2.2.1.lt_or_eq with hlt | heq
    · have hmono : StrictMonoOn (fun v => r (p.1,v)) (Icc p.1 p.2) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun v hv => (hd v hv).continuousWithinAt) (by
            rw [interior_Icc]
            intro v hv
            have hv' := Ioo_subset_Icc_self hv
            have hd' := (hd v hv').hasDerivAt (Icc_mem_nhds hv.1 hv.2)
            rw [hd'.deriv]
            exact h v hv)
      have hpos := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      change r (p.1,p.1) < r p at hpos
      rw [hc] at hpos
      exact ⟨hpos.le,fun _ => hpos⟩
    · have hpEq : p = (p.1,p.1) := Prod.ext rfl heq.symm
      have hz : r p = 0 := (congrArg r hpEq).trans hc
      exact ⟨hz.ge, fun hlt => (hlt.ne heq).elim⟩
  have hRV : ∀ p ∈ K, 0 < rv p := by
    intro p hp
    by_contra! hbad
    let bad := K ∩ rv ⁻¹' Iic 0
    have hb : IsCompact bad := (isCompact_kM a t X).of_isClosed_subset
      (hrv.preimage_isClosed_of_isClosed (isClosed_kM a t X) isClosed_Iic) inter_subset_left
    obtain ⟨q,hq,hmin⟩ := hb.exists_isMinOn ⟨p,hp,hbad⟩ continuous_snd.continuousOn
    have hqK : q ∈ K := hq.1
    have hbelow (x : ℝ × ℝ) (hx : x ∈ K) (hlt : x.2 < q.2) : 0 < rv x :=
      lt_of_not_ge (fun hb' => (not_le_of_gt hlt) (hmin (show x ∈ bad from ⟨hx,hb'⟩)))
    have hrNonneg (x : ℝ × ℝ) (hx : x ∈ K) (htop : x.2 ≤ q.2) : 0 ≤ r x :=
      (lowerRadius x hx (fun v hv => hbelow (x.1,v)
        ⟨hx.1,hx.2.1,hv.1.le,hv.2.le.trans hx.2.2.2⟩ (hv.2.trans_le htop))).1
    let w := min t q.2
    have hqw : q.1 ≤ w := le_min hqK.2.1 hqK.2.2.1
    have hseg (u : ℝ) (hu : u ∈ Icc q.1 w) : (u,q.2) ∈ K :=
      ⟨hqK.1.trans hu.1,hu.2.trans (min_le_left _ _),
        hu.2.trans (min_le_right _ _),hqK.2.2.2⟩
    have hseed : 0 < rv (w,q.2) := by
      by_cases hqt : q.2 ≤ t
      · have hwq : w = q.2 := min_eq_right hqt
        change 0 < partialV K r (w,q.2)
        rw [hwq,(hcentre q.2 ⟨hqK.1.trans hqK.2.2.1,hqt⟩).2]
        norm_num
      · rw [show w = t from min_eq_left (le_of_not_ge hqt)]
        exact hcone q.2 ⟨le_of_not_ge hqt,hqK.2.2.2⟩
    have hcmp := Ri211.bndPos_segment hs hΛ hqw hseg
      (fun u hu => hrNonneg _ (hseg u hu) le_rfl)
    exact (not_lt_of_ge (show rv q ≤ 0 from hq.2)) (hseed.trans_le hcmp)
  intro p hp hlt
  exact (lowerRadius p hp (fun v hv => hRV (p.1,v)
    ⟨hp.1,hp.2.1,hv.1.le,hv.2.le.trans hp.2.2.2⟩)).2 hlt

private theorem mixedDomainOfStrip {a c Λ eps : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) :
    let t := uEps eps
    let X := epsilonSeam c Λ eps
    let G := regionIEps a t c Λ eps
    let B := firstStrip c Λ a eps
    B ⊆ kM a t X →
      G ∪ B = kM a t X ∧ ∀ u ∈ Icc a t, (u,u) ∈ G := by
  intro t X G B hB
  have ht : t < 0 := uEps_neg he
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hm := (rr64bW_curveStrictMono hΛ hc).monotoneOn
  have hC (u : ℝ) (hu : u ≤ t) : vCurveEps c Λ eps u ≤ X :=
    hm (hu.trans ht.le) ht.le hu
  refine ⟨Subset.antisymm (union_subset ?_ hB) ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hC _ hp.2.1)⟩
  · intro p hp
    rcases le_total p.2 (vCurveEps c Λ eps p.1) with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1,h,hp.2.2.2.trans hX.le⟩,hp.2.2.2⟩
  · intro u hu
    have hCu := hC u hu.2
    have hpu : (u,vCurveEps c Λ eps u) ∈ B :=
      ⟨⟨hu.1,hu.2,le_rfl,hCu.trans hX.le⟩,hCu⟩
    exact ⟨hu.1,hu.2,le_rfl,(hB hpu).2.2.1⟩

/-- Transfer the classical B1 development to the supplied C² physical
solution on the whole mixed domain, at the fixed B1 cutoffs. -/
theorem rr64b2Seam_prescribedPowerSolution {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ Cr > 0, ∃ Hi > 0, ∃ Cφ > 0, ∀ (A : ℝ) (hA : 0 ≤ A),
    let hRR := rr64B1_constructedSourceContract hn hΛ A hA
    let U := hRR.choose
    let e := hRR.choose_spec.2.choose
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let G := regionIEps uIn t c Λ eps
      let B := firstStrip c Λ uIn eps
      let d := cEps c eps
      let b := 1-d^2
      let m := 1/(2*b)
      let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let T := P '' B
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
        HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
        (∀ v, (t,v) ∈ G →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        uIn < t ∧ IsDoubleNullSolution 3 Λ B Ω r φ ∧
        IsDoubleNullSolution 3 Λ T
          (fun q => Ω (w q)/(b*(-(w q).2)^(b-1))) (r ∘ w) (φ ∘ w) ∧
        (∀ p ∈ B, p.1 < p.2 → 0 < r p) ∧
        (∀ q ∈ T,
          let X := |q.1|
          let W := |q.2|
          0 < partialV T (r ∘ w) q ∧
          |partialV T (r ∘ w) q| ≤ Hi*(X^(d^2+2)+W^(2*m-1)) ∧
          |partialV T (φ ∘ w) q| ≤ Cφ*(W^(m-1)*X^(-(1/2):ℝ)+X^(d^2+1)) ∧
          |r (w q)-X/2| ≤ Cr*X^(d^2+2)) ∧
        ∃ source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ,
        ∃ z < firstStripPowerV c eps t,
          let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
          let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
          let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
            else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
          source.domainEps = G ∧ EqOn r source.radiusEps G ∧
            (∀ W ∈ Icc z Vend, |H W| ≤ Real.log 2) := by
  let contract := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let U := contract.choose
  let e := contract.choose_spec.2.choose
  have heCap : e ≤ (1:ℝ)/16 := contract.choose_spec.2.choose_spec.2.1
  obtain ⟨_,_,_,_,Cr,hCr,_,_,Lo,hLo,Hi,hHi,Cφ,hCφ,_,_,_,_,hB1⟩ :=
    contract.choose_spec.2.choose_spec.2.2
  refine ⟨Cr,hCr,Hi,hHi,Cφ,hCφ,?_⟩
  intro A hA hRR U' e' uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he c t G B d b m P w T
    Ω r φ hSol hCenter hCone
  change uIn ∈ Ico (-U) 0 at hu
  change eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) at he
  have he1 : eps < 1 := (he.2.trans_le (min_le_left _ _)).trans_le
    (heCap.trans (by norm_num))
  have hc : cEps c eps ≠ 0 := by
    change (1-eps)*b0c n ≠ 0
    exact mul_ne_zero (sub_ne_zero.mpr he1.ne') (b0Par_c_pos n hn).ne'
  let X := epsilonSeam c Λ eps
  let K := kM uIn t X
  have ht : t < 0 := uEps_neg he.1
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,_,hGU,hGD,hCenterD,hConeD,hKD,hBD,hDevB,
    hDevPow,hRows,hIdentity,hMetric,hFirst,src,z,hz,_,hSG,_,hSR,_,_,_,_,_,hSmall,_⟩ :=
    hB1 uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he
  have hIn : uIn < t := hMix.u_lt
  have htX : t < X := src.hab
  have hGK : G ⊆ K := fun p hp => dev.sub (hGD hp)
  have hBK : B ⊆ K := fun p hp => dev.sub (hBD hp)
  obtain ⟨hUnion,hAxis⟩ := mixedDomainOfStrip hΛ hc he.1 hBK
  change G ∪ B = K at hUnion
  have hSolK : IsDoubleNullSolution 2 Λ K Ω r φ := hUnion ▸ hSol
  have hDevDomain : dev.domain = K := Subset.antisymm dev.sub hKD
  have hDevK : IsDoubleNullSolution 3 Λ K dev.lapse dev.radius dev.scalar :=
    hDevDomain ▸ dev.solution
  have hSolG := Model2.isDoubleNullSolution_mono hSolK hGK hGU
  have hDevG := Model2.isDoubleNullSolution_mono hDevK hGK hGU
  change src.domainEps = G at hSG
  change EqOn dev.radius src.radiusEps G at hSR
  have hConeG (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ G :=
    hSG ▸ src.coneEps v hv
  have hPosConeG (v : ℝ) (hv : v ∈ Icc t X) :
      0 < partialV G dev.radius (t,v) := by
    rw [DoubleNull.partialV_congr hSR (hConeG v hv),← hSG,src.dRadius_eq hv]
    exact src.dRadius_pos v hv
  have hAgreeG := prescribedRegionI_eq_of_C2 hΛ ht hIn.le htX hSolG
    (gtContU_solution_two hDevG) hCenter hCenterD
    (fun v hv => (hCone v (hConeG v hv)).1.trans (hConeD v (hConeG v hv)).1.symm)
    (fun v hv => (hCone v (hConeG v hv)).2.trans (hConeD v (hConeG v hv)).2.symm)
    hPosConeG
  have centerData {O R F : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ K O R F)
      (hC : HasCenterData G (phiCenterLog (cEps c eps)) O R F) (u : ℝ) (hu : u ∈ Icc uIn t) :
      R (u,u) = 0 ∧ partialV K R (u,u) = 1/2 ∧ O (u,u) = 1 ∧
        F (u,u) = phiCenterLog (cEps c eps) u := by
    have hAG := hAxis u hu
    have hD := hC.2 (u,u) hAG rfl
    refine ⟨(hC.1 (u,u) hAG).2.mpr rfl,?_,hD.2.2.2.2.1,hD.2.1⟩
    rw [← Model2.partialV_subset hGK hGU hAG
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hGK hAG))]
    exact hD.1
  have hCenterK := centerData hSolK hCenter
  have hCenterDevK := centerData (gtContU_solution_two hDevK) hCenterD
  have hConeV (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV K r (t,v) := by
    have hp := hConeG v hv
    have hEq : EqOn r dev.radius G := fun q hq => (hAgreeG q hq).2.1
    rw [← Model2.partialV_subset hGK hGU hp
      (hSolK.2.2.2.1.differentiableOn (by norm_num) _ (hGK hp)),
      DoubleNull.partialV_congr hEq hp]
    exact hPosConeG v hv
  have hPos := positiveRadiusOfCone hΛ.le hSolK
    (fun u hu => ⟨(hCenterK u hu).1,(hCenterK u hu).2.1⟩) hConeV
  obtain ⟨hΩK,hrK,hφK⟩ := Bnc181.bnc04p_core hΛ hIn htX hSolK
    (gtContU_solution_two hDevK) (fun p hp hne => hPos p hp (lt_of_le_of_ne hp.2.2.1 hne))
    (fun p hp hne => dev.positive p (hKD hp) hne)
    (fun u hu => (hCenterK u hu).1) (fun u hu => (hCenterDevK u hu).1)
    (fun u hu => (hCenterK u hu).2.1) (fun u hu => (hCenterDevK u hu).2.1)
    (fun u hu => (hCenterK u hu).2.2.1) (fun u hu => (hCenterDevK u hu).2.2.1)
    (fun u hu => (hCenterK u hu).2.2.2) (fun u hu => (hCenterDevK u hu).2.2.2)
    (fun v hv => hAgreeG (t,v) (hConeG v hv))
  have hClassical := GarfProv.solution_congr hΩK hrK hφK hDevK
  have hB := Model2.isDoubleNullSolution_mono hClassical hBK hDevB.2.1
  have hcBounds := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have he16 := he.2.le.trans ((min_le_left _ _).trans heCap)
  have hdSq := (rrP_parameterShifts hcBounds.1 hcBounds.2 he.1.le he16).2.2.2.2.1
  have hb : 0 < b := sub_pos.mpr (hdSq.trans_lt hcBounds.2)
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 :=
    hp.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hc ht)
  have hwB : MapsTo w T B := by
    rintro _ ⟨p,hp,rfl⟩
    simpa only [w,P,negativePowerChart_inverse hb.ne' (hNeg p hp),Prod.eta] using hp
  have hRad : EqOn (r ∘ w) (dev.radius ∘ w) T :=
    fun q hq => hrK (hBK (hwB hq))
  have hPhi : EqOn (φ ∘ w) (dev.scalar ∘ w) T :=
    fun q hq => hφK (hBK (hwB hq))
  refine ⟨hIn,hB,(negativePowerChart_solution_iff hb hNeg 3).2 hB,
    fun p hp => hPos p (hBK hp),?_,src,z,hz,hSG,?_,?_⟩
  · intro q hq X W
    have hu₀ : 0 < X := by
      obtain ⟨p,hp,rfl⟩ := hq
      exact abs_pos.mpr (hp.1.2.1.trans_lt ht).ne
    have hPosV : 0 < partialV T (dev.radius ∘ w) q :=
      (mul_pos hLo (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu₀ _) (by positivity))).trans_le
        (hMetric q hq).2.1.1
    rw [DoubleNull.partialV_congr hRad hq,DoubleNull.partialV_congr hPhi hq,abs_of_pos hPosV]
    obtain ⟨p,hp,rfl⟩ := hq
    have hV := hMetric (P p) (mem_image_of_mem P hp)
    have hφV := hFirst (P p) (mem_image_of_mem P hp)
    refine ⟨hPosV,hV.2.1.2,hφV.2.1,?_⟩
    change |(r ∘ w) (P p)-X/2| ≤ _
    rw [hRad (mem_image_of_mem P hp),(hIdentity p hp).1]
    exact (hRows p hp).2.2.2.2.1
  · exact fun q hq => (hrK (hGK hq)).trans (hSR hq)
  · exact fun W hW => (hSmall W hW).1

end CriticalCollapse.Cond
