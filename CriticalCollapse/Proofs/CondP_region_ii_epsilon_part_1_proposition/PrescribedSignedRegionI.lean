module

/- Signed incoming comparison for Proposition 6.4. Proof adapted from
   NonColl/PrescribedSignedRegionI.lean for the fixed interface. -/

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SignedRegionIIntegral
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SignedFirstStripSource
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedRegionIRadiusDifference
public import CriticalCollapse.Proofs.Ria279.UniformRootSeven

@[expose] public section

namespace CriticalCollapse.Cond.FirstStripMargin

open Set B0 B0x287 DoubleNull Elem GammaCe LocRi191 MiscBGB NCData
  Prio12 Ri211 RiEps RrChainA RrChainB Rrx294

set_option autoImplicit false

/-- Lower M4 of Proposition 6.2 (L.2399 and L.2514–2529).
The signed lapse-times-radius integral on the physical Region I has a
negative margin uniform in the incoming time and epsilon. The signed
logarithmic estimate is applied to the same prescribed solution by
mixed uniqueness. -/
theorem prescribedRegionI_signedSection {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ k > 0,
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ > 0, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω₀ r₀ φ₀ →
      HasCenterData (b0D a) (phiCenterLog (b0c n))
        (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 a)),
      let t := uEps ε
      let c := b0c n
      let I := regionIEps a t c Λ ε
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ I Ω r φ →
      HasCenterData I (phiCenterLog (cEps c ε)) Ω r φ →
      (∀ v, (t, v) ∈ I → r (t, v) = r₀ (toUV n (t, v)) ∧
        φ (t, v) = (1 - ε) * φ₀ (toUV n (t, v))) →
      ∀ u ∈ Icc a t,
      (∫ v in u..vCurveEps c Λ ε u,
        Ω (u,v)*r (u,v)-paperLapse n Ω₀ (u,v)*r₀ (toUV n (u,v))) ≤ -k*ε*|u| ^ 2 := by
  let c := b0c n
  let q := c^2
  let β := 1-q
  let θ := 1/(40*(n:ℝ))
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hθ : θ ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) := ⟨by dsimp only [θ]; positivity, le_rfl⟩
  have hc := b0c_sq_eq n hn
  obtain ⟨hqLo,hqHi⟩ := rrP_sourceParameterBounds hn hc
  have hβ : 0 < β := sub_pos.mpr hqHi
  have hθβ : 20*θ = β := by
    dsimp only [θ,β,q,c]
    rw [hc]
    field_simp
    <;> ring
  have hqθ : q+θ ∈ Icc (0:ℝ) 1 := ⟨by dsimp only [q]; positivity, by linarith [hβ]⟩
  have hα : β ≤ 2-q*(q+1)-4*θ := by
    have h : 0 ≤ β*q := mul_nonneg hβ.le (sq_nonneg c)
    dsimp only [β] at h hθβ ⊢
    nlinarith only [h,hθβ,hqHi]
  have hβ₂ : β ≤ 2 := by linarith only [sq_nonneg c]
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63C_constructedSourceContract hn hΛ hθ
  obtain ⟨_,_,B,hB,UB,hUB,hUB₁,HB⟩ := Ria279.rr63aU hn hΛ
  obtain ⟨UO,hUO,KW,hKW,HW⟩ := firstStrip_signedForcing_sourceWidth hn hΛ
  obtain ⟨Klo,hKlo,Khi,hKhi,HK⟩ := epsilonCurveCoefficient_bounds hn hΛ
  let W := 2*B+C+4*C*Klo^(-(q+θ))+C
  have hW : 0 < W := by dsimp only [W]; positivity
  let k : ℝ := (8*B)⁻¹/4096/4
  have hk : 0 < k := by dsimp only [k]; positivity
  have heExp : 0 < Real.exp 1-1 := sub_pos.mpr (by simp)
  let σ := min (1/4) (k*β/((Real.exp 1-1)*B))
  have hσ : 0 < σ := lt_min (by norm_num) (div_pos (mul_pos hk hβ) (mul_pos heExp hB))
  let US := (σ/W)^β⁻¹
  have hUS : 0 < US := Real.rpow_pos_of_pos (div_pos hσ hW) _
  have hUSpow : W*US^β = σ := by
    dsimp only [US]
    rw [← Real.rpow_mul (div_pos hσ hW).le,inv_mul_cancel₀ hβ.ne',Real.rpow_one]
    field_simp
  let U := min UC (min UB (min UO (min (bgSourceCutoff hn hΛ) (min US (1/(4096*KW))))))
  have hU : 0 < U := lt_min hUC (lt_min hUB (lt_min hUO.1
    (lt_min (bgSourceCutoff_pos hn hΛ) (lt_min hUS (by positivity)))))
  have hUO' : U ≤ UO := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hUB' : U ≤ UB := min_le_of_right_le (min_le_left _ _)
  have hUS' : U ≤ US := min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_left _ _))))
  have hUW' : U ≤ 1/(4096*KW) := min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_right _ _))))
  let eΛ := 1/(16*(1+|Real.log |Λ| / Real.log 4|))
  have heΛ : 0 < eΛ := by dsimp only [eΛ]; positivity
  let e := min eC (min (1/16) eΛ)
  refine ⟨U,hU,e,lt_min heC (lt_min (by norm_num) heΛ),k,hk,?_⟩
  intro a ha V₀ hV₀ Ω₀ r₀ φ₀ hS₀ hCentre₀ ε hε t c' I Ω r φ hS hCentre hTrace
  have hUcut {U' : ℝ} (h : U ≤ U') : a ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg h).trans ha.1, ha.2⟩
  have hecut {e' : ℝ} (h : e ≤ e') : ε ∈ Ioo (0 : ℝ) (min e' (eps1 a)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min h le_rfl)⟩
  have haU : |a| ≤ U := by rw [abs_of_neg ha.2]; exact neg_le.mp ha.1
  have he16 := hecut ((min_le_right _ _).trans (min_le_left _ _))
  have he16' : ε ≤ 1/16 := he16.2.le.trans (min_le_left _ _)
  have hε₀ : 0 ≤ ε := hε.1.le
  have heUnit : ε ∈ Icc (0:ℝ) 1 := ⟨hε₀,he16'.trans (by norm_num)⟩
  have ht : t < 0 := uEps_neg hε.1
  have hcE : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [he16']) (b0Par_c_pos n hn).ne'
  obtain ⟨hat,hts,hs,ha₁,hWidth⟩ := HW a (hUcut hUO') ε he16
  obtain ⟨S,hDb,hDe,hO₀,hr₀,hφ₀,hCb,hCe,hRows⟩ :=
    HC c hc a (hUcut (min_le_left _ _)) ε (hecut (min_le_left _ _))
  have hIncl : I ⊆ S.domain := by
    rw [hDb]
    exact rrP_enlargedRegionInclusion hΛ hqLo hqHi hε.1 he16'
      (by rw [abs_of_neg ha.2] at ha₁; linarith only [ha₁])
      (hε.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hKbase : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hNegDomain : S.domain ⊆ b0D a := by
    intro p hp
    have hp' := hDb ▸ hp
    exact ⟨hp'.1,hp'.2.2.1,hp'.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hKbase (Real.rpow_pos_of_pos (abs_pos.mpr hp'.2.1.ne) _)))⟩
  have hStanding := rr64A_standingBackgroundNegative hn hΛ
    (hUcut (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))))
    hV₀ hS₀ hCentre₀
  have hOeq (p : ℝ × ℝ) (hp : p ∈ S.domain) : S.OmegaSq p = paperLapse n Ω₀ p :=
    (hO₀ hp).trans (hStanding p (hNegDomain hp)).1.symm
  have hReq (p : ℝ × ℝ) (hp : p ∈ S.domain) : S.radius p = r₀ (toUV n p) :=
    (hr₀ hp).trans (hStanding p (hNegDomain hp)).2.1.symm
  have hφeq (p : ℝ × ℝ) (hp : p ∈ S.domain) : S.phi p = φ₀ (toUV n p) := by
    rw [hφ₀ hp]
    simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul]
      using (hStanding p (hNegDomain hp)).2.2.symm
  have hDomE : S.domainEps = I := hDe
  have hSolE : IsDoubleNullSolution 3 Λ I S.OmegaEpsSq S.radiusEps S.phiEps := hDomE ▸ S.solutionEps
  have hCentreE : HasCenterData I (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps :=
    hDomE ▸ hCe
  have hSame (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      r (t,v) = S.radiusEps (t,v) ∧ φ (t,v) = S.phiEps (t,v) := by
    have hp : (t,v) ∈ I := ⟨hat.le,le_rfl,hv.1,hv.2⟩
    obtain ⟨hr,hφ⟩ := hTrace v hp
    rw [S.radius_data v hv,S.scalar_data v hv,hReq _ (hIncl hp),hφeq _ (hIncl hp)]
    exact ⟨hr,hφ⟩
  have hPos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      0 < partialV I S.radiusEps (t,v) := by
    rw [← hDomE,S.dRadius_eq hv]
    exact S.dRadius_pos v hv
  have hSameRegion := rr64A_regionIPrescribedUniqueness hΛ ht hat.le hts
    hS hSolE hCentre hCentreE (fun v hv => (hSame v hv).1) (fun v hv => (hSame v hv).2) hPos
  obtain ⟨OB,RB,ΦB,_,_,_,_,_,hUniq,hBG,hRest⟩ :=
    HB c (curveCoeffEps c Λ 0/4) a (rr63Dc2I2_backgroundParameter hn hc)
      ha.2 (haU.trans hUB')
  have hSB' : IsDoubleNullSolution 2 Λ (regionK q (curveCoeffEps c Λ 0/4) a)
      S.OmegaSq S.radius S.phi := by
    simpa only [hDb] using gtContU_solution_two S.solution
  obtain ⟨sameO,sameR,_⟩ := hUniq S.OmegaSq S.radius S.phi hSB' (hDb ▸ hCb)
  have hRayE := rr63Dc2I2_epsilonRadiusLower hΛ.le hKbase hcE ht S hDb hDe rfl hCb hCe
  intro u hu
  let m := vCurveEps c Λ ε u
  let x := |u|
  have huNeg := hu.2.trans_lt ht
  have hx : 0 < x := abs_pos.mpr huNeg.ne
  have hxU : x ≤ U := by
    rw [show x = -u from abs_of_neg huNeg]
    exact (neg_le_neg hu.1).trans (abs_of_neg ha.2 ▸ haU)
  have hx₁ : x ≤ 1 := hxU.trans (hUB'.trans hUB₁)
  have hm : m < 0 := vCurveEps_neg c Λ ε u hΛ hcE huNeg
  have hmW : |m| ≤ KW*x^2 := (hWidth u hu).2
  have hSection : u/4096 ≤ m := by
    have hs₁ : KW*x ≤ 1/4096 := by
      have h' := mul_le_mul_of_nonneg_left (hxU.trans hUW') hKW.le
      convert h' using 1
      field_simp [hKW.ne']
    have h' := mul_le_mul_of_nonneg_right hs₁ hx.le
    rw [abs_of_neg hm, show x = -u from abs_of_neg huNeg] at hmW
    rw [show x = -u from abs_of_neg huNeg] at h'
    nlinarith only [h',hmW]
  have hMap : MapsTo (fun v : ℝ => (u,v)) (Icc u m) I :=
    fun _ hv => ⟨hu.1,hu.2,hv.1,hv.2⟩
  have hBMap : MapsTo (fun v : ℝ => (u,v)) (Icc u m) S.domain :=
    fun _ hv => hIncl (hMap hv)
  have hEMap : MapsTo (fun v : ℝ => (u,v)) (Icc u m) S.domainEps :=
    fun _ hv => hDomE.symm ▸ hMap hv
  have hf := (S.solution.2.2.1.continuousOn.mul S.solution.2.2.2.1.continuousOn).comp
    (continuous_const.prodMk continuous_id).continuousOn hBMap
  have hfe := (S.solutionEps.2.2.1.continuousOn.mul S.solutionEps.2.2.2.1.continuousOn).comp
    (continuous_const.prodMk continuous_id).continuousOn hEMap
  let E₀ := B*x^β
  let E₁ := C*x^β
  let E₂ := 4*C*Klo^(-(q+θ))*x^β
  let E₃ := C*x^β
  have hE : 2*E₀+E₁+E₂+E₃ = W*x^β := by dsimp only [W,E₀,E₁,E₂,E₃]; ring
  have hEsmall : W*x^β ≤ σ := calc
    _ ≤ W*US^β := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le (hxU.trans hUS') hβ.le) hW.le
    _ = _ := hUSpow
  have hSmall : (Real.exp 1-1)*B*(2*E₀+E₁+E₂+E₃)/(1-c^2) ≤ k := by
    rw [hE]
    apply (div_le_iff₀ hβ).2
    have h := hEsmall.trans (min_le_right (1/4) (k*β/((Real.exp 1-1)*B)))
    calc
      _ = W*x^β*((Real.exp 1-1)*B) := by ring
      _ ≤ k*β := (le_div_iff₀ (mul_pos heExp hB)).1 h
  have hIntegral := regionI_signedSection_of_garfinkle
    (c := c) (u := u) (m := m) (B := B) (E₀ := E₀) (E₁ := E₁) (E₂ := E₂) (E₃ := E₃)
    (O := fun v => S.OmegaSq (u,v)) (Oe := fun v => S.OmegaEpsSq (u,v))
    (r := fun v => S.radius (u,v)) (re := fun v => S.radiusEps (u,v))
    (D := fun v => partialV S.domain S.radius (u,v))
    (De := fun v => partialV S.domainEps S.radiusEps (u,v))
    ⟨by linarith only [hqLo],hqHi⟩ hm hSection hB heUnit
    (by rw [hE]; exact ⟨by positivity,(hEsmall.trans (min_le_left _ _)).trans (by norm_num)⟩)
    hSmall hf hfe
  have hProof := hIntegral (by
    intro v hv
    let p := (u,v)
    have hp := hMap hv
    have hpB := hBMap hv
    have hpB' := hDb ▸ hpB
    have hpE := hEMap hv
    have hvNeg := hv.2.trans_lt hm
    have hDv : partialV S.domain S.radius p = partialV (regionK q (curveCoeffEps c Λ 0/4) a) RB p := by
      rw [hDb]
      exact (partialV_congr sameR hpB').symm
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLogBg,hLo,hHi,_,_⟩ := hBG p hpB'
    obtain ⟨hdB,_,_,_,hrLo,hrHi,_,_⟩ := (hRest.2.1.1 p hpB').1
    obtain ⟨_,hLog,hV,_,hR⟩ := hRows p hpE
    have hd : 1/4 ≤ partialV S.domain S.radius p := hDv ▸ hdB
    have hdE := (hRayE p hpE).1
    have hLogBg' : |Real.log (S.OmegaSq p / partialV S.domain S.radius p) -
        Real.log (GarfExact.gamma c p)| ≤ E₀ := by
      rw [hDv,← sameO hpB']
      exact hLogBg.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith only [hα,hθ.1])) hB.le)
    have hDcongr : partialV S.domainEps S.radius p = partialV S.domain S.radius p :=
      Model2.partialV_subset (fun _ hp' => hIncl (hDomE ▸ hp')) S.solutionEps.2.1 hpE
        (S.solution.2.2.2.1.differentiableOn (by norm_num) p hpB)
    rw [show partialV S.domainEps (radiusDifference S.radius S.radiusEps) p =
        partialV S.domainEps S.radiusEps p-partialV S.domainEps S.radius p from
      partialV_sub (S.solutionEps.2.1 p hpE)
        (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) p hpE)
        ((S.solution.2.2.2.1.differentiableOn (by norm_num)).mono
          (fun _ hp' => hIncl (hDomE ▸ hp')) p hpE),hDcongr] at hV
    have hY : Klo*x^(q+2) ≤ |v| := by
      have hK := (HK c ε hc hε.1.le he16').1
      have hqe := (firstStrip_signedForcing_sourceIndices hn hε.1.le heUnit.2).1
      have hPow := Real.rpow_le_rpow_of_exponent_ge hx hx₁
        (show (cEps c ε)^2+2 ≤ q+2 by linarith)
      have hBound := mul_le_mul hK hPow (Real.rpow_nonneg hx.le _) (hKlo.le.trans hK)
      rw [abs_of_neg hvNeg]
      have hV := hv.2
      change v ≤ vCurveEps c Λ ε u at hV
      rw [rrP_curveFormula hcE] at hV
      exact hBound.trans (by linarith only [hV])
    have hrB : 0 ≤ S.radius p := (hCb.1 p hpB).1
    have hrUp : S.radius p ≤ x := by
      rw [sameR hpB'] at hrHi
      change S.radius p ≤ |u|
      rw [abs_of_neg huNeg]
      change S.radius p ≤ 3*(v-u)/4 at hrHi
      linarith only [hrHi,hvNeg,huNeg]
    have hVwt := regionI_outgoingRadiusErrorWeight hx hx₁ hKlo hqθ (sq_nonneg c) hY
    have hVsmall : |partialV S.domainEps S.radiusEps p - partialV S.domain S.radius p| ≤ ε*E₂/4 := by
      change _ ≤ C*ε*(S.radius p)^2*|u/v| ^(q+θ) at hV
      rw [abs_div] at hV
      calc
        _ ≤ C*ε*x^2*(x/|v|)^(q+θ) :=
          hV.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrB hrUp 2) (by positivity))
            (Real.rpow_nonneg (div_nonneg hx.le (abs_nonneg _)) _))
        _ = C*ε*(x^2*(x/|v|)^(q+θ)) := by ring
        _ ≤ C*ε*(Klo^(-(q+θ))*x^β) := mul_le_mul_of_nonneg_left hVwt (by positivity)
        _ = _ := by dsimp only [E₂]; ring
    have hRsmall : |S.radiusEps p-S.radius p| ≤ S.radius p*(ε*E₃) := by
      change _ ≤ C*ε*(S.radius p)^2*x at hR
      calc
        _ ≤ S.radius p*(C*ε*(S.radius p*x)) := hR.trans_eq (by ring)
        _ ≤ S.radius p*(C*ε*x^2) := by
          gcongr
          exact (mul_le_mul_of_nonneg_right hrUp hx.le).trans_eq (by ring)
        _ ≤ _ := by
          dsimp only [E₃]
          rw [← Real.rpow_two]
          have hx' := Real.rpow_le_rpow_of_exponent_ge hx hx₁ hβ₂
          rw [mul_left_comm ε C,mul_assoc C ε]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx' hε.1.le) hC.le) hrB
    refine ⟨S.solution.2.2.2.2.2.1 p hpB,S.solutionEps.2.2.2.2.2.1 p hpE,
      (by linarith only [hd]),(by linarith only [hdE]),(hrLo.trans_eq (sameR hpB')),hrUp,
      (hCe.1 p hpE).1,?_,?_,hLogBg',?_,?_,?_⟩
    · rwa [sameO hpB'] at hLo
    · rwa [sameO hpB'] at hHi
    · exact hLog.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx₁ hα) (mul_nonneg hC.le hε.1.le)).trans_eq (by dsimp only [E₁]; ring))
    · have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ ε*E₂ by dsimp only [E₂]; positivity [hε.1,hKlo,hx])
      nlinarith only [(le_abs_self _).trans hVsmall,h]
    · nlinarith only [(le_abs_self _).trans hRsmall])
  refine le_trans ?_ hProof
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (hWidth u hu).1.1] at hv
  have hp := hMap hv
  have hs := hSameRegion (u,v) hp
  dsimp only
  rw [hs.1,hs.2.1,← hOeq _ (hIncl hp),← hReq _ (hIncl hp)]

end CriticalCollapse.Cond.FirstStripMargin
