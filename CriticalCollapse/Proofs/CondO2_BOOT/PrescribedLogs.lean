module

public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.FrontierRIE.LogLapseBoundary
public import CriticalCollapse.Proofs.O2Chain.J2Boundary
import CriticalCollapse.Proofs.O2Chain.Boundary
import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.Prio12.BackgroundEpsilonCurve
public import CriticalCollapse.Proofs.Skel.BG_CEPS_JQ
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
public import CriticalCollapse.Proofs.CondO2_M2.SeedMatching
public import CriticalCollapse.Proofs.CondO2_ID.FirstStrip
public import CriticalCollapse.Proofs.Skel.O2_MJ
import CriticalCollapse.Proofs.CondO2_ID.Main
import CriticalCollapse.Proofs.O2Chain.Smallness
public import CriticalCollapse.Proofs.CondO2_J2.Main
public import CriticalCollapse.Proofs.CondBG_CEPS_JQ.Main
public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.O2_M2

@[expose] public section
namespace CriticalCollapse.Cond.O2Boot

open Set B0 B0x287 Elem RiEps NCData MiscBGB RrChainA DoubleNull LocRi191 Ri211

set_option autoImplicit false

/-- Transfer the renormalized lapse by restriction to a source domain on
which both lapse and radius agree, including the matching boundary. -/
private theorem matchingGammaEq {I D E : Set (ℝ × ℝ)} {O R O' R' : ℝ × ℝ → ℝ}
    (hi : UniqueDiffOn ℝ I) (hD : I ⊆ D) (hE : I ⊆ E)
    (hr : DifferentiableOn ℝ R D) (hr' : DifferentiableOn ℝ R' E)
    (hO : EqOn O O' I) (hR : EqOn R R' I) :
    EqOn (Model2.renormLapse D O R) (Model2.renormLapse E O' R') I := by
  intro p hp
  have h := partialV_congr hR hp
  rw [Model2.partialV_subset hD hi hp (hr p (hD hp)),
    Model2.partialV_subset hE hi hp (hr' p (hE hp))] at h
  exact congrArg₂ (· / ·) (hO hp) h

/-- Proposition 6.4, L.2582–2602. The outgoing derivative of the
normalized logarithmic lapse difference on the prescribed matching curve
has the integrable Region I loss, using the full physical derivatives. -/
theorem firstStrip_prescribedBoundaryLogDerivative {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0:ℝ) ((2-alphaC (b0c n))/40)) :
    let c := b0c n
    let θ := η / (40*(n:ℝ))
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ →
    ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEps uIn t c Λ ε
      ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      I ⊆ D → D ⊆ b0D uIn → IsDoubleNullSolution 3 Λ D Ωe re φe →
      HasCenterData D (phiCenterLog d) Ωe re φe →
      (∀ v, (t,v) ∈ I → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
      (∀ u ∈ Icc uIn t, let p := (u,vCurve d Λ u)
        0 < partialV D re p ∧ 0 < partialV (b0D uIn) r p) →
      ∀ u ∈ Icc uIn t,
        let v := vCurve d Λ u
        let δℓ := logarithmicGammaDifference (Model2.renormLapse (b0D uIn) Ω r)
          (Model2.renormLapse D Ωe re) ε
        |partialV D δℓ (u,v)| ≤ C*ε*|u|^(2-alphaC c-8*θ)/|v| := by
  intro c θ
  have hcn := b0c_sq_eq n hn
  have hα : alphaC c = ((2*(n:ℝ)-1)/(2*n))*(((2*(n:ℝ)-1)/(2*n))+1) := by
    simp only [alphaC,c,hcn]
  obtain ⟨C,hC,UD,hUD,eD,heD,HD⟩ := FrontierRIE.o2RiL1 hn hΛ η
    ⟨hη.1,by simpa only [← hα,c] using hη.2⟩
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UD (min UG (bgSourceCutoff hn hΛ))
  let eΛ := 1/(16*(1+|Real.log |Λ| / Real.log 4|))
  let e := min eD (min (1/16) eΛ)
  have huG : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have he16 : e ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨U,lt_min hUD (lt_min hUG.1 (bgSourceCutoff_pos hn hΛ)),
    e,lt_min heD (lt_min (by norm_num) (by dsimp [eΛ]; positivity)),C,hC,?_⟩
  intro uIn hu Ω r φ hBg hBC ε he t d I D Ωe re φe hiD hDB hs hCe hT hpv
  have cone {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {a : ℝ} (h : e ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have hc := b0c_sq_eq n hn
  obtain ⟨hut,hWidth,_⟩ := HG c hc uIn (cone huG) ε (cut he16)
  obtain ⟨Z,hZ,hZE,hZO,hZR,hZφ,_,hCZ,hRows⟩ :=
    HD c hc uIn (cone (min_le_left _ _)) ε (cut (min_le_left _ _))
  change Z.domainEps = I at hZE
  obtain ⟨ha,hb⟩ := rrP_sourceParameterBounds hn hc
  have hiZ : I ⊆ Z.domain := by
    rw [hZ]
    apply rrP_enlargedRegionInclusion hΛ ha hb he.1
      ((cut he16).2.trans_le (min_le_left _ _)).le
    · exact (neg_le_neg (huG.trans (hUG.2.trans (by norm_num)))).trans hu.1
    · exact (he.2.trans_le (min_le_left _ _)).le.trans
        ((min_le_right _ _).trans (min_le_right _ _))
  have hiB : I ⊆ b0D uIn := by
    intro p hp
    have hz := hZ ▸ hiZ hp
    exact ⟨hp.1,hp.2.2.1,hz.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos (div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hz.2.1.ne) _)))⟩
  have hBG := BnChainA.bnasm_regionI_background_agreement hn hΛ
    (cone ((min_le_right _ _).trans (min_le_right _ _))) hBg hBC
  have hrZ : EqOn Z.radius r I :=
    fun p hp => (hZR (hiZ hp)).trans (hBG p (hiB hp)).2.1.symm
  have hφZ : EqOn Z.phi φ I := by
    intro p hp
    rw [hZφ (hiZ hp)]
    simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul] using
      (hBG p (hiB hp)).2.2.symm
  have hZSol := hZE ▸ Z.solutionEps
  have hIC := hasCenterData_restrict (gtContU_solution_two hs) hCe hiD hZSol.2.1
  have hCone v (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      re (t,v) = Z.radiusEps (t,v) ∧ φe (t,v) = Z.phiEps (t,v) := by
    have hp : (t,v) ∈ I := ⟨hut.le,le_rfl,hv⟩
    rw [Z.radius_data v hv,Z.scalar_data v hv,hrZ hp,hφZ hp]
    exact hT v hp
  have hZCentre : HasCenterData I (phiCenterLog (cEps c ε)) Z.OmegaEpsSq Z.radiusEps Z.phiEps := hZE ▸ hCZ
  have hZpos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) : 0 < partialV I Z.radiusEps (t,v) := by
    rw [← hZE,Z.dRadius_eq hv]
    exact Z.dRadius_pos v hv
  have hEq := r63b4_prescribedRegionI_eq hΛ (uEps_neg he.1) hut.le Z.hab
    (Model2.isDoubleNullSolution_mono hs hiD hZSol.2.1) hZSol hIC hZCentre
    (fun v hv => (hCone v hv).1) (fun v hv => (hCone v hv).2)
    hZpos
  have hΩZ : EqOn Z.OmegaSq Ω I := fun p hp => (hZO (hiZ hp)).trans (hBG p (hiB hp)).1.symm
  have hG := matchingGammaEq hZSol.2.1 hiZ hiB
    (Z.solution.2.2.2.1.differentiableOn (by norm_num)) (hBg.2.2.2.1.differentiableOn (by norm_num))
    hΩZ hrZ
  have hGe := matchingGammaEq hZSol.2.1 (show I ⊆ Z.domainEps by rw [hZE]) hiD
    (Z.solutionEps.2.2.2.1.differentiableOn (by norm_num)) (hs.2.2.2.1.differentiableOn (by norm_num))
    (fun p hp => (hEq p hp).1.symm) (fun p hp => (hEq p hp).2.1.symm)
  have hlogEq (p : ℝ × ℝ) (hp : p ∈ I) : logarithmicGammaDifference
      (Model2.renormLapse Z.domain Z.OmegaSq Z.radius)
      (Model2.renormLapse Z.domainEps Z.OmegaEpsSq Z.radiusEps) ε p =
      logarithmicGammaDifference (Model2.renormLapse (b0D uIn) Ω r) (Model2.renormLapse D Ωe re) ε p := by
        simp only [logarithmicGammaDifference,hG hp,hGe hp]
  have hd : d ≠ 0 := mul_ne_zero (by
    have hh := (cut he16).2.trans_le (min_le_left _ _)
    linarith only [hh] : 1-ε ≠ 0) (b0Par_c_pos n hn).ne'
  have hCurve (u : ℝ) (hu' : u ∈ Icc uIn t) : (u,vCurveEps c Λ ε u) ∈ O2Chain.firstStrip c Λ uIn ε := by
    rw [Eps290.vCurveEps_eq_vCurve]
    exact ⟨hu'.1,hu'.2.trans_lt (uEps_neg he.1),le_rfl,
      (O2Chain.o2Mj_curveMonotone (sq_pos_of_ne_zero hd) hΛ).monotoneOn
        (hu'.2.trans (uEps_neg he.1).le) (uEps_neg he.1).le hu'.2⟩
  intro u hu' v dl
  have hp : (u,v) ∈ I := by
    have h : (u,vCurveEps c Λ ε u) ∈ I := ⟨hu'.1,hu'.2,(hWidth u hu').le,le_rfl⟩
    simpa only [v,d,Eps290.vCurveEps_eq_vCurve] using h
  have hread := hRows _ subset_rfl hCurve u hu'
  have heqV := partialV_congr (show EqOn _ _ I from fun _ hz => hlogEq _ hz) hp
  have hdE := O2Chain.o2RiL1_logLapse_differentiable (gtContU_solution_two hs) (hiD hp) (hpv u hu').1.ne'
  have hdB := O2Chain.o2RiL1_logLapse_differentiable (gtContU_solution_two hBg) (hiB hp) (hpv u hu').2.ne'
  have hdf : DifferentiableWithinAt ℝ dl D (u,v) :=
    hdE.sub (((hdB.mono hDB).const_mul _).const_add _)
  rw [Model2.partialV_subset hiD hZSol.2.1 hp hdf] at heqV
  rw [← heqV]
  rw [← hZE]
  simpa only [Eps290.vCurveEps_eq_vCurve,v,d,div_eq_mul_inv,hα,θ] using hread

open Set MeasureTheory B0 B0x287 Elem NCData Ri211 O2Chain

/-- Proposition 6.4. The uniform J and Q estimates on the standing background
apply to every point of the first strip, with the perturbed matching curve as base. -/
theorem firstStrip_backgroundIntegrals {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ B > 0, ∃ U > 0, ∃ E > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
      HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) E, a ≤ uEps ε →
        let d := cEps c ε
        let D := b0D a
        let Ω := paperLapse n Ωb
        let r := rb ∘ toUV n
        let φ := φb ∘ toUV n
        let γ := Model2.renormLapse D Ω r
        ∀ p ∈ RrChainC.firstStrip c Λ a ε,
          |printedJ D Ω r φ c d Λ p.1 p.2| +
            |∫ s in p.1..uCurve d Λ p.2, |Λ|/4 * |s| * γ (s,vCurve d Λ s)| ≤
            B * |p.1|^(2-alphaC c) := by
  intro c
  obtain ⟨Uj,hUj,_,_,Ej,hEj,_,B,hB,_,HJ⟩ := (BG_CEPS_JQ_of_skel o2Id_firstStripIdentities) n hn Λ hΛ
  obtain ⟨Ec,hEc,hEc20,_,Uc,hUc,_,_,HC⟩ := Prio12.bgCeps_standing hn hΛ
  obtain ⟨_,_,_,Uw,hUw,_,_,HW⟩ := MiscBGA.bgCeps_background_of_inputs n hn c Λ hΛ (b0Par_c_sq n hn)
  let U := min Uj (min Uc Uw)
  let E := min Ej Ec
  refine ⟨B,hB,U,lt_min hUj (lt_min hUc hUw),E,lt_min hEj hEc,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he ht d D Ω r φ γ p hp
  have cone {Z} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  let K := (4:ℝ)^(zC c) * |Λ|^(1/c^2)
  let Q := regionK (c^2) (K/4) a
  obtain ⟨_,_,_,hwide,_,_⟩ := HW a (cone (by simp [U,min_le_iff]))
  have hQD : Q ⊆ D := by
    have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    exact fun z hz => ⟨hz.1,hz.2.2.1,hz.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos (by positivity : 0 < K/4) (Real.rpow_pos_of_pos (abs_pos.mpr hz.2.1.ne) _)))⟩
  have hsol := Model2.isDoubleNullSolution_mono
    (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV hs).1 hQD (hwide 2 le_rfl).2.1
  have hK : (4:ℝ)^(zC c-1)*|Λ|^(1/c^2) = K/4 := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<4),Real.rpow_one]
    dsimp only [K]
    ring
  have H := HJ a (cone (min_le_left _ _)) V₀ hV Ωb rb φb hs hc
  rw [hK] at H
  have heC := he.2.le.trans (min_le_right Ej Ec)
  have hrow := H hsol ε ⟨he.1,le_min (he.2.le.trans (min_le_left _ _)) (heC.trans hEc20)⟩
    ⟨ht,uEps_neg he.1⟩ (fun u hu => by
      have h := (HC a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε ⟨he.1,heC⟩ u hu).1
      simpa only [Eps290.vCurveEps_eq_vCurve] using h)
  exact (hrow.2 p hp).2.2.2.2

open Set MeasureTheory B0 B0x287 Elem NCData Geom O2Chain

/-- Both logarithmic bootstrap improvements on a relatively past subset of
the prescribed development. The improved constant precedes all four input constants. -/
theorem firstStrip_prescribedLogImprovement (a3 : Skel.O2_A3) (m2 : Skel.O2_M2)
    (mj : Skel.O2_MJ) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    ∃ C > 0,
    ∀ M1 M2 M3 M4 : ℝ, 0 ≤ M1 → 0 ≤ M2 → 0 ≤ M3 → 0 ≤ M4 →
    ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let d := NCData.cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      let I := regionIEps uIn (uEps ε) c Λ ε
      uIn ≤ uEps ε → S ⊆ De → I ⊆ De → De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
      HasCenterData De (phiCenterLog d) Ωe re φe → HasCenterData I (phiCenterLog d) Ωe re φe →
      (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
        φe (uEps ε,v) = (1-ε)*φ (uEps ε,v)) →
      (∀ p ∈ S, 0 < partialV De re p) →
      ∀ T : Set (ℝ × ℝ), IsBPast S T →
      (∀ u ∈ Icc uIn (uEps ε), (u, vCurve d Λ u) ∈ T) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c ^ 2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d ^ 2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      (∀ p ∈ T,
        EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb (toUV n p) ≤
          M1 * ε ^ 2 * |p.1| ^ (α + c ^ 2 - 1 - 2 * η) ∧
        EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb (toUV n p) ≤
          M2 * ε ^ 2 * |p.1| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * η) ∧
        |Real.log (γe p / γ p)| ≤ M3 * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ M4 * ε * ell p.1) →
      ∀ p ∈ T,
        |Real.log (γe p / γ p)| ≤ C * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ C * ε * ell p.1 := by
  intro n hn Λ hΛ c α
  obtain ⟨A,hA,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨UM,hUM,EM,hEM,M,hM,HM⟩ := O2M2.prescribed_matching_logSlope hn hΛ
  obtain ⟨J,hJ,UJ,hUJ,EJ,hEJ,HJ⟩ := firstStrip_backgroundIntegrals hn hΛ
  obtain ⟨eG,_,UG,hUG,G,hG,hEG,HG⟩ := FrontierGT.bgCeps hn hΛ
  let EG := min eG (1 / 20 : ℝ)
  let B := max A (max M (max J (max G 1)))
  have hAB : A ≤ B := le_max_left _ _
  have hMB : M ≤ B := by simp [B,le_max_iff]
  have hJB : J ≤ B := by simp [B,le_max_iff]
  have hGB : G ≤ B := by simp [B,le_max_iff]
  have h1B : 1 ≤ B := by simp [B,le_max_iff]
  have hB := hA.trans_le hAB
  have ids := o2Id_firstStripIdentities
  obtain ⟨ηf,hηf,hηcap,HF⟩ := mj n hn Λ hΛ B hB 8 (by norm_num)
  obtain ⟨ηa,hηa,_,H₃⟩ := a3 n hn Λ hΛ B hB 8 (by norm_num)
  obtain ⟨ηm,hηm,_,H₄⟩ := m2 n hn Λ hΛ B hB
  obtain ⟨ηi,hηi,_,HI⟩ := ids n hn Λ hΛ
  let η₀ := min ηf (min ηa (min ηm ηi))
  refine ⟨η₀,lt_min hηf (lt_min hηa (lt_min hηm hηi)),(min_le_left _ _).trans hηcap,?_⟩
  intro η hη
  have eta {Z} (h : η₀ ≤ Z) : η ∈ Ioc (0:ℝ) Z := ⟨hη.1,hη.2.trans h⟩
  obtain ⟨CJ,hCJ,_,factor⟩ := HF η (eta (min_le_left _ _))
  obtain ⟨C₃,hC₃,a3cut⟩ := H₃ η (eta (by simp [η₀,min_le_iff]))
  obtain ⟨C₄,hC₄,read₄⟩ := H₄ η (eta (by simp [η₀,min_le_iff])) CJ hCJ
  obtain ⟨UI,hUI,EI,hEI,_,_,readI⟩ := HI η (eta (by simp [η₀,min_le_iff]))
  let C := max C₃ C₄
  refine ⟨C,hC₃.trans_le (le_max_left _ _),?_⟩
  intro M1 M2 M3 M4 h1 h2 h3 h4
  obtain ⟨UF,hUF,EF,hEF,readF⟩ := factor M1 M2 M3 M4 h1 h2 h3 h4
  obtain ⟨U₄,hU₄,E₄,hE₄,read₄⟩ := read₄ M3 M4 h3 h4
  obtain ⟨U₃,hU₃,E₃,hE₃,read₃⟩ := a3cut M1 M2 M3 M4 h1 h2 h3 h4
  let θ := η / (40*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  obtain ⟨Ud,hUd,Ed,hEd,L,hL,HD⟩ := firstStrip_prescribedBoundaryLogDerivative hn hΛ
    (η := η/2) ⟨half_pos hη.1,(half_le_self hη.1.le).trans ((eta (min_le_left _ _)).2.trans hηcap)⟩
  obtain ⟨Us,hUs,_,small⟩ := o2Boot_chooseSmallness (ι := Unit) (fun _ => L)
    (fun _ => 4*θ) (fun _ => by positivity) 1 one_pos
  let U := min (min 1 (min UG (min Ud Us))) (min UA (min UM (min UJ (min UI (min UF (min U₃ U₄))))))
  let E := min (min EA (min EG Ed)) (min EM (min EJ (min EI (min EF (min E₃ E₄)))))
  refine ⟨U,lt_min (lt_min one_pos (lt_min hUG (lt_min hUd hUs))) (lt_min hUA (lt_min hUM (lt_min hUJ (lt_min hUI (lt_min hUF (lt_min hU₃ hU₄)))))),
    E,lt_min (lt_min hEA (lt_min hEG hEd)) (lt_min hEM (lt_min hEJ (lt_min hEI (lt_min hEF (lt_min hE₃ hE₄))))),?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he d S D Ω r φ De Ωe re φe I ht hSD hID hDB hse hce hci
    htr hpos T hT hcurve γ γe dv dve ell Φ hboot
  have cone {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have raw {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 Z :=
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le h⟩
  have tr (v : ℝ) (hv : v ∈ Icc (uEps ε) (vCurveEps c Λ ε (uEps ε))) := htr v ⟨ht,le_rfl,hv⟩
  have hmatch := HM a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) De Ωe re φe hID hse hci tr
  have hbg := HA a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (raw (by simp [E,min_le_iff]))
  have hints := HJ a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (raw (by simp [E,min_le_iff])) ht
  have slope (p : ℝ × ℝ) (hp : p ∈ T) := And.intro (hpos p (hT.1 hp)) ((hbg p (hT.1 hp)).2.1)
  have ids := readI a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (cut (by simp [E,min_le_iff]))
    De Ωe re φe hSD (LocRi191.gtContU_solution_two hse) T hT hcurve slope
  have hone (u : ℝ) (hu : u ∈ Icc a (uEps ε)) : 1 ≤ ell u := by
    have hneg := hu.2.trans_lt (uEps_neg he.1)
    have hsmall : |u| ≤ 1 := by rw [abs_of_neg hneg]; linarith only [ha.1,hu.1,show U ≤ 1 by simp [U,min_le_iff]]
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (abs_pos.mpr hneg.ne)).mpr hsmall))
  have boundary (u : ℝ) (hu : u ∈ Icc a (uEps ε)) := hmatch u hu
  have HB (u : ℝ) (hu : u ∈ Icc a (uEps ε)) :
      γ (u,vCurve d Λ u) ∈ Icc (B⁻¹*|u|^(-(c^2*(d^2+1)))) (B*|u|^(-(c^2*(d^2+1)))) ∧
      |Real.log (γe (u,vCurve d Λ u) / γ (u,vCurve d Λ u))| ≤ B*ε*ell u := by
    obtain ⟨hg,_,_,_,_,hl,_⟩ := boundary u hu
    rw [Eps290.vCurveEps_eq_vCurve] at hg hl
    exact ⟨⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hM hMB) (by positivity)).trans hg.1,
      hg.2.trans (by gcongr)⟩,hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMB he.1.le) (zero_le_one.trans (hone u hu)))⟩
  have hjq (p : ℝ × ℝ) (hp : p ∈ T) := (hints p (hT.1 hp)).trans
    (mul_le_mul_of_nonneg_right hJB (Real.rpow_nonneg (abs_nonneg _) _))
  let X := fun u : ℝ => |u|^(c^2+2)
  let Y := fun v : ℝ => |v|^(c^2)
  have pointRows (p : ℝ × ℝ) (hp : p ∈ T) :
      0 < partialV D r p ∧ 0 < partialV De re p ∧
        dv p ≤ B * (X p.1 + Y p.2) ∧ γ p ≤ B * |p.1| ^ (-(2 : ℝ)) ∧
        Ω p ≤ B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) ∧
        |partialU D φ p| ≤ B / |p.1| ∧
        |chartVPartial n (c ^ 2) D φ p| ≤
          B * (|b0Vchart n p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2 : ℝ)) +
            |p.1| ^ (c ^ 2 + 1)) := by
    obtain ⟨hD,hv,_,_,_,_,hdv,hprod,hγ,hφu,hφv⟩ := hbg p (hT.1 hp)
    have hx : 0 < |p.1| := abs_pos.mpr (hD.2.1.trans_lt hD.2.2).ne
    have hy : 0 < |p.2|^(c^2) := Real.rpow_pos_of_pos (abs_pos.mpr hD.2.2.ne) _
    have hxW := Real.rpow_pos_of_pos hx (c^2+2)
    have hg : γ p ≤ A * |p.1|^(-2:ℝ) := by
      refine hγ.trans ((div_le_div_of_nonneg_left (by positivity) hxW (le_add_of_nonneg_right hy.le)).trans_eq ?_)
      rw [Real.rpow_add hx,Real.rpow_neg hx.le]
      field_simp <;> rfl
    have hid : γ p * dv p = ((2*(n:ℝ))*Ω p)*|p.2|^(c^2) := by
      change Ω p / partialV D r p * (2*(n:ℝ)*|p.2|^(c^2)*partialV D r p) = _
      have hrv : partialV D r p ≠ 0 := hv.ne'
      field_simp [hrv]
    change γ p * dv p ≤ A * |p.1|^(c^2) at hprod
    rw [hid] at hprod
    have hΩpos := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV hs).1.2.2.2.2.2.1 p hD
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hΩ : Ω p ≤ A*|p.1|^(c^2)*|p.2|^(-(c^2)) := by
      rw [Real.rpow_neg (abs_nonneg _),← div_eq_mul_inv]
      exact (le_div_iff₀ hy).mpr ((mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hΩpos.le (by linarith only [hn'])) hy.le).trans hprod)
    refine ⟨hv,hpos p (hT.1 hp),hdv.trans (by gcongr),hg.trans (by gcongr),
      hΩ.trans (by gcongr),?_,hφv.trans (by gcongr)⟩
    rw [Real.rpow_neg_one,← div_eq_mul_inv] at hφu
    exact hφu.trans (div_le_div_of_nonneg_right hAB hx.le)
  have curveRows (u : ℝ) (hu : u ∈ Icc a (uEps ε)) := by
    obtain ⟨_,_,hr,hre,_,_,_⟩ := boundary u hu
    rw [Eps290.vCurveEps_eq_vCurve] at hr hre
    exact And.intro (show |re (u,vCurve d Λ u)-r (u,vCurve d Λ u)| ≤ B*ε*|u|^(3:ℕ) from
      hre.trans (by gcongr <;> exact he.1.le)) (And.intro
      (show |r (u,vCurve d Λ u)-|u|/2| ≤ B*(|u|^(3:ℕ)+X u) from hr.trans (by gcongr))
      (And.intro (HB u hu).1.2 (HB u hu).2))
  have Grows := HG a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    ⟨he.1,(raw (Z := EG) (by simp [E,min_le_iff])).2.le⟩
  have deriv := HD a (cone (by simp [U,min_le_iff])) Ω r φ
    (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV hs).1 hc ε (cut (by simp [E,min_le_iff]))
    De Ωe re φe hID hDB hse hce htr (fun u hu => slope _ (hcurve u hu))
  have j2Rows (u : ℝ) (hu : u ∈ Icc a (uEps ε)) := by
    obtain ⟨hbr,_,_,_,_,hdv,_,_⟩ := Grows u hu
    rw [Eps290.vCurveEps_eq_vCurve] at hbr hdv
    have hu0 := hu.2.trans_lt (uEps_neg he.1)
    have hx := abs_pos.mpr hu0.ne
    have hxcut : |u| ≤ Us := by
      rw [abs_of_neg hu0]
      linarith only [hu.1,(cone (Z := Us) (by simp [U,min_le_iff])).1]
    have hsm := small () |u| ⟨hx,hxcut⟩
    have heq : 2-α-8*(η/2/(40*(n:ℝ))) = (2-α-8*θ) + 4*θ := by dsimp [θ]; ring
    have weight : L*ε*|u|^(2-α-8*(η/2/(40*(n:ℝ)))) ≤ B*ε*|u|^(2-α-8*θ) := by
      rw [heq,Real.rpow_add hx]
      calc
        _ = (L*|u|^(4*θ))*(ε*|u|^(2-α-8*θ)) := by ring
        _ ≤ B*(ε*|u|^(2-α-8*θ)) := mul_le_mul_of_nonneg_right (hsm.trans h1B)
          (mul_nonneg he.1.le (Real.rpow_nonneg (abs_nonneg u) _))
        _ = _ := by ring
    have dl := (deriv u hu).trans (div_le_div_of_nonneg_right weight (abs_nonneg _))
    have br := hbr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hGB (Real.rpow_nonneg (abs_nonneg u) _)) (abs_nonneg _))
    exact And.intro br (And.intro (HB u hu).1.1 (And.intro
      (show partialV D r (u,vCurve d Λ u) ∈ Icc (1/4:ℝ) 1 from ⟨hdv.1,hdv.2.trans (by norm_num)⟩) dl))
  have hfactor := readF a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) De Ωe re φe hSD (LocRi191.gtContU_solution_two hse)
    T hT hcurve pointRows curveRows j2Rows hboot
  have a3 := read₃ a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (cut (by simp [E,min_le_iff]))
    De Ωe re φe hSD (LocRi191.gtContU_solution_two hse) T hT hcurve pointRows curveRows j2Rows hboot hjq (fun p hp => by
      obtain ⟨_,_,_,_,_,_,_,_,_,rep⟩ := ids p hp
      exact ⟨(rep De Ωe re φe d (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.1,
        (rep D Ω r φ c (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.1⟩)
  have a4 := read₄ a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (cut (by simp [E,min_le_iff]))
    De Ωe re φe hSD hID hse hci tr T hT hcurve (fun p hp => by
      obtain ⟨hD,hv,_,_,_,hdlo,hdhi,_,hg,_,_⟩ := hbg p (hT.1 hp)
      have hx : 0 < |p.1| := abs_pos.mpr (hD.2.1.trans_lt hD.2.2).ne
      have hlo := (div_le_div_of_nonneg_left (by positivity) hA hAB).trans hdlo
      have hγ : γ p ≤ A*|p.1|^(-2:ℝ) := by
        refine hg.trans ((div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx (c^2+2))
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg p.2) (c^2)))).trans_eq ?_)
        rw [Real.rpow_add hx,Real.rpow_neg hx.le]
        field_simp <;> rfl
      exact ⟨hv,hpos p (hT.1 hp),⟨by simpa only [div_eq_inv_mul] using hlo,hdhi.trans (by gcongr)⟩,
        hγ.trans (by gcongr),(hboot p hp).2.2⟩) (fun u hu => by
      obtain ⟨_,hv,hr,hre,_,_,hl⟩ := boundary u hu
      rw [Eps290.vCurveEps_eq_vCurve] at hv hr hre hl
      exact ⟨(HB u hu).1,hv,hr.trans (by gcongr),hre.trans (by gcongr <;> exact he.1.le),(HB u hu).2,
        hl.trans ((mul_le_mul_of_nonneg_right hMB he.1.le).trans
          (le_mul_of_one_le_right (mul_nonneg hB.le he.1.le) (hone u hu)))⟩) hjq hfactor
    (fun p hp => (ids p hp).2.1) (fun p hp => by
      obtain ⟨_,_,_,_,_,_,_,_,_,rep⟩ := ids p hp
      exact ⟨(rep De Ωe re φe d (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.2.2,
        (rep D Ω r φ c (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.2.2⟩)
  intro p hp
  have hw := zero_le_one.trans (hone p.1 ⟨(hT.1 hp).1.1,(hT.1 hp).1.2.1⟩)
  exact ⟨(a3 p hp).2.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₃ C₄) he.1.le) hw),
    (a4 p hp).2.2.2.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right C₃ C₄) he.1.le) hw)⟩

end CriticalCollapse.Cond.O2Boot
