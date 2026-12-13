module

public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.CondIIF_PHI.Chart
public import CriticalCollapse.Proofs.CondIIF_PHI.Matching
public import CriticalCollapse.Proofs.CondIIF_PHI.Characteristics
public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.NCData.DifferenceOperators
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarUniformCoefficients
import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
import CriticalCollapse.Proofs.RrChainB.DBConstructed

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain MiscBGB MeasureTheory DoubleNull

set_option autoImplicit false

private theorem incomingBeforeCutoff {u ε : ℝ} (hu : u < 0) (hU : |u| < 1)
    (hε : 0 < ε) (he : ε < eps1 u) : u < uEps ε := by
  have huabs := abs_pos.mpr hu.ne
  have hinv : 1 < 1 / |u| := (one_lt_div huabs).2 hU
  have hlog : 0 < Real.logb 2 (1 / |u|) := Real.logb_pos (by norm_num) hinv
  have hf := (lt_div_iff₀ hlog).mp he
  have hh : Real.logb 2 (1 / |u|) < 1 / ε := (lt_div_iff₀ hε).2 (by linarith)
  have hr := Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.2
    (neg_lt_neg hh)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (Real.logb 2 (1 / |u|)),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (one_div_pos.mpr huabs), one_div |u|, inv_inv] at hr
  rw [abs_of_neg hu] at hr
  simpa only [uEps,neg_neg] using neg_lt_neg hr

private theorem scalarChartTransfer {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} {S T De : Set (ℝ × ℝ)} {Ωb rb φb Ωe re φe : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV₀ : 0 < V₀)
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hSub : S ⊆ De) (hEps : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hImage : T = toUV n '' S) (hTDiff : UniqueDiffOn ℝ T)
    (hSD : S ⊆ b0D uIn) (hSneg : ∀ p ∈ S, p.2 < 0) :
    let D := b0D uIn
    let r := rb ∘ toUV n
    let φ := φb ∘ toUV n
    let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
    let R := re ∘ inv
    let Φ := φe ∘ inv
    let Oe := fun p => Ωe (inv p) * derivWithin (b0vOfV n) (Iio 0) p.2
    IsDoubleNullSolution 2 Λ T Ωb rb φb ∧ IsDoubleNullSolution 2 Λ T Oe R Φ ∧
    ∀ p ∈ S,
      let z := toUV n p
      let J := inverseJacobian n z.2
      (partialU T rb z = partialU D r p ∧ partialV T rb z = J * partialV D r p) ∧
      (partialU T φb z = partialU D φ p ∧ partialV T φb z = J * partialV D φ p) ∧
      (partialU T R z = partialU De re p ∧ partialV T R z = J * partialV De re p) ∧
      (partialU T Φ z = partialU De φe p ∧ partialV T Φ z = J * partialV De φe p) := by
  intro D r φ inv R Φ Oe
  have hBgSub : toUV n '' D ⊆ b0P n uIn V₀ := by
    rw [toUV_image_b0D (by omega : 1 ≤ n)]
    exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le.trans hV₀.le⟩
  have hBgT : T ⊆ toUV n '' D := hImage ▸ Set.image_mono hSD
  have hBgCommon := Model2.isDoubleNullSolution_mono
    (Trans.isDoubleNullSolution_of_le hBg (by norm_num : 2 ≤ 2) (by norm_num))
    (hBgT.trans hBgSub) hTDiff
  have hBgRaw := (B0ChainB.paperChart_solutionAndPartialV hn huIn hV₀ hBg).1
  have hBgPart {f F : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D)
      (hF : DifferentiableOn ℝ F (b0P n uIn V₀))
      (hRel : ∀ p ∈ D, F (toUV n p) = f p) {p : ℝ × ℝ} (hp : p ∈ S) :=
    powerChart_partials hn (D := D) (T := T) (fun q hq => hq.2.2) hBgRaw.2.1 hTDiff hBgT
      hRel hf (hF.mono hBgSub) (hImage ▸ ⟨p,hp,rfl⟩) (hSD hp)
  have hRadB {p : ℝ × ℝ} (hp : p ∈ S) :=
    hBgPart (f := r) (F := rb) (hBgRaw.2.2.2.1.of_le (by norm_num))
      (hBg.2.2.2.1.differentiableOn (by norm_num)) (fun _ _ => rfl) hp
  have hPhiB {p : ℝ × ℝ} (hp : p ∈ S) :=
    hBgPart (f := φ) (F := φb) (hBgRaw.2.2.2.2.1.of_le (by norm_num))
      (hBg.2.2.2.2.1.differentiableOn (by norm_num)) (fun _ _ => rfl) hp
  let rep := powerReparam hn 3 hSneg
  have hSDiff : UniqueDiffOn ℝ S :=
    rep.symm.uniqueDiffOn_image (by norm_num) (hImage ▸ hTDiff)
  have hEpsS := Model2.isDoubleNullSolution_mono hEps hSub hSDiff
  have hEpsSol : IsDoubleNullSolution 2 Λ T Oe R Φ := by
    rw [hImage]
    exact powerChart_solution hn hSneg hEpsS
  have hEpsPart {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f De)
      (hF : DifferentiableOn ℝ (f ∘ inv) T) {p : ℝ × ℝ} (hp : p ∈ S) :
      partialU T (f ∘ inv) (toUV n p) = partialU De f p ∧
      partialV T (f ∘ inv) (toUV n p) = inverseJacobian n (toUV n p).2 * partialV De f p := by
    have H := powerChart_partials hn (f := f) (F := f ∘ inv) hSneg hSDiff hTDiff (hImage ▸ subset_rfl)
      (fun q hq => congrArg f (inversePower_toUV hn (hSneg q hq))) (hf.mono hSub)
      (hImage ▸ hF) (hImage ▸ ⟨p,hp,rfl⟩) hp
    exact ⟨H.1.trans (Model2.partialU_subset hSub hSDiff hp
      (hf.differentiableOn one_ne_zero p (hSub hp))),
      H.2.trans (congrArg (inverseJacobian n (toUV n p).2 * ·)
        (Model2.partialV_subset hSub hSDiff hp (hf.differentiableOn one_ne_zero p (hSub hp))))⟩
  have hRadE {p : ℝ × ℝ} (hp : p ∈ S) :=
    hEpsPart (f := re) (hEps.2.2.2.1.of_le (by norm_num))
      (hEpsSol.2.2.2.1.differentiableOn (by norm_num)) hp
  have hPhiE {p : ℝ × ℝ} (hp : p ∈ S) :=
    hEpsPart (f := φe) (hEps.2.2.2.2.1.of_le (by norm_num))
      (hEpsSol.2.2.2.2.1.differentiableOn (by norm_num)) hp
  exact ⟨hBgCommon, hEpsSol, fun _ hp => ⟨hRadB hp, hPhiB hp, hRadE hp, hPhiE hp⟩⟩

/-- Express the characteristic estimates with the common constant and the audited
outgoing logarithm weight. -/
private theorem scalarBoundsWithLoss {n : ℕ} (hn : 1 ≤ n)
    {a θ η ε CQ CP C s t Q P : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    (ht : 0 < |t|) (ht1 : |t| ≤ 1) (hC1 : 1 ≤ C)
    (hCq : CQ ≤ C * θ⁻¹^2) (hCp : CP ≤ C * θ⁻¹^2)
    (hQ : |Q| ≤ CQ * ε * |s|^((a-1)/2-2*θ))
    (hP : |P| ≤ CP * ε *
      (|s|^(a+1-2*θ) + (1+Real.log (1/|t|)) * |t|^(n-1) * |s|^(-1/2:ℝ))) :
    let ellV := 1 + Real.log (1 / |t|)
    |Q| ≤ C * θ⁻¹^2 * ε * |s|^((a-1)/2-2*θ) ∧
    |P| ≤ C * θ⁻¹^2 * ε *
      (|s|^(a+1-2*θ) + ellV * |t|^((n:ℝ)-1) * |s|^(-(1/2:ℝ))) ∧
    ellV ≤ C * η⁻¹ * |t|^(-η) := by
  intro ellV
  have hEll0 : 0 ≤ ellV :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div ht).2 ht1))
  have hLog : ellV ≤ η⁻¹ * |t|^(-η) := by
    have h := Rrx294.rrP_one_add_log_le (one_div_pos.mpr ht) hη hη1
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h
    simpa only [one_div, ellV] using h
  have hPower : |t|^(n-1) = |t|^((n:ℝ)-1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  have hWeight : 0 ≤ |s|^(a+1-2*θ) + ellV * |t|^((n:ℝ)-1) * |s|^(-1/2:ℝ) :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (mul_nonneg (mul_nonneg hEll0 (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨hQ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq hε)
      (Real.rpow_nonneg (abs_nonneg _) _)), ?_, ?_⟩
  · rw [hPower] at hP
    simpa only [ellV, neg_div] using
      hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp hε) hWeight)
  · exact hLog.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (inv_nonneg.mpr hη.le) hC1) (Real.rpow_nonneg ht.le _))

/-- The two refined scalar estimates and exact transport equations on the
    audited first-strip carrier. The radius and bootstrap interfaces give
    the joint parameter range. Their pointwise rows are explicit inputs of
    the scalar interface. -/
theorem IIF_PHI_of_skel (h_IIF_R : Skel.IIF_R) (h_O2_BOOT : Skel.O2_BOOT) :
    Skel.IIF_PHI := by
  intro n hn Λ hΛ c α
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have ha : 7/8 ≤ c^2 ∧ c^2 < 1 := by
    rw [hc]
    have h := strip_exponent_margins hn
    exact ⟨h.1, sub_lt_self _ (by positivity : 0 < 1/(2*(n:ℝ)))⟩
  have hα : α = (c^2)*(c^2+1) := rfl
  obtain ⟨ηR,hηR,hηRa,-⟩ := h_IIF_R n hn Λ hΛ
  obtain ⟨ηO,hηO,-,-⟩ := h_O2_BOOT n hn Λ hΛ
  clear h_IIF_R h_O2_BOOT
  let η₀ := min ηR (min ηO 1)
  have hηa : η₀ ≤ (2-α)/40 := (min_le_left _ _).trans hηRa
  refine ⟨η₀,lt_min hηR (lt_min hηO one_pos),hηa,?_⟩
  intro η hη θ B hB C₀ hC₀ Cb₁ hCb₁ Cr hCr
  have hη1 : η ≤ 1 := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη' := hη.2.trans hηa
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < θ := div_pos hη.1 (by positivity)
  have htη : 2*θ ≤ η := by
    dsimp only [θ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg hη.1.le (show 0 ≤ 40*(n:ℝ)-2 by linarith)]
  have ht8 : θ ≤ 1/8 := by
    have ht1 : θ ≤ η / 4 := by
      dsimp only [θ]
      exact div_le_div_of_nonneg_left hη.1.le (by norm_num) (by linarith only [hnR])
    have hα0 : 0 ≤ α := by rw [hα]; positivity
    linarith only [ht1,hη',hα0]
  have hMargin : 2*θ ≤ 2-α := by linarith only [htη,hη',ht]
  have hθ1 : θ ≤ 1 := by linarith only [ht8]
  let K := Cr*θ⁻¹
  have hK : 0 < K := mul_pos hCr (inv_pos.mpr ht)
  obtain ⟨UL,EL,_,_,L,hUL,hUL1,_,hEL,hEL16,_,_,hL,HL⟩ :=
    firstStrip_actual_slice_geometry hn hΛ
  obtain ⟨UM,EM,CM,hUM,_,hEM,hEM16,hCM,HM⟩ := matchingP hn hΛ ht.le ht8 hB.le
  obtain ⟨CC,hCC,HC⟩ := iifPhi_uniform_scalar_coefficients (a := c^2) (L := L)
    ha.2.le ht ht8 hK.le (show 0 ≤ 2*C₀ by positivity)
    (show 0 ≤ 4*(n:ℝ) by positivity) hB.le
  let D₁ := B+CC+CM+8*Cb₁
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hBD : B ≤ D₁ := by dsimp [D₁]; linarith only [hCC,hCM,hCb₁]
  have hCCD : CC ≤ D₁ := by dsimp [D₁]; linarith only [hB,hCM,hCb₁]
  have hCMD : CM ≤ D₁ := by dsimp [D₁]; linarith only [hB,hCC,hCb₁]
  have hCbD : 8*Cb₁ ≤ D₁ := by dsimp [D₁]; linarith only [hB,hCC,hCM]
  obtain ⟨UQ,EQ,CQ,hUQ,_,hEQ,_,hCQ,HQ⟩ := boundQ hn hΛ ht ht8 hD₁
  obtain ⟨UP,EP,CP,hUP,_,hEP,_,hCP,HP⟩ := boundP hn hΛ ht.le ht8 hD₁ hCQ.le
  let Emax := 1 / (200 * (n : ℝ)^2)
  let U := min (1/2) (min UL (min UM (min UQ UP)))
  let E := min Emax (min EL (min EM (min EQ (min EP (12*K)⁻¹))))
  let C := 1+CQ+CP
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith only [hCQ,hCP]
  have hCq : CQ ≤ C*θ⁻¹^2 := by
    have hInv := (one_le_inv₀ ht).2 hθ1
    exact (show CQ ≤ C by dsimp [C]; linarith only [hCP]).trans
      (le_mul_of_one_le_right hC.le (by nlinarith only [hInv]))
  have hCp : CP ≤ C*θ⁻¹^2 := by
    have hInv := (one_le_inv₀ ht).2 hθ1
    exact (show CP ≤ C by dsimp [C]; linarith only [hCQ]).trans
      (le_mul_of_one_le_right hC.le (by nlinarith only [hInv]))
  have hU : 0 < U := lt_min (by norm_num) (lt_min hUL (lt_min hUM (lt_min hUQ hUP)))
  have hE : 0 < E := lt_min (by dsimp [Emax]; positivity)
    (lt_min hEL (lt_min hEM (lt_min hEQ (lt_min hEP (by positivity)))))
  have hUL' : U ≤ UL := by simp [U]
  have hUM' : U ≤ UM := by simp [U]
  have hUQ' : U ≤ UQ := by simp [U]
  have hUP' : U ≤ UP := by simp [U]
  have hEL' : E ≤ EL := by simp [E]
  have hEM' : E ≤ EM := by simp [E]
  have hEQ' : E ≤ EQ := by simp [E]
  have hEP' : E ≤ EP := by simp [E]
  have hECut : E ≤ (12*K)⁻¹ := by simp [E]
  refine ⟨C,hC,U,hU,E,hE,min_le_left _ _,?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBg hCenter ε hε d S T D Ω r φ
    De Ωe re φe hSub hEps γ γe dv dve ell X Y hRows hLogs hData
    inv R Φ scaled P Q hRadius hEnergy
  have hεpos : 0 < ε := hε.1
  have hIn {W : ℝ} (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨(neg_le_neg hW).trans huIn.1, huIn.2⟩
  have heE : ε ≤ E := hε.2.le.trans (min_le_left _ _)
  have he16 := heE.trans (hEL'.trans hEL16)
  have he1 : ε ≤ 1 := by linarith only [he16]
  have hce : d ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have huSmall : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huStrict := incomingBeforeCutoff huIn.2
    (huSmall.trans_lt ((min_le_left _ _ : U ≤ 1/2).trans_lt (by norm_num)))
    hε.1 (hε.2.trans_le (min_le_right _ _))
  have hS : S = {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps ε) ∧
      vCurveEps c Λ ε p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Λ ε (uEps ε)} :=
    firstStrip_eq_physical hΛ hε.1 hce
  have hT : T = firstStripCommonDomain n c Λ ε uIn := firstStrip_eq_common hΛ hε.1 hce
  have hImage : T = toUV n '' S := by rw [hT,hS]; rfl
  have hGeo := firstStripCommonDomain_geometry hn hc hΛ hε.1 he16 huStrict
  have hTDiff : UniqueDiffOn ℝ T := hT ▸ hGeo.1
  have hTClosure : T ⊆ closure (interior T) := hT ▸ hGeo.2
  have hInfo (p : ℝ × ℝ) (hp : p ∈ S) :
      p.1 ∈ Icc uIn (uEps ε) ∧ vCurveEps c Λ ε p.1 ≤ p.2 ∧
        p.2 ≤ vCurveEps c Λ ε (uEps ε) := by
    rw [hS] at hp
    exact hp
  have hSneg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 :=
    (hInfo p hp).2.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hce (uEps_neg hε.1))
  have hGeomAt (p : ℝ × ℝ) (hp : p ∈ S) :=
    HL ε uIn p.1 p.2 hε.1 (heE.trans hEL') (hIn hUL') (hInfo p hp).1
      (hInfo p hp).2.1 (hInfo p hp).2.2
  have hSD : S ⊆ D := by
    intro p hp
    have hAt := hGeomAt p hp
    have h0 := b0Vchart_neg (n := n) (hSneg p hp)
    have hIm := (hAt.2.2.2.2.2.2.2.2 _ ⟨le_rfl,hAt.2.2.2.1⟩).1
    have hIm' : toUV n p ∈ toUV n '' D := by
      simpa only [toUV,abs_of_neg h0,neg_neg] using hIm
    obtain ⟨q,hq,heq⟩ := hIm'
    have hqneg : q.2 < 0 := hq.2.2
    have hqp : q = p :=
      (inversePower_toUV hn hqneg).symm.trans
        ((congrArg (inversePower n) heq).trans (inversePower_toUV hn (hSneg p hp)))
    exact hqp ▸ hq
  let Oe := fun p => Ωe (inv p) * derivWithin (b0vOfV n) (Iio 0) p.2
  obtain ⟨hBgCommon, hEpsSol, hPullback⟩ :=
    scalarChartTransfer hn huIn.2 hV₀ hBg hSub hEps hImage hTDiff hSD hSneg
  have hRadB {p : ℝ × ℝ} (hp : p ∈ S) := (hPullback p hp).1
  have hPhiB {p : ℝ × ℝ} (hp : p ∈ S) := (hPullback p hp).2.1
  have hRadE {p : ℝ × ℝ} (hp : p ∈ S) := (hPullback p hp).2.2.1
  have hPhiE {p : ℝ × ℝ} (hp : p ∈ S) := (hPullback p hp).2.2.2
  have hBgU := hBgCommon.2.2.2.2.1.differentiableOn (by norm_num)
  have hQform (p : ℝ × ℝ) (hp : p ∈ S) :
      Q (toUV n p) = partialU De φe p - (1-ε)*partialU D φ p := by
    have hz : toUV n p ∈ T := by rw [hImage]; exact ⟨p,hp,rfl⟩
    change partialU T Φ (toUV n p) - partialU T scaled (toUV n p) = _
    rw [(hPhiE hp).1, GT03.partialU_const_mul _ (hTDiff _ hz) (hBgU _ hz), (hPhiB hp).1]
  have hPform (p : ℝ × ℝ) (hp : p ∈ S) :
      let μ := vEpsFactor n ε (toUV n p).2
      P (toUV n p) = inverseJacobian n (toUV n p).2 *
        (μ*(partialV De φe p-(1-ε)*partialV D φ p)+(1-ε)*(μ-1)*partialV D φ p) := by
    intro μ
    have hz : toUV n p ∈ T := by rw [hImage]; exact ⟨p,hp,rfl⟩
    change μ*partialV T Φ (toUV n p) - partialV T scaled (toUV n p) = _
    rw [(hPhiE hp).2, GT03.partialV_const_mul _ (hTDiff _ hz) (hBgU _ hz), (hPhiB hp).2]
    ring
  have hCurve (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : (u,vCurve d Λ u) ∈ S := by
    have hcurve (x : ℝ) : vCurveEps c Λ ε x = vCurve d Λ x := firstStrip_epsilon_curve_eq hce x
    rw [hS, ← hcurve]
    refine ⟨hu,le_rfl,?_⟩
    rw [hcurve, hcurve]
    have ht := uEps_neg hε.1
    refine (Riixi300.vCurve_le_iff_le_uCurve hce hΛ (hu.2.trans_lt ht)
      (by rw [← hcurve]; exact vCurveEps_neg _ _ _ _ hΛ hce ht)).2 ?_
    rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hΛ ht]
    exact hu.2
  have hMatchingQ (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      |Q (u,b0Vchart n (vCurveEps c Λ ε u))| ≤ D₁*ε*|u|^((c^2-1)/2-2*θ) := by
    have hp := hCurve u hu
    have hu0 := hu.2.trans_lt (uEps_neg hε.1)
    have huabs : |u| ≤ U := by rw [abs_of_neg hu0]; linarith only [hu.1,huIn.1]
    rw [firstStrip_epsilon_curve_eq hce]
    change |Q (toUV n (u,vCurve d Λ u))| ≤ _
    rw [hQform _ hp]
    exact (iifPhi_Q_curve_datum (abs_pos.mpr hu0.ne) (huabs.trans (hUL'.trans hUL1))
      hε.1.le hB.le (by simpa only [hα] using hMargin) (hData u hu).2.1).trans (by gcongr)
  have hMatchingP (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      let V := b0Vchart n (vCurveEps c Λ ε u)
      |P (u,V)| ≤ D₁*ε*(|u|^(c^2+1-2*θ)+
        (1+Real.log (1/|u|))*|V|^(n-1)*|u|^(-1/2:ℝ)) := by
    have hp := hCurve u hu
    have hu0 := hu.2.trans_lt (uEps_neg hε.1)
    have huabs : |u| ≤ U := by rw [abs_of_neg hu0]; linarith only [hu.1,huIn.1]
    have H := HM ε u hε.1 (heE.trans hEM') hu.2 (huabs.trans hUM')
    dsimp only at H
    rw [firstStrip_epsilon_curve_eq hce] at H ⊢
    have hRaw := hData u hu
    have hULog : 0 ≤ 1+Real.log (1/|u|) :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div (abs_pos.mpr hu0.ne)).2
        (huabs.trans (hUL'.trans hUL1))))
    have hBound := H (partialV D φ (u,vCurve d Λ u)) (partialV De φe (u,vCurve d Λ u))
      (P (toUV n (u,vCurve d Λ u))) (by simpa only [Prod.snd,neg_div] using hRaw.1)
      (by simpa only [hα] using hRaw.2.2)
      (hPform _ hp)
    exact hBound.trans (by gcongr)
  have hTinfo (z : ℝ × ℝ) (hz : z ∈ T) :
      0 < |z.1| ∧ |z.1| ≤ 1 ∧ z.2 < 0 ∧ |z.2| ≤ 1 ∧
        ε*(ell z.1-Real.log |z.2|) ≤ L := by
    rw [hImage] at hz
    obtain ⟨p,hp,rfl⟩ := hz
    have hg := hGeomAt p hp
    exact ⟨hg.1,hg.2.1,b0Vchart_neg (hSneg p hp),hg.2.2.2.1.trans hg.2.2.2.2.1,
      (hg.2.2.2.2.2.2.2.2 _ ⟨le_rfl,hg.2.2.2.1⟩).2.1⟩
  have hBData (z : ℝ × ℝ) (hz : z ∈ T) :
      |z.1|/3 ≤ rb z ∧ rb z ≤ |z.1| ∧ |partialU T rb z| ≤ 1 ∧
      0 < partialV T rb z ∧ 0 < partialV T R z ∧
      partialV T rb z ≤ B*(|z.1|^(c^2+2)+|z.2|^(2*n-1)) ∧
      |partialU T φb z| ≤ B*|z.1|^(-1:ℝ) ∧
      |partialV T φb z| ≤ B*(|z.2|^((n:ℝ)-1)*|z.1|^(-1/2:ℝ)+|z.1|^(c^2+1)) ∧
      |Real.log (vEpsFactor n ε z.2*partialV T R z)-Real.log (partialV T rb z)| ≤
        (2*C₀)*ε*ell z.1 := by
    rw [hImage] at hz
    obtain ⟨p,hp,rfl⟩ := hz
    have hbg := hRows p hp
    have hlog := (hLogs p hp).2
    have hj : inverseJacobian n (toUV n p).2 = 2*(n:ℝ)*|p.2|^(c^2) := by
      simp only [inverseJacobian,toUV,c,background_chart_power_weight hn]
    have hj0 : 0 < inverseJacobian n (toUV n p).2 := by
      rw [hj]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (hSneg p hp).ne) _)
    have hi : RrChainC.firstStripIndex c ε = nEps n ε := by
      unfold RrChainC.firstStripIndex NCData.nEps cEps
      rw [mul_pow,hc]
    have hdv : partialV T rb (toUV n p) = dv p := by
      rw [(hRadB hp).2,hj]; rfl
    have hdve : vEpsFactor n ε (toUV n p).2 * partialV T R (toUV n p) = dve p := by
      rw [(hRadE hp).2, ← mul_assoc]
      change vEpsFactor n ε (b0Vchart n p.2) * inverseJacobian n (b0Vchart n p.2) * partialV De re p = _
      rw [inverseJacobian,firstStrip_own_chart_jacobian hn (hSneg p hp)]
      change _ = chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re p
      rw [chartVPartial,hi]
    have hφv : partialV T φb (toUV n p) = chartVPartial n (c^2) D φ p := by
      rw [(hPhiB hp).2,hj]; rfl
    have hY : Y p.2 = |(toUV n p).2|^(2*n-1) := by
      dsimp only [Y,toUV]
      rw [← background_chart_power_weight hn, ← Real.rpow_natCast,
        Nat.cast_sub (by omega : 1 ≤ 2*n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    refine ⟨hbg.2.2.1,hbg.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [(hRadB hp).1]; exact hbg.2.2.2.2.1
    · rw [(hRadB hp).2]; exact mul_pos hj0 hbg.1
    · rw [(hRadE hp).2]; exact mul_pos hj0 hbg.2.1
    · rw [hdv, ← hY]; exact hbg.2.2.2.2.2.2.1
    · rw [(hPhiB hp).1]; exact hbg.2.2.2.2.2.2.2.2.1
    · rw [hφv]; simpa only [toUV,neg_div] using hbg.2.2.2.2.2.2.2.2.2
    · rwa [hdve,hdv]
  have hRange (z : ℝ × ℝ) (hz : z ∈ T) : |z.1|/4 ≤ R z ∧ R z ≤ 5*|z.1|/4 :=
    firstStrip_scalar_radius_range (hTinfo z hz).1 (hTinfo z hz).2.1
      (by linarith only [ha.1,ht8]) hK hε.1.le (heE.trans hECut)
      (hBData z hz).1 (hBData z hz).2.1 (hRadius z hz).1
  have hRadPos (z : ℝ × ℝ) (hz : z ∈ T) : 0 < rb z :=
    (div_pos (hTinfo z hz).1 (by norm_num : 0 < (3:ℝ))).trans_le (hBData z hz).1
  have hPhiBounds (z : ℝ × ℝ) (hz : z ∈ T) :
      |partialU T φb z| ≤ D₁*|z.1|^(-1:ℝ) ∧
      |partialV T φb z| ≤ D₁*(|z.2|^((n:ℝ)-1)*|z.1|^(-1/2:ℝ)+|z.1|^(c^2+1)) :=
    ⟨(hBData z hz).2.2.2.2.2.2.1.trans (by gcongr),
      (hBData z hz).2.2.2.2.2.2.2.1.trans (by gcongr)⟩
  have hCoeff (z : ℝ × ℝ) (hz : z ∈ T) := by
    obtain ⟨hu,hu1,hv0,hv1,hScale⟩ := hTinfo z hz
    obtain ⟨hr,_,hru,hrv,hRev,hBb,_,_,hLog⟩ := hBData z hz
    let μ := vEpsFactor n ε z.2
    let ellTotal := ell z.1 - Real.log |z.2|
    have hMu := iifR_vEpsFactor_log (by omega : 1 ≤ n) hε.1.le he1 hv0 hv1
    have hLV : Real.log |z.2| ≤ 0 := Real.log_nonpos (abs_nonneg _) hv1
    have hLU : 0 ≤ Real.log (1/|z.1|) := Real.log_nonneg ((one_le_div hu).2 hu1)
    have hTotal : 1 ≤ ellTotal := by dsimp [ellTotal,ell]; linarith only [hLV,hLU]
    have hEllLe : ell z.1 ≤ ellTotal := by dsimp [ellTotal]; linarith only [hLV]
    have hOwnScale := (mul_le_mul_of_nonneg_left hEllLe hε.1.le).trans hScale
    have hMuLog : |Real.log μ| ≤ (4*(n:ℝ))*ε*ellTotal :=
      hMu.2.trans (mul_le_mul_of_nonneg_left (by dsimp [ellTotal,ell]; linarith only [hLU]) (by positivity))
    have hPower : ell z.1 ≤ θ⁻¹*|z.1|^(-θ) := by
      have h := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hu) ht hθ1
      rw [one_div,Real.inv_rpow hu.le,← Real.rpow_neg hu.le] at h
      simpa only [ell,one_div] using h
    exact HC |z.1| (|z.2|^(2*n-1)) ε (rb z) (R z) (partialU T rb z) (partialU T R z)
      (partialV T rb z) (partialV T R z) μ (ell z.1) ellTotal
      hu hu1 (by positivity) hε.1.le he1 (by linarith only [ha.1,ht8])
      hr (hRange z hz).1 hru hrv hRev hMu.1 hTotal hEllLe hPower
      hOwnScale hScale (hRadius z hz).1 (hRadius z hz).2 hBb hLog hMuLog
  have hSharpEnergy (z : ℝ × ℝ) (hz : z ∈ T) :
      (∫ V in b0Vchart n (vCurveEps c Λ ε z.1)..z.2, (P (z.1,V))^2) +
        (∫ u in z.1..uCurve (cEps c ε) Λ (b0vOfV n z.2),
          ∫ V in b0Vchart n (vCurveEps c Λ ε u)..z.2, |u|⁻¹*(P (u,V))^2) ≤
        D₁*ε^2*|z.1|^(α+c^2-1-4*θ) := by
    have hbase := hEnergy z hz
    dsimp only [EpsChainB.differenceEnergyV] at hbase
    simp only [sq_abs] at hbase
    exact hbase.trans (by gcongr)
  have HQ' := HQ ε uIn hε.1 (heE.trans hEQ') (hIn hUQ') huStrict
  have HP' := HP ε uIn hε.1 (heE.trans hEP') (hIn hUP') huStrict
  dsimp only at HQ' HP'
  rw [← hT] at HQ' HP'
  have hQ := HQ'
    Ωb rb φb Oe R Φ hBgCommon hEpsSol hRange hRadPos hPhiBounds
    (fun z hz => by
      obtain ⟨h₁,h₂,h₃,_,_,_⟩ := hCoeff z hz
      have hi := hTinfo z hz
      have hL0 : 0 ≤ 1+Real.log (1/|z.1|)-Real.log |z.2| := by
        have h₁ := Real.log_nonneg ((one_le_div hi.1).2 hi.2.1)
        have h₂ := Real.log_nonpos (abs_nonneg _) hi.2.2.2.1
        linarith only [h₁,h₂]
      exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr),h₃.trans (by gcongr)⟩)
    hSharpEnergy hMatchingQ
  have hP := HP'
    Ωb rb φb Oe R Φ hBgCommon hEpsSol hRange hRadPos hPhiBounds
    (fun z hz => by
      obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hCoeff z hz
      exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr),h₃.trans (by gcongr)⟩)
    hQ hMatchingP
  intro z hz μ ellV A Bε Bc Ab Bb G H
  obtain ⟨hu,_,hv,hv1,_⟩ := hTinfo z hz
  have hn1 : 1 ≤ n := by omega
  have hre : 0 < R z := (div_pos hu (by norm_num : (0:ℝ) < 4)).trans_le (hRange z hz).1
  have hMu := EpsChainB.vEpsFactor_pos hn1 hε.1.le he1 hv
  have htps := iifPhi_common_chart_identities hv.ne hBgCommon hEpsSol hz
    (hTClosure hz) (hRadPos z hz).ne' hre.ne' hMu.ne'
  have hBounds := scalarBoundsWithLoss (a := c^2) (s := z.1) (t := z.2)
    hn1 hη.1 hη1 hεpos.le (abs_pos.mpr hv.ne) hv1 hC1 hCq hCp (hQ z hz) (hP z hz)
  exact ⟨hBounds.1, hBounds.2.1, hBounds.2.2, htps.1, htps.2⟩

end CriticalCollapse.Cond
