module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedNormalizedTestPast
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedRegionIBounds
public import CriticalCollapse.Proofs.EpsChainB.FirstStripMixedSweep
public import CriticalCollapse.Proofs.EpsChainB.FirstStripClippedInitial
public import CriticalCollapse.Proofs.EpsChainB.FirstStripGeometricContinuity
public import CriticalCollapse.Proofs.EpsChainB.FirstStripBootstrapInitial
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 Riixi300 B0 B0x287 Rrx294

/-- RR-64-B1, GT-CONT §2.9. The four improvements on the prescribed
mixed development yield coverage of the full closed negative triangle
and the improved sublevels in the common ambient derivative domains. -/
theorem rr64b1_prescribedMixedSweep {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)), ∀ X η : ℝ,
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let P := kM uIn t X
      let I := regionIEps uIn t c Λ eps
      let vCap := vCurveEps c Λ eps t
      let P₀ := kM uIn t vCap
      uIn < t → vCap ≤ X →
      ∀ (a₀ : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm →
      ∀ dev : BackwardDevelopment 3 Λ P (dataM uIn t X)
        centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
        (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
      IsMaximalBackwardDevelopment dev →
      let D := dev.domain
      let Ω := dev.lapse
      let r := dev.radius
      let φ := dev.scalar
      let B := S ∩ D
      let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
      let T := F '' B
      let VC := fun x : ℝ => -(K*|x|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
        partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
      let φC := fun u => φ (u,vCurve d Λ u)
      let Φ := phiA d Λ θ φC ∘ w
      let ψ := fun q => φ (w q)-Φ q
      let f := partialU T ψ
      let g := partialV T ψ
      let _γ := Model2.renormLapse D Ω r
      let q₁ := fun p : ℝ × ℝ =>
        ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
          (∫ q in Q (F p), |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)))/|p.1|^(RiiEps.energyOne m)
      let q₂ := fun p : ℝ × ℝ =>
        (∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2)/|p.1|^(RiiEps.energyTwo m)
      let q₃ := fun p : ℝ × ℝ =>
        |p.1|^(-β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)*
          |Ω p/max (partialV D r p) (1/8)-gammaA d Λ p|
      let q₄ := fun p : ℝ × ℝ =>
        |p.1|^(-β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))⁻¹*|partialV D r p-dvRA d Λ p|
      let q : Fin 4 → (ℝ × ℝ) → ℝ := ![q₁,q₂,q₃,q₄]
      UniqueDiffOn ℝ I → I ⊆ D → HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      P₀ ⊆ D ∧ (∀ i, ∀ p ∈ S, q i p ≤ 1/2) ∧
      ContDiffOn ℝ 3 Ω P₀ ∧ ContDiffOn ℝ 4 r P₀ ∧ ContDiffOn ℝ 3 φ P₀ := by
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨U₁,hU₁,e₁,he₁,he₁16,H,hH,H₁⟩ := rr64b1_prescribedNormalizedTestPast hn hΛ
  obtain ⟨UR,hUR,eR,heR,HR⟩ := rr64b1_prescribedRegionIBounds hn hΛ
  obtain ⟨UM,hUM,eM,heM,A,hA,HM⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨U₂,hU₂,H₂⟩ := firstStrip_mixedSweep_of_localBounds hΛ
  obtain ⟨U₃,hU₃,e₃,he₃,H₃⟩ := firstStrip_clippedInitialCoefficients n (b0c n) Λ A hnR hc' hΛ hA
  obtain ⟨e₄,he₄,_,H₄⟩ := firstStrip_perturbedIndexWindow n hnR
  obtain ⟨U₅,hU₅,H₅⟩ := firstStrip_continuationBoundary hΛ
  obtain ⟨U₆,hU₆,H₆⟩ := firstStrip_compactPastCover hΛ
  let U := min (min U₁ U₂) (min (min U₃ U₅) (min U₆ (min UM UR)))
  let e := min e₁ (min (min e₃ e₄) (min eM eR))
  refine ⟨U,lt_min (lt_min hU₁ hU₂) (lt_min (lt_min hU₃ hU₅) (lt_min hU₆ (lt_min hUM hUR))),
    e,lt_min he₁ (lt_min (lt_min he₃ he₄) (lt_min heM heR)),
    (min_le_left _ _).trans he₁16,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he X η c t d a b m β K S P I vCap P₀ hIn hCap
    a₀ XL Ωm rm φm hMix dev hMax D Ω r φ B F T VC uC Q w θ φC Φ ψ f g γ q₁ q₂ q₃ q₄ q
    hI hID hCI hData
  have hu' (u : ℝ) (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' (x : ℝ) (h : e ≤ x) : eps ∈ Ioo (0:ℝ) x :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans h)⟩
  have heCut (x : ℝ) (h : e ≤ x) : eps ∈ Ioo (0:ℝ) (min x (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have hU₃' : U ≤ U₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hU₅' : U ≤ U₅ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hU₆' : U ≤ U₆ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUM' : U ≤ UM := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have he₃' : e ≤ e₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have he₄' : e ≤ e₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have heM' : e ≤ eM := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heR' : e ≤ eR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ha,ha₁,_,_,_⟩ := H₄ c hc' eps
    ⟨he.1.le,(he' e₄ he₄').2.le⟩
  have ha₀ := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  obtain ⟨hUnion,hMeet,_,_,_,_⟩ := H₆ c eps he.1 ha uIn (hu' U₆ hU₆') X hCap
  change I ∪ S = P₀ at hUnion
  change I ∩ S = curveEps uIn t c Λ eps at hMeet
  have hS₀ : S ⊆ P₀ := hUnion ▸ subset_union_right
  have hSP : S ⊆ P := hS₀.trans (fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hCap⟩)
  have hSol : IsDoubleNullSolution 2 Λ D Ω r φ :=
    Trans.isDoubleNullSolution_of_le dev.solution (by norm_num) (by norm_num)
  obtain ⟨M₀,hKnown⟩ := HR uIn (hu' UR hUR') V0 hV0 Ωb rb φb hSb hCb eps (heCut eR heR')
    Ω r φ (Model2.isDoubleNullSolution_mono dev.solution hID hI) hCI hData
  have hCurve := HM uIn (hu' UM hUM') V0 hV0 Ωb rb φb hSb hCb eps (heCut eM heM')
    hI hID dev.solution hCI hData
  have hAbove := (H₅ c eps he.1 ha uIn (hu' U₅ hU₅') hIn).2
  have hRad (p : ℝ × ℝ) (hp : p ∈ B) : 0 < r p :=
    dev.positive p hp.2 (fun hc₀ => (ne_of_lt (hAbove p hp.1)) hc₀)
  have hMatch (u : ℝ) (hu : u ∈ Icc uIn t) : (u,vCurve d Λ u) ∈ B := by
    have hz : (u,vCurve d Λ u) ∈ curveEps uIn t c Λ eps :=
      ⟨hu.1,hu.2,(congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u).symm⟩
    have hz' : (u,vCurve d Λ u) ∈ I ∩ S := by rwa [hMeet]
    exact ⟨hz'.2,hID (hCurve u hu).1⟩
  have hCurveD (u : ℝ) (hu : u ∈ Icc uIn t) :
      (u,vCurve d Λ u) ∈ D ∧ 0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u) :=
    ⟨(hMatch u hu).2,hRad _ (hMatch u hu),(by norm_num : (0:ℝ) < 1/4).trans_le (hCurve u hu).2.1⟩
  obtain ⟨_,hT,_,_,_⟩ := firstStrip_coveredScalarRegularity hΛ he.1 hIn ha ha₁ hSol
    dev.relativeOpen hSP hCurveD
  have hb : 0 < b := sub_pos.mpr ha₁
  have hd := sq_pos_iff.mp ha₀
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hd p hp.1
  have hwT : w '' T = B := by
    change w '' (F '' B) = B
    rw [image_image]
    have hInv : EqOn (w ∘ F) id B := by
      intro p hp
      simp only [F,w,Function.comp_apply,id_eq,negativePowerChart_inverse hb.ne' (hNeg p hp),Prod.eta]
    change (w ∘ F) '' B = B
    rw [hInv.image_eq,image_id]
  have hB : UniqueDiffOn ℝ B := by
    rw [← hwT]
    apply (negativePowerChart_nullReparam (inv_pos.mpr hb) _ 2).uniqueDiffOn_image (by norm_num) hT
    rintro _ ⟨p,hp,rfl⟩
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hNeg p hp)) _)
  have hContE := firstStrip_coveredEnergyContinuity hΛ he.1 hIn ha ha₁ hSol
    dev.relativeOpen dev.past (RiiEps.energyOne m) (RiiEps.energyTwo m) hSP hCurveD
  have hContG := firstStrip_bootstrapCoefficientContinuity hΛ he.1 ha₀ ha₁ hSol
    (T := B) inter_subset_right inter_subset_left
  have hCont (i : Fin 4) : ContinuousOn (q i) (D ∩ S) := by
    rw [inter_comm]
    fin_cases i
    · exact hContE.1
    · exact hContE.2
    · exact hContG.1
    · exact hContG.2.1
  have hInitial (i : Fin 4) (p : ℝ × ℝ) (hp : p ∈ curveEps uIn t c Λ eps) : q i p ≤ 1 := by
    have hpy : p.2 = vCurveEps c Λ eps p.1 := hp.2.2
    have hpx : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he.1)
    have hz : (p.1,vCurve d Λ p.1) = p := Prod.ext rfl
      ((congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) p.1).symm.trans hpy.symm)
    have hMatchP := hMatch p.1 ⟨hp.1,hp.2.1⟩
    have hΩ : 0 < Ω p := hSol.2.2.2.2.2.1 p (hz ▸ hMatchP.2)
    have hν : 0 < partialV D r p := hz ▸ (hCurveD p.1 ⟨hp.1,hp.2.1⟩).2.2
    have hγ : 0 < γ p := div_pos hΩ hν
    have hModel : 0 < 4*|Λ|⁻¹*|p.1|^(-alphaC d) :=
      mul_pos (mul_pos (by norm_num) (inv_pos.mpr (abs_pos.mpr hΛ.ne)))
        (Real.rpow_pos_of_pos (abs_pos.mpr hpx.ne) _)
    have hTrace := hCurve p.1 ⟨hp.1,hp.2.1⟩
    have hSlope : |partialV D r p-1/2| ≤ A*|p.1|^β := hz ▸ hTrace.2.2.2.2.1
    have hLog : |Real.log (γ p) -
        (Real.log 2-2*d^2*Real.log (4*Real.sqrt (p.2/p.1)))| ≤ A*|p.1|^β := by
      have h : |Real.log (γ p/(4*|Λ|⁻¹*|p.1|^(-alphaC d)))| ≤ A*|p.1|^β :=
        hz ▸ hTrace.2.2.2.2.2.2
      rw [Real.log_div hγ.ne' hModel.ne',← curveC_log_gamma_exact ha₀ hΛ hpx] at h
      change |Real.log (γ p) - (Real.log 2-2*d^2*Real.log
        (4*Real.sqrt (vCurve d Λ p.1/p.1)))| ≤ A*|p.1|^β at h
      rwa [show vCurve d Λ p.1 = p.2 from congrArg Prod.snd hz] at h
    obtain ⟨_,h₃,h₄⟩ := H₃ eps (he' e₃ he₃')
      uIn (hu' U₃ hU₃') p hp (Ω p) (partialV D r p) hΩ hSlope hLog
    obtain ⟨h₁,h₂⟩ := firstStrip_bootstrapInitialEnergy hΛ ha ha₁ hpx f g
    have hE₁ : q₁ p ≤ 1 := by
      dsimp only [q₁,F]
      rw [hpy,h₁,zero_div]
      norm_num
    have hE₂ : q₂ p ≤ 1 := by
      dsimp only [q₂,F]
      rw [hpy,h₂,zero_div]
      norm_num
    fin_cases i
    · exact hE₁
    · exact hE₂
    · exact h₃.trans (by norm_num)
    · exact h₄.trans (by norm_num)
  exact H₂ c eps he.1 ha uIn (hu' U₂ ((min_le_left _ _).trans (min_le_right _ _)))
    X η hIn hCap a₀ XL Ωm rm φm hMix dev hMax hID q M₀ H hH.le hCont hKnown hInitial
    (fun G _ hPast _ hG hWeak => H₁ uIn
      (hu' U₁ ((min_le_left _ _).trans (min_le_left _ _))) V0 hV0 Ωb rb φb hSb hCb
      eps (heCut e₁ (min_le_left _ _)) X D G Ω r φ hIn hPast hSP (hG.trans inter_subset_left)
      dev.past dev.relativeOpen dev.solution hRad hB hI hID hCI hData hMatch hWeak)

end CriticalCollapse.RrChainC
