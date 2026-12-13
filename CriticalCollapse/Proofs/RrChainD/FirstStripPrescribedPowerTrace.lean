module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedFiniteTraceJets
public import CriticalCollapse.Proofs.RrChainD.FirstStripPowerLapseTrace
public import CriticalCollapse.Proofs.RrChainD.FirstStripRawLapseWeight
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem LocRi191 Gcc258 RrChainA RrChainB B0 MiscBGB Ri211 DoubleNull
  GammaCe GarfExact Rij276 EpsChainB RrChainC

/-- RR64B-CLOSE §§4.3–4.5. On the actual finite matching curve, the
raw power chart inherits the two incoming bounds and the signed
outgoing lapse datum with the physical anomaly transformed exactly. -/
theorem rr64b1_prescribedPowerTrace {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)),
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let a := phiCenterLog d
      uIn < t → t < vCap →
      ∀ X η : ℝ, ∀ (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a XL Ω₀ r₀ φ₀ →
      ∀ M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment M → I ⊆ M.domain →
      (∀ v ∈ Icc t vCap, M.radius (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
        M.scalar (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
      let S := firstStrip c Λ uIn eps
      let α := d^2
      let b := 1-α
      let m := 1/(2*b)
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let P := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let O := fun q => M.lapse (w q)/(b*(-(w q).2)^(b-1))
      S ⊆ M.domain → UniqueDiffOn ℝ S →
      ∃ R : NonCollapsingSolutionData t vCap eps Λ,
        R.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ R.domainEps = I ∧
        EqOn M.lapse R.OmegaEpsSq I ∧ EqOn M.radius R.radiusEps I ∧ EqOn M.scalar R.phiEps I ∧
        let h₁ := fun V : ℝ =>
          let v := negativePowerChart b⁻¹ V
          (2*m*|v|^α)*(if t < v then eps*(2-eps)*
            (partialV R.domain (partialV R.domain R.radius) (t,v)/partialV R.domain R.radius (t,v))
            else 0)
        ∀ u ∈ Icc uIn t,
          let q := F (u,vCurve d Λ u)
          |partialU P (fun z => Real.log (O z)) q| ≤ C*|u|^(-1:ℝ) ∧
          |partialU P (partialU P (M.radius ∘ w)) q| ≤ C*|u| ∧
          |partialV P (fun z => Real.log (O z)) q-h₁ q.2| ≤ C*|q.2|^(m-1)*|u|^(-(1/2):ℝ) := by
  obtain ⟨B,hB,UG,hUG,EG,hEG,HG⟩ := rr64b1_prescribedFiniteTraceJets hn hΛ
  obtain ⟨UD,hUD,HD⟩ := firstStrip_compactPastCover hΛ
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨EI,hEI,_,HI⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  let U := min UG (min UD 1)
  let E := min EG EI
  let C := max B (2*(n:ℝ)*(B+2))
  refine ⟨C,hB.trans_le (le_max_left _ _),U,lt_min hUG (lt_min hUD one_pos),
    E,lt_min hEG hEI,?_⟩
  intro c hc uIn hu eps he t vCap d I a hIn hTop X η XL Ω₀ r₀ φ₀ hMix M hMax hCov hTrace
    S α b m F P w O hSub hDiff
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huD : uIn ∈ Ico (-UD) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have hu₁ : -1 ≤ uIn := (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1
  have heG : eps ∈ Ioo (0:ℝ) (min EG (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heI : eps ≤ EI := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc' : c^2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp [show (n:ℝ) ≠ 0 by positivity]
  obtain ⟨ha,ha₁,_,hmn,_⟩ := HI c hc' eps ⟨he.1.le,heI⟩
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hβ : 0 < b := sub_pos.mpr ha₁
  have ht := uEps_neg he.1
  have hCap : vCap ≤ X := (M.sub (hCov (show (t,vCap) ∈ I from
    ⟨hIn.le,le_rfl,hTop.le,le_rfl⟩))).2.2.2
  obtain ⟨_,hMeet,_,_,_,_⟩ := HD c eps he.1 ha uIn huD X hCap
  change I ∩ S = curveEps uIn t c Λ eps at hMeet
  obtain ⟨R,hRD,hRI,hO,hR,hΦ,hRows⟩ := HG c hc uIn huG eps heG hIn hTop X η XL Ω₀ r₀ φ₀
    hMix M hMax hCov hTrace
  have hSol := Model2.isDoubleNullSolution_mono M.solution hSub hDiff
  change R.domainEps = I at hRI
  have hIDiff : UniqueDiffOn ℝ I := by
    rw [← hRI]
    exact R.solutionEps.2.1
  have hD0 : I ⊆ D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hd (hp.2.1.trans_lt ht))⟩
  have hGarf := GarfExact.garfExact_solution d 2 le_rfl
  have hLogGarf : ContDiffOn ℝ 2 (logLapse d) D0 := by
    refine (hGarf.2.2.1.log (fun p hp => (hGarf.2.2.2.2.2.1 p hp).ne')).congr ?_
    intro p _
    exact (Real.log_exp (logLapse d p)).symm
  have hLog : ContDiffOn ℝ 3 (fun q => Real.log (M.lapse q)) M.domain :=
    M.solution.2.2.1.log (fun p hp => (M.solution.2.2.2.2.2.1 p hp).ne')
  have hRu : ContDiffOn ℝ 1 (partialU M.domain M.radius) M.domain :=
    contDiffOn_partialU (n := 1) (M.solution.2.2.2.1.of_le (by norm_num)) M.solution.2.1
  have hRuEq : EqOn (partialU S M.radius) (partialU M.domain M.radius) S := by
    intro p hp
    exact Model2.partialU_subset hSub hDiff hp
      (M.solution.2.2.2.1.differentiableOn (by norm_num) p (hSub hp))
  refine ⟨R,hRD,hRI,hO,hR,hΦ,?_⟩
  intro h₁ u hu' q
  let p := (u,vCurve d Λ u)
  have hpC : p ∈ curveEps uIn t c Λ eps :=
    ⟨hu'.1,hu'.2,congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps).symm u⟩
  have hp := hMeet.symm ▸ hpC
  have hpI := hp.1
  have hpS := hp.2
  have hpD0 := hD0 hpI
  have hw : negativePowerChart b⁻¹ q.2 = p.2 :=
    negativePowerChart_inverse hβ.ne' hpD0.2
  have hRaw := rr64b1_powerTraceJets hΛ he.1 hd ha₁ hSol p hpS
  have hInEq := Model2.partialU_subset hSub hDiff hpS
    (hLog.differentiableOn (by norm_num) p (hSub hpS))
  have hOutEq := Model2.partialV_subset hSub hDiff hpS
    (hLog.differentiableOn (by norm_num) p (hSub hpS))
  have hUUEq := (partialU_congr hRuEq hpS).trans
    (Model2.partialU_subset hSub hDiff hpS (hRu.differentiableOn (by norm_num) p (hSub hpS)))
  obtain ⟨hU,hUU,hV⟩ := hRows p hpI
  have hRef : partialV I (fun z => Real.log (lapse d z)) p = logV d p := calc
    _ = partialV I (logLapse d) p := partialV_congr (fun z _ => Real.log_exp (logLapse d z)) hpI
    _ = partialV D0 (logLapse d) p :=
      Model2.partialV_subset hD0 hIDiff hpI
        (hLogGarf.differentiableOn (by norm_num) p hpD0)
    _ = _ := (garfExact_first d hpD0).2.2.2.2.2.1
  rw [hRef] at hV
  have hX : |p.1| ≤ 1 := by
    change |u| ≤ 1
    rw [abs_of_neg (hu'.2.trans_lt ht)]
    linarith only [hu'.1,hu₁]
  have hδ : 0 ≤ (1-d^2)*(3+2*d^2)/2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ha₁.le) (by positivity)) (by norm_num)
  have hBound := rr64b1_rawLapseWeight hpD0 hX ha₁ hδ hB.le hmn hV
  refine ⟨?_,?_,?_⟩
  · rw [show q = F p from rfl,hRaw.1,hInEq]
    exact hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [show q = F p from rfl,hRaw.2.2,hUUEq]
    exact hUU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · dsimp only [h₁]
    rw [hw,show q = F p from rfl,hRaw.2.1,hOutEq]
    apply hBound.trans
    calc
      _ ≤ C*(|q.2|^(m-1)*|u|^(-(1/2):ℝ)) :=
        mul_le_mul_of_nonneg_right (show 2*(n:ℝ)*(B+2) ≤ C from le_max_right _ _)
          (show 0 ≤ |q.2|^(m-1)*|u|^(-(1/2):ℝ) from by positivity)
      _ = _ := by ring

end CriticalCollapse.RrChainD
