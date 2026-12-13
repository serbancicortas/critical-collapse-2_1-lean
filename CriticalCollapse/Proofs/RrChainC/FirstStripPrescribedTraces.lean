module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedSweepRows
public import CriticalCollapse.Proofs.RrChainC.FirstStripClippedTraceRegularity
public import CriticalCollapse.Proofs.RrChainC.FirstStripClippedTheta
public import CriticalCollapse.Proofs.RrChainC.FirstStripClippedTangent
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 B0x287 Elem NCData Rrx294 EpsChainB

/-- RR-64-B1, RR64B-CLOSE §3.1. The actual prescribed mixed solution
supplies both regular and uniformly weighted scalar traces on the
closed matching curve. The derivatives are taken on the ambient
solution and on the closed tangential interval. -/
theorem rr64b1_prescribedTraces {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ L > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let d := cEps (b0c n) eps
      let I := regionIEps uIn t (b0c n) Λ eps
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        uIn < t → UniqueDiffOn ℝ I → I ⊆ D → IsDoubleNullSolution 3 Λ D Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        let J := Icc (vCurve d Λ uIn) (vCurve d Λ t)
        ContDiffOn ℝ 1 θ J ∧ ContDiffOn ℝ 2 φC (Icc uIn t) ∧
        (∀ v ∈ J, |θ v| ≤ 3*|v|^(-(1/2):ℝ)) ∧
        (∀ u ∈ Icc uIn t, |derivWithin φC (Icc uIn t) u| ≤ L*|u|⁻¹) := by
  obtain ⟨UR,hUR,eR,heR,A,hA,HR⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨UP,hUP,eP,heP,C,hC,HP⟩ :=
    Prio12.rr64A_curveScalarDerivativesOfStandingBackground hn hΛ
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hnR]
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨eW,heW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  let β₀ := (2*(n:ℝ))⁻¹
  obtain ⟨UT,hUT,HT⟩ := rr64b1_clippedThetaBound hA (show 0 < β₀ by positivity)
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UR (min UP (min UT UO))
  let e := min eR (min eP (min eW (1/16)))
  refine ⟨U,lt_min hUR (lt_min hUP (lt_min hUT hUO.1)),
    e,lt_min heR (lt_min heP (lt_min heW (by norm_num))),4*(1+C),by positivity,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t d I D Ω r φ hIn hI hID hS hCI hTrace θ φC J
  have huCut (X : ℝ) (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans hu.1,hu.2⟩
  have heCut (X : ℝ) (hX : e ≤ X) : eps ∈ Ioo (0:ℝ) (min X (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hX le_rfl)⟩
  obtain ⟨ha,ha1,_,hmn,_⟩ := HW (b0c n) hc' eps
    ⟨he.1.le,he.2.le.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hd2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp hd2
  have ht := uEps_neg he.1
  have hβ : β₀ ≤ 2-alphaC d := by
    have hden : 0 < 2*(1-d^2) := by positivity
    have hm := (div_le_iff₀ hden).mp hmn
    have hgap : β₀ ≤ 1-d^2 :=
      (inv_le_iff_one_le_mul₀ (show 0 < 2*(n:ℝ) by positivity)).mpr
        (by nlinarith only [hm])
    rw [show 2-alphaC d = (1-d^2)*(d^2+2) by unfold alphaC; ring]
    nlinarith only [hgap,mul_nonneg (sub_nonneg.mpr ha1.le) hd2.le]
  have huO := huCut UO ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heO := heCut (1/16) ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨_,hWide,_⟩ := HO (b0c n) hc uIn huO eps heO
  have hR := HR uIn (huCut UR (min_le_left _ _)) V0 hV0 Ωb rb φb hSb hCb
    eps (heCut eR (min_le_left _ _)) hI hID hS hCI hTrace
  have hP := HP uIn (huCut UP ((min_le_right _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps (heCut eP ((min_le_right _ _).trans (min_le_left _ _)))
    Ω r φ (Model2.isDoubleNullSolution_mono hS hID hI) hCI hTrace
  have hS₂ : IsDoubleNullSolution 2 Λ D Ω r φ := LocRi191.gtContU_solution_two hS
  have hV (u : ℝ) (hu : u ∈ Icc uIn t) :
      uCurve d Λ (vCurve d Λ u) = u :=
    Riid288.uCurve_vCurve hd2 hΛ (hu.2.trans_lt ht)
  obtain ⟨hθ,hφC⟩ := rr64b1_clippedTraceRegularity hd hΛ hIn.le ht hS₂
    (fun u hu => by
      obtain ⟨hz,hν,_,_,_,_,_⟩ := hR u hu
      have hlt : u < vCurve d Λ u := by
        rw [← congrFun (Eps290.vCurveEps_eq_vCurve (b0c n) Λ eps) u]
        exact hWide u hu
      have hrr := hCI.1 _ hz
      have hr0 : r (u,vCurve d Λ u) ≠ 0 := fun heq => hlt.ne (hrr.2.mp heq)
      exact ⟨hID hz,lt_of_le_of_ne hrr.1 hr0.symm,by linarith only [hν]⟩)
  refine ⟨hθ,hφC,?_,?_⟩
  · apply HT hd ha1.le hΛ (huCut UT ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))).1 hIn.le ht hβ
      (fun v => partialV D r (uCurve d Λ v,v)) θ
    intro u hu
    obtain ⟨_,hν,_,_,_,hFlux,_⟩ := hR u hu
    have hInv : uCurve d Λ (vCurve (cEps (b0c n) eps) Λ u) = u := hV u hu
    simpa only [θ,hInv,Model2.renormDvPhi] using And.intro hν hFlux
  · apply rr64b1_clippedTangentBound hd ha1.le hΛ hIn ht hC.le
      ((neg_le_neg (hUO.2.trans (by norm_num))).trans huO.1) (hS₂.2.2.2.2.1.differentiableOn (by norm_num))
    intro u hu
    have hz := (hR u hu).1
    have hdiff := hS₂.2.2.2.2.1.differentiableOn (by norm_num) _ (hID hz)
    have hDerU := Model2.partialU_subset hID hI hz hdiff
    have hDerV := Model2.partialV_subset hID hI hz hdiff
    have hCurve := congrFun (Eps290.vCurveEps_eq_vCurve (b0c n) Λ eps) u
    have hDer := hP u hu
    dsimp only at hDer
    rw [hCurve,hDerU,hDerV] at hDer
    exact ⟨hID hz,hz.2.2.1,hDer.1,hDer.2⟩

end CriticalCollapse.RrChainC
