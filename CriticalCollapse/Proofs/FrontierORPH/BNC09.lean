module

public import CriticalCollapse.Proofs.BnChainB.RetainedConeLapse
public import CriticalCollapse.Proofs.FrontierBNC.LeftStrip
public import CriticalCollapse.Proofs.FrontierBNC.CornerIdentification
public import CriticalCollapse.Proofs.BnChainC.OneSidedCornerSeam
public import CriticalCollapse.Proofs.BnChainC.CompactCornerCone
public import CriticalCollapse.Proofs.BnChainC.NearCentreAssembly
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility

@[expose] public section
namespace CriticalCollapse.FrontierORPH

open Set B0 B0x287 B0ChainB BnChainA BnChainB BnChainC Bnc181 B03265 CentreExt Elem Gcc258 GGGou2 Geom

/-- BNC09-THM on the prescribed backward family in the centre-normalized
chart. The compact interval endpoints set the left-strip constant, and one
localized corner solution bound applies across the compact parameter set. -/
theorem bnc09Thm
    {n : ℕ} (hn : 4 ≤ n) {Λ a V0 ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (ha0 : a < 0) (ha1 : |a| < 1) (hV0 : 0 < V0)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBG :
      IsDoubleNullSolution 3 Λ (b0P n a V0) Ωb rb φb ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ωb) (b0D a) ∧
        ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, rb (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V0) Ωb rb (u,b0VGamma n u) = 0 ∧
        φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V0) rb (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    {E : Set ℝ} (hCompact : IsCompact E) (hNonempty : E.Nonempty)
    (hRange : E ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P)) :
    let ea := sInf E
    let eb := sSup E
    let vStar := uEps ea / 4
    ∃ η₃ > 0, ∃ C₃ ≥ 0,
    let δL := bncLeftWidth (b0c n) Λ a ea eb
    let δJ := min δL η₃
    let KL := max (bncKL3 (bncFamilyRadius (b0c n) Λ ea) (bncA2 (b0c n) ea)
      (bncA3 (b0c n) ea)) (4*(1+bncA2 (b0c n) ea))
    let C₃Q := (δJ+2)*C₃
    let CJ := 8*KL+C₃Q
    0 < δJ ∧
    ∀ {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let D := fun ε => kM a (uEps ε) (X ε)
    (∀ ε ∈ E, vStar ≤ X ε) →
    (∀ ε ∈ E, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ E, ∀ p ∈ D ε, p.1 < p.2 → 0 < r ε p) →
    (∀ ε ∈ E, ∀ u ∈ Icc a (uEps ε), r ε (u,u) = 0 ∧ Ω ε (u,u) = 1 ∧
      partialV (D ε) (r ε) (u,u) = 1/2 ∧
      φ ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) →
    (∀ ε ∈ E, ∀ v ∈ Icc (uEps ε) vStar,
      r ε (uEps ε,v) = rb (toUV n (uEps ε,v)) ∧
      φ ε (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
    ∀ ε ∈ E, ∀ p ∈ nearCentre a (uEps ε) (X ε) δJ,
      (|partialU (D ε) (partialU (D ε) (φ ε)) p| +
        |partialU (D ε) (partialU (D ε) (partialV (D ε) (φ ε))) p| +
        |partialU (D ε) (partialU (D ε) (partialU (D ε) (φ ε))) p| ≤ CJ) ∧
      (∀ w : List Bool, w.length = 3 →
        |wordPartial (D ε) w (φ ε) p| +
          |wordPartial (D ε) w (fun z => Real.log (Ω ε z)) p| ≤ CJ) ∧
      (∀ w : List Bool, w.length = 4 → |wordPartial (D ε) w (r ε) p| ≤ CJ) := by
  intro ea eb vStar
  have hMin : IsLeast E ea := hCompact.isLeast_sInf hNonempty
  have hMax : IsGreatest E eb := hCompact.isGreatest_sSup hNonempty
  have hab : ea ≤ eb := hMin.2 hMax.1
  have hE : E ⊆ Icc ea eb := fun _ he => ⟨hMin.2 he,hMax.2 he⟩
  have hJ : Icc ea eb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P) :=
    fun _ he => ⟨(hRange hMin.1).1.trans_le he.1,he.2.trans_lt (hRange hMax.1).2⟩
  have hStar : vStar ∈ Ioo (uEps ea) 0 := by
    have hneg := uEps_neg (hRange hMin.1).1
    exact ⟨by dsimp [vStar]; linarith,by dsimp [vStar]; linarith⟩
  obtain ⟨K,hK,hNorm⟩ := bnc09_compact_source_cone_norm hn hΛ hab hJ ha0 ha1 hV0 hBG
  let w := vStar-uEps ea
  have hw : 0 < w := sub_pos.mpr hStar.1
  let K' := max K (1/(8*w))
  have hKK : K ≤ K' := le_max_left _ _
  obtain ⟨C,hC,H,hH,hHη,hHsmall,δ,hδ,hδH,assemble⟩ :=
    bnc0910_from_landed_corner_of_one_sided_bn05 n hn Λ hΛ ha0 ha1 hV0 hBG
      hab hJ (hK.trans hKK)
  have hHw : H ≤ w := by
    have hK'w : 1/(8*w) ≤ K'+1 :=
      (le_max_right K _).trans (by linarith)
    exact hHsmall.trans ((div_le_iff₀ (by positivity : 0 < 8*(K'+1))).mpr (by
      have hh := (div_le_iff₀ (by positivity : 0 < 8*w)).mp hK'w
      nlinarith only [hh]))
  let q := b0c n
  let dL := bncLeftWidth q Λ a ea eb
  let d := min dL δ
  have hea : 0 < ea := (hJ ⟨le_rfl,hab⟩).1
  have hdL : 0 < dL := by
    have h := (bnc0903_reference_interval (q := q) hΛ hab hJ ha0 ha1
      (show ea ∈ Icc ea eb from ⟨le_rfl,hab⟩)).2.2.2
    change 0 < bncLeftWidth q Λ a ea eb
    linarith
  refine ⟨δ,hδ,C,hC,lt_min hdL hδ,?_⟩
  intro X Ω r φ D hTop hSol hPos hCentre hTrace
  let rP := fun p => rb (toUV n p)
  let φP := fun p => φb (toUV n p)
  let O := paperLapse n Ωb
  let slope := partialV (b0D a) rP
  let rC := fun ε y => rP (uEps ε,uEps ε+y)
  let φC := fun ε y => (1-ε)*φP (uEps ε,uEps ε+y)
  let ωC := fun ε y => (1-ε)^2*Real.log (O (uEps ε,uEps ε+y)/slope (uEps ε,uEps ε+y)) +
    Real.log (slope (uEps ε,uEps ε+y)) + ε*(2-ε)*Real.log 2
  have hData := hNorm H hH hHη
  obtain ⟨hPaper,hPaperC⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ ha0 hV0 hBG
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ ha0 hV0 hBG
  intro ε he p hpNear
  have heJ := hE he
  have hePos : 0 < ε := (hJ heJ).1
  let t := uEps ε
  have ht0 : t < 0 := uEps_neg hePos
  have hAnti : t ≤ uEps ea := bn01_strictAntiOn.antitoneOn hea hePos heJ.1
  have htStar : t+δ ≤ vStar := by
    have h := hδH.trans hHw
    dsimp [w] at h
    linarith
  have httop := htStar.trans (hTop ε he)
  have htLeft : a ≤ t-δ := by
    have h := (bnc0903_reference_interval (q := q) hΛ hab hJ ha0 ha1 heJ).2.1
    linarith [hδH.trans hHη]
  have hTime : a < t := htLeft.trans_lt (by linarith)
  let Q := bnc04Domain (t-δ) t (t+δ)
  have hSub : Q ⊆ D ε := fun _ hy =>
    ⟨htLeft.trans hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.trans httop⟩
  have hConeP : ∀ v ∈ Icc t (t+δ), (t,v) ∈ b0D a :=
    fun v hv => ⟨hTime.le,hv.1,hv.2.trans_lt (htStar.trans_lt hStar.2)⟩
  have hConeQ : ∀ v ∈ Icc t (t+δ), (t,v) ∈ D ε :=
    fun v hv => ⟨hTime.le,le_rfl,hv.1,hv.2.trans httop⟩
  have hConeTrace (v : ℝ) (hv : v ∈ Icc t (t+δ)) :
      r ε (t,v) = rC ε (v-t) ∧ Real.log (Ω ε (t,v)) = ωC ε (v-t) ∧
      φ ε (t,v) = φC ε (v-t) := by
    have hVert := hPaperC.2 (t,t) (hConeP t ⟨le_rfl,by linarith⟩) rfl
    have hLog := bncdTU_retained_cone_log_lapse (show t<t+δ by linarith)
      (hPaper 3 (by norm_num)) (hSol ε he) hConeP hConeQ
      (fun x hx => (hTrace ε he x ⟨hx.1,hx.2.trans htStar⟩).1)
      (fun x hx => (hTrace ε he x ⟨hx.1,hx.2.trans htStar⟩).2)
      (fun x hx => (by norm_num : (0:ℝ) < 1/2).trans_le (hMono _ (hConeP x hx)).2.1)
      ⟨hVert.2.2.2.2.1,(hCentre ε he t ⟨hTime.le,le_rfl⟩).2.1,hVert.1⟩ v hv
    have hTrace' := hTrace ε he v ⟨hv.1,hv.2.trans htStar⟩
    have hShift : uEps ε+(v-t)=v := by dsimp [t]; ring
    refine ⟨?_,?_,?_⟩
    · simpa only [rC,rP,hShift] using hTrace'.1
    · dsimp only [ωC,O,slope,rP]
      rw [hShift,hLog]
      ring
    · simpa only [φC,φP,hShift] using hTrace'.2
  obtain ⟨R,W,F,hCorner,hW,_,hJets,hrRef,hWRef,hFRef,hLocalCone,_,_,hUnique,_⟩ :=
    assemble rC ωC φC (fun e he => (hData e he).1)
      (fun e he => (hData e he).2.2.1) (fun e he => (hData e he).2.1)
      (fun e he => (hData e he).2.2.2.1) (fun e he => (hData e he).2.2.2.2.1)
      (fun e he => (hData e he).2.2.2.2.2.2.trans hKK)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun e he => (hData e he).2.2.2.2.2.1) ε heJ
  let ω := fun q => Real.log (Ω ε q)
  have hs := hSol ε he
  have hΩp := hs.2.2.2.2.2.1
  have hExp : IsDoubleNullSolution 3 Λ (D ε) (fun q => Real.exp (ω q)) (r ε) (φ ε) :=
    GarfProv.solution_congr (fun q hq => Real.exp_log (hΩp q hq))
      (fun _ _ => rfl) (fun _ _ => rfl) hs
  have hSolQ := Model2.isDoubleNullSolution_mono hExp hSub
    (Cext206.bn17_uniqueDiff (show t-δ<t by linarith) (show t<t+δ by linarith))
  have hName (u : ℝ) (hu : u ∈ Icc a t) :
      φ ε (u,u) = bncCentreDatum q ε u := by
    rw [(hCentre ε he u hu).2.2.2]
    unfold q phiCenterLog bncCentreDatum
    ring
  have hLocalCentre (u : ℝ) (hu : u ∈ Icc (t-δ) t) :
      r ε (u,u)=0 ∧ partialV (centreTriangle (t-δ) t) (r ε) (u,u)=1/2 ∧
      ω (u,u)=0 ∧ φ ε (u,u)=bncCentreDatum q ε u := by
    have hU : u ∈ Icc a t := ⟨htLeft.trans hu.1,hu.2⟩
    have hT : centreTriangle (t-δ) t ⊆ D ε :=
      fun _ hq => ⟨htLeft.trans hq.1,hq.2.1.trans hq.2.2,hq.2.1,
        hq.2.2.trans ((by linarith : t ≤ t+δ).trans httop)⟩
    have huT : (u,u) ∈ centreTriangle (t-δ) t := ⟨hu.1,le_rfl,hu.2⟩
    have hV := Model2.partialV_subset hT (uniqueDiffOn_centreTriangle (by linarith : t-δ<t))
      huT (hs.2.2.2.1.differentiableOn (by norm_num) _ (hT huT))
    obtain ⟨hR,hO,hSlope,_⟩ := hCentre ε he u hU
    exact ⟨hR,hV.trans hSlope,by simp only [ω,hO,Real.log_one],hName u hU⟩
  have hPackage := And.intro hδ (And.intro hCorner (And.intro hW
    (And.intro hJets (And.intro hrRef (And.intro hWRef (And.intro hFRef
      (And.intro hLocalCone hUnique)))))))
  have hID := bnc09RpId_from_solution hPackage (GtMisc.gt19_solution_two hSolQ)
    (fun q hq hlt => hPos ε he q (hSub hq) hlt) hLocalCentre hConeTrace
  have hU : ∀ u ∈ Icc a t, r ε (u,u)=0 ∧ partialV (D ε) (r ε) (u,u)=1/2 ∧
      Real.exp (ω (u,u))=1 ∧ φ ε (u,u)=bncCentreDatum q ε u := by
    intro u hu
    have hp : (u,u) ∈ D ε := ⟨hu.1,hu.2,le_rfl,hu.2.trans (hAnti.trans
      (hStar.1.le.trans (hTop ε he)))⟩
    obtain ⟨hR,hO,hV,_⟩ := hCentre ε he u hu
    exact ⟨hR,hV,(Real.exp_log (hΩp _ hp)).trans hO,hName u hu⟩
  have hNear := bnc09Thm_of_identified_corner hPackage (b0Par_c_pos n hn).le hΛ ha1
    rfl heJ hJ hdL le_rfl hExp
    (fun q hq hlt => hPos ε he q ⟨hq.1,hq.2.1.trans hq.2.2,hq.2.1,
      hq.2.2.trans (hAnti.trans (hStar.1.le.trans (hTop ε he)))⟩ hlt)
    hU hSub hID
  exact hNear.2.2 p hpNear

end CriticalCollapse.FrontierORPH
