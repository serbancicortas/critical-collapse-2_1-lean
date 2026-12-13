module

public import CriticalCollapse.Proofs.RiiEps.BackgroundNode
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set B0 Elem

/-- Graph node RIIE1-BGREG (RIIE1-CLOSE section 7):
the single background has bounded closed-interval Bondi C3 jets,
matching jets at the zero seam, and a fixed comparison-radius margin.
The full landed B0-BG construction is instantiated internally before any
cone or width is chosen. All interval endpoints, radius inverse values,
jet restrictions and the per-cone epsilon minimum are derived here.
No named predecessor hypothesis or additional analytic input remains. -/
theorem riiE1BGREG (n : ℕ) (hn : 4 ≤ n) (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ V5 > 0,
      ∀ uIn V0 : ℝ, -U0 ≤ uIn → uIn < 0 → 0 < V0 → V0 ≤ V5 →
      ∃ Omega2 r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (B0.b0P n uIn V0) Omega2 r phi ∧
    let J := Icc 0 (r (uIn,V0))
    let f := backgroundConeData n uIn V0 r phi
    ContDiffOn ℝ 3 f J ∧
    (∃ B > 0, ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ J,
      |iteratedDerivWithin i f J rho| ≤ B) ∧
    (∀ i : ℕ, i ≤ 3 →
      Filter.Tendsto (iteratedDerivWithin i f J)
        (nhdsWithin (r (uIn,0)) (Icc 0 (r (uIn,0))))
        (nhds (iteratedDerivWithin i f J (r (uIn,0)))) ∧
      Filter.Tendsto (iteratedDerivWithin i f J)
        (nhdsWithin (r (uIn,0)) (Icc (r (uIn,0)) (r (uIn,V0))))
        (nhds (iteratedDerivWithin i f J (r (uIn,0))))) ∧
    0 < r (uIn,0) ∧ r (uIn,0) < r (uIn,V0) ∧
    (∀ v ∈ Icc (uIn/2) 0,
      |uIn|/4 ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,0)) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1/16 →
      Icc (vCurve ((1-eps)*Elem.b0c n) L uIn)
        (vCurve ((1-eps)*Elem.b0c n) L (sourceConeCutoff eps)) ⊆ Icc (uIn/2) 0) ∧
    (∃ d > 0, ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d) ∧
    (∀ R W epsIn : ℝ, 0 ≤ R → 0 ≤ W → 0 < epsIn →
      ∃ epsStar > 0, epsStar ≤ epsIn ∧
        ∀ eps v rhoE : ℝ, 0 ≤ eps → eps ≤ epsStar → v ∈ Icc (uIn/2) 0 →
          |rhoE-r (uIn,B0.b0Vchart n v)| ≤ R*eps+W*eps^2 →
          rhoE ∈ J ∧ uIcc rhoE (r (uIn,B0.b0Vchart n v)) ⊆ J) ∧
    StrictMonoOn (fun V => r (uIn,V)) (Icc (B0.b0VGamma n uIn) V0) ∧
    (∀ V ∈ Icc (B0.b0VGamma n uIn) V0,
      f (r (uIn,V)) = phi (uIn,V)) ∧
    (∀ i : ℕ, i ≤ 3 →
      iteratedDerivWithin i f (Icc 0 (r (uIn,0))) (r (uIn,0)) =
        iteratedDerivWithin i f J (r (uIn,0)) ∧
      iteratedDerivWithin i f (Icc (r (uIn,0)) (r (uIn,V0))) (r (uIn,0)) =
        iteratedDerivWithin i f J (r (uIn,0))) ∧
    (∀ a b : ℝ, a < b → B0.b0VGamma n uIn ≤ a → b ≤ V0 →
      ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ (fun V => r (uIn,V)) '' Icc a b,
        iteratedDerivWithin i (radialSliceData r phi uIn a b)
          ((fun V => r (uIn,V)) '' Icc a b) rho = iteratedDerivWithin i f J rho) := by
  obtain ⟨UB,VB,κ,CE,CI,hUB,hVB,hκ,hCE,hCI,hBackground⟩ :=
    B0ChainC.b0Bg_source n hn L hL
  obtain ⟨UC,hUC,hUC1,hinterval⟩ := source_matching_interval_subset n hn L hL
  refine ⟨min UB UC,lt_min hUB hUC,(min_le_right _ _).trans hUC1,VB,hVB,?_⟩
  intro uIn V0 huLowerAll huIn hV0 hV0B
  have huLower : -UC ≤ uIn := (neg_le_neg (min_le_right _ _)).trans huLowerAll
  have huB : |uIn| ≤ UB := by
    rw [abs_of_neg huIn]
    linarith [min_le_left UB UC]
  obtain ⟨Omega2,r,phi,hFull⟩ := hBackground uIn V0 huB huIn hV0 hV0B
  obtain ⟨hB0SOL,hB0MONO,hFullEXTPOS,hFullRPOS,hFullDATA,hIN41,hIN51⟩ := hFull
  obtain ⟨hsol,hsmooth,hcenter⟩ := hB0SOL
  have hdata : ContDiffOn ℝ 3 (backgroundConeData n uIn V0 r phi)
      (Icc 0 (r (uIn,V0))) := by
    have hh := (hFullDATA V0 ⟨hV0,le_rfl⟩).2.2.1
    have he : B0ChainB.initialScalar n uIn V0 r phi = backgroundConeData n uIn V0 r phi := by
      funext rho
      rfl
    rw [he] at hh
    simpa only [B0x287.gaugeF,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hh
  have hExtSubset : B0.regionExt uIn V0 ⊆ B0.b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(B0.b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExtUnique : UniqueDiffOn ℝ (B0.regionExt uIn V0) := by
    have he : B0.regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
      ext p
      simp only [B0.regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
      tauto
    rw [he]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
  have hExtPos : ∀ p ∈ B0.regionExt uIn V0,
      0 < partialV (B0.b0P n uIn V0) r p := by
    intro p hp
    have he := Model2.partialV_subset hExtSubset hExtUnique hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p (hExtSubset hp))
    rw [← he]
    exact (hFullEXTPOS p hp).2.trans_le (hFullEXTPOS p hp).1
  have hGamma : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg huIn
  have hzeroP : (uIn,(0 : ℝ)) ∈ B0.b0P n uIn V0 :=
    ⟨le_rfl,huIn,hGamma.le,hV0.le⟩
  have hrzero : 0 < r (uIn,0) := hFullRPOS.1 (uIn,0) ⟨hzeroP,by
      intro hh
      exact (ne_of_gt hGamma) hh.2.2⟩
  have hmap : MapsTo (fun V : ℝ => (uIn,V)) (Icc 0 V0) (B0.b0P n uIn V0) := by
    intro V hV
    exact ⟨le_rfl,huIn,hGamma.le.trans hV.1,hV.2⟩
  have hR := hsol.2.2.2.1
  have hslice : ContDiffOn ℝ 4 (fun V => r (uIn,V)) (Icc 0 V0) :=
    hR.comp (by fun_prop) hmap
  have hder : ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun V => r (uIn,V))
        (partialV (B0.b0P n uIn V0) r (uIn,V)) (Icc 0 V0) V := by
    intro V hV
    have hline : HasDerivWithinAt (fun V : ℝ => (uIn,V)) ((0 : ℝ),1) (Icc 0 V0) V :=
      (hasDerivWithinAt_const V (Icc 0 V0) uIn).prodMk (hasDerivWithinAt_id V (Icc 0 V0))
    exact ((hR (uIn,V) (hmap hV)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt V hline hmap
  have hinc : StrictMonoOn (fun V => r (uIn,V)) (Icc 0 V0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 V0) hslice.continuousOn
      (fun V hV => (hder V (interior_subset hV)).mono interior_subset)
      (fun V hV => (hExtPos (uIn,V) ⟨le_rfl,huIn,(interior_subset hV).1,(interior_subset hV).2⟩))
  have hrlt := hinc ⟨le_rfl,hV0.le⟩ ⟨hV0.le,le_rfl⟩ hV0
  have hrend : 0 < r (uIn,V0) := hrzero.trans hrlt
  have hrange := background_physical_radius_range_of_smooth (by omega : 1 ≤ n) huIn hV0.le
    hsol (hsmooth 3).2.1 (fun p hp => (hB0MONO p hp).2)
  have hmargin : ∃ d > 0, ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d := by
    have hU : 0 < |uIn| := abs_pos.mpr huIn.ne
    refine ⟨min (|uIn|/4) (r (uIn,V0)-r (uIn,0)),
      lt_min (by positivity) (sub_pos.mpr hrlt),?_⟩
    intro v hv
    exact ⟨(min_le_left _ _).trans (hrange v hv).1,
      by linarith [(hrange v hv).2,min_le_right (|uIn|/4) (r (uIn,V0)-r (uIn,0))]⟩
  have hincFull := background_radius_strictMono (by omega : 1 ≤ n) huIn hV0
    hsol (hsmooth 3).2.1 (fun p hp => (hB0MONO p hp).2.1)
    hExtPos
  have hrangeFull : (fun V => r (uIn,V)) '' Icc (B0.b0VGamma n uIn) V0 ⊆
      Icc 0 (r (uIn,V0)) := by
    rintro rho ⟨V,hV,rfl⟩
    have hz := (hcenter uIn ⟨le_rfl,huIn⟩).1
    exact ⟨by simpa only [hz] using
      hincFull.monotoneOn ⟨le_rfl,hGamma.le.trans hV0.le⟩ hV hV.1,
      hincFull.monotoneOn hV ⟨hGamma.le.trans hV0.le,le_rfl⟩ hV.2⟩
  have hsliceFull : ContDiffOn ℝ 4 (fun V => r (uIn,V))
      (Icc (B0.b0VGamma n uIn) V0) := hR.comp (by fun_prop)
        (fun V hV => ⟨le_rfl,huIn,hV⟩)
  have hrestrict : ∀ a b : ℝ, a < b → B0.b0VGamma n uIn ≤ a → b ≤ V0 →
      ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ (fun V => r (uIn,V)) '' Icc a b,
        iteratedDerivWithin i (radialSliceData r phi uIn a b)
          ((fun V => r (uIn,V)) '' Icc a b) rho =
        iteratedDerivWithin i (backgroundConeData n uIn V0 r phi) (Icc 0 (r (uIn,V0))) rho := by
    intro a b hab ha hb
    have hsub : Icc a b ⊆ Icc (B0.b0VGamma n uIn) V0 :=
      fun V hV => ⟨ha.trans hV.1,hV.2.trans hb⟩
    exact background_restricted_slice_jets hab hincFull hsub
      (hsliceFull.continuousOn.mono hsub)
      ((image_mono hsub).trans hrangeFull) hrend hdata
  refine ⟨Omega2,r,phi,hsol,hdata,background_jet_bound hrend hdata,
    background_matching_jets hrend ⟨hrzero.le,hrlt.le⟩ hdata,
    hrzero,hrlt,hrange,hinterval uIn huLower huIn,hmargin,?_,hincFull,
    (fun V hV => backgroundConeData_at_radius hincFull hV),
    adjacent_radial_jets hrzero hrlt hdata,hrestrict⟩
  intro R W epsIn hR hW hepsIn
  obtain ⟨d,hd,hmargin⟩ := hmargin
  refine ⟨min epsIn (min 1 (d/(2*(R+W+1)))),by positivity,min_le_left _ _,?_⟩
  intro eps v rhoE heps hepsStar hv herror
  obtain ⟨_,_,hEin,_,hsegment⟩ := radius_margin (a := 0) (b := r (uIn,V0)) hd hR hW heps hepsStar
    (by simpa only [zero_add] using hmargin v hv) herror
  exact ⟨hEin,hsegment⟩

end CriticalCollapse.RiiEps
