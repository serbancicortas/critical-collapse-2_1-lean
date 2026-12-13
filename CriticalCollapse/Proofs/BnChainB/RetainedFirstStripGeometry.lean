module

public import CriticalCollapse.Proofs.BnChainB.FirstStripClosedGeometry
public import CriticalCollapse.Proofs.BnChainB.PositiveOrderCharts
public import CriticalCollapse.Proofs.BnChainB.RetainedPieceCover
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA DoubleNull Elem EpsChainB Geom NCData RrChainA RrChainC RrChainD Rrx294

private theorem outgoing_image_geometry {J J' : Set ℝ} {f fi : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (h : IsIncrDiffeoOn 4 f fi J J')
    (hBox : D ⊆ (univ : Set ℝ) ×ˢ J)
    (hD : UniqueDiffOn ℝ D) (hCl : D ⊆ closure (interior D)) :
    let E := (fun p : ℝ × ℝ => (p.1,f p.2)) '' D
    UniqueDiffOn ℝ E ∧ E ⊆ closure (interior E) := by
  intro E
  have hChart := bn05_chart_from_diffeo ordConnected_univ nontrivial_univ h.symm hBox
  have hEq : paperChartDomain univ J' fi D = E := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.1,fi p.2),hp.2,?_⟩
      exact Prod.ext rfl (h.rightInvOn hp.1.2)
    · rintro ⟨q,hq,rfl⟩
      have hqJ := (hBox hq).2
      exact ⟨⟨mem_univ _,h.mapsTo hqJ⟩,by change (q.1,fi (f q.2)) ∈ D; rwa [h.leftInvOn hqJ]⟩
  rw [← hEq]
  exact ⟨hChart.symm.uniqueDiffOn_image (by norm_num) hD,
    bncdCH_paper_closure_interior h.symm hBox hCl⟩

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₃/P₄). The two actual
first-strip sides have unique within-domain derivatives in the
retained common coordinate and every side point is a limit of its
interior. The native real-power cut and the common-coordinate cut
refer to the same one-sided domains. -/
theorem bncdCH_retained_first_strip_geometry {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∃ e > 0, ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
    ∀ vStar ∈ Ioo (uEps ε) 0, ∀ cut ≥ (0 : ℝ),
    let c := b0c n
    let t := uEps ε
    let H := bnc01CommonCoordinate n vStar
    let P := kM uIn t (H cut)
    let D := firstStrip c Λ uIn ε
    let L := D ∩ {p : ℝ × ℝ | p.2 ≤ t}
    let R := D ∩ {p : ℝ × ℝ | t ≤ p.2}
    let F := fun p : ℝ × ℝ => (p.1,H (b0Vchart n p.2))
    F '' L ⊆ P ∧ UniqueDiffOn ℝ (F '' L) ∧ F '' L ⊆ closure (interior (F '' L)) ∧
    F '' R ⊆ P ∧ UniqueDiffOn ℝ (F '' R) ∧ F '' R ⊆ closure (interior (F '' R)) := by
  obtain ⟨UG,hUG,hGeom⟩ := bncdCH_first_strip_closed_power_domains hn hΛ
  obtain ⟨UC,hUC,eC,heC,heC16,hCover⟩ := bncd_retained_six_piece_cover hn hΛ
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min (1/2) (min UG (min UC US))
  refine ⟨U,lt_min (by norm_num) (lt_min hUG (lt_min hUC hUS)),?_⟩
  intro uIn hu
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans
      hu.1,hu.2⟩
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu₁ : -1 < uIn := by
    have hb : uIn ≥ -(1/2 : ℝ) := (neg_le_neg (min_le_left _ _)).trans hu.1
    linarith
  obtain ⟨eG,heG,hSides⟩ := hGeom uIn huG
  let e := min eG (min eC eS)
  refine ⟨e,lt_min heG (lt_min heC heS),?_⟩
  intro ε he vStar hStar cut hCut c t H P D L R F
  have heG' : ε ∈ Ioo 0 eG := ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have heC' : ε ∈ Ioc 0 eC :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have heS' : ε ≤ eS :=
    he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht : uIn < t := ((bn01_between_iff hu.2 hu₁ he.1).2
    (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨hts,hsb,hb0,_,_⟩ := hSeam uIn hu.2 huS ε he.1 heS' ht
  let s := epsilonSeam c Λ ε
  have hs : s < 0 := hsb.trans hb0
  obtain ⟨_,_,cover⟩ := hCover uIn huC ε heC' ht vStar hStar cut hCut
  have hSubL : F '' L ⊆ P := by
    intro p hp
    change p ∈ kM uIn (uEps ε) (bnc01CommonCoordinate n vStar cut)
    rw [← cover]
    exact Or.inr (Or.inl (Or.inl hp))
  have hSubR : F '' R ⊆ P := by
    intro p hp
    change p ∈ kM uIn (uEps ε) (bnc01CommonCoordinate n vStar cut)
    rw [← cover]
    exact Or.inr (Or.inl (Or.inr hp))
  obtain ⟨hCL,hLL,hCR,hLR⟩ := hSides ε heG'
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  let q := 1-(cEps c ε)^2
  have hq : 0 < q := sub_pos.mpr
    ((rrP_parameterShifts hc₀ hc₁ he.1.le (heC'.2.trans heC16)).2.2.2.2.1.trans_lt hc₁)
  let f := negativePowerChart q
  let fi := negativePowerChart q⁻¹
  have hPow (v : ℝ) (hv : v < 0) : firstStripPowerV c ε v = f v := by
    unfold firstStripPowerV firstStripIndex f negativePowerChart
    rw [abs_of_neg hv]
    congr 2
    dsimp [q] at hq
    field_simp [hq.ne']
    rfl
  have hF : IsIncrDiffeoOn 4 f fi (Iio 0) (Iio 0) := negativePowerChart_diffeomorphism hq 4
  have hDneg (p : ℝ × ℝ) (hp : p ∈ D) : p.2 < 0 := hp.2.trans_lt hs
  let N := (fun p : ℝ × ℝ => (p.1,firstStripPowerV c ε p.2)) '' D
  let Nl := N ∩ {p : ℝ × ℝ | p.2 ≤ firstStripPowerV c ε t}
  let Nr := N ∩ {p : ℝ × ℝ | firstStripPowerV c ε t ≤ p.2}
  have hLeft : (fun p : ℝ × ℝ => (p.1,fi p.2)) '' Nl = L := by
    ext p
    constructor
    · rintro ⟨r,⟨⟨z,hz,rfl⟩,hCut⟩,rfl⟩
      have hzN := hDneg z hz
      change firstStripPowerV c ε z.2 ≤ firstStripPowerV c ε t at hCut
      rw [hPow _ hzN,hPow _ (hts.trans hs)] at hCut
      change (z.1,fi (firstStripPowerV c ε z.2)) ∈ L
      rw [hPow _ hzN,hF.leftInvOn hzN]
      exact ⟨hz,(hF.strictMonoOn.le_iff_le hzN (hts.trans hs)).mp hCut⟩
    · intro hp
      have hpN := hDneg p hp.1
      exact ⟨(p.1,firstStripPowerV c ε p.2),⟨⟨p,hp.1,rfl⟩,by
        change firstStripPowerV c ε p.2 ≤ firstStripPowerV c ε t
        rw [hPow _ hpN,hPow _ (hts.trans hs)]
        exact hF.strictMonoOn.monotoneOn hpN (hts.trans hs) hp.2⟩,
        Prod.ext rfl (by rw [hPow _ hpN]; exact hF.leftInvOn hpN)⟩
  have hRight : (fun p : ℝ × ℝ => (p.1,fi p.2)) '' Nr = R := by
    ext p
    constructor
    · rintro ⟨r,⟨⟨z,hz,rfl⟩,hCut⟩,rfl⟩
      have hzN := hDneg z hz
      change firstStripPowerV c ε t ≤ firstStripPowerV c ε z.2 at hCut
      rw [hPow _ (hts.trans hs),hPow _ hzN] at hCut
      change (z.1,fi (firstStripPowerV c ε z.2)) ∈ R
      rw [hPow _ hzN,hF.leftInvOn hzN]
      exact ⟨hz,(hF.strictMonoOn.le_iff_le (hts.trans hs) hzN).mp hCut⟩
    · intro hp
      have hpN := hDneg p hp.1
      exact ⟨(p.1,firstStripPowerV c ε p.2),⟨⟨p,hp.1,rfl⟩,by
        change firstStripPowerV c ε t ≤ firstStripPowerV c ε p.2
        rw [hPow _ (hts.trans hs),hPow _ hpN]
        exact hF.strictMonoOn.monotoneOn (hts.trans hs) hpN hp.2⟩,
        Prod.ext rfl (by rw [hPow _ hpN]; exact hF.leftInvOn hpN)⟩
  have hBoxN : N ⊆ (univ : Set ℝ) ×ˢ Iio 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_univ _,by change firstStripPowerV c ε z.2 < 0; rw [hPow _ (hDneg z hz)];
                         exact hF.mapsTo (hDneg z hz)⟩
  have hL0 := outgoing_image_geometry hF.symm (inter_subset_left.trans hBoxN) hCL hLL
  have hR0 := outgoing_image_geometry hF.symm (inter_subset_left.trans hBoxN) hCR hLR
  rw [hLeft] at hL0
  rw [hRight] at hR0
  let χ := H ∘ b0Vchart n
  have hBand : Icc uIn s ⊆ Iio 0 := fun _ hv => hv.2.trans_lt hs
  have hUS := ht.trans hts
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hPower,hPowerPos⟩ := bnc01_power_chart hn₁
  obtain ⟨hSmooth,_,hHPos⟩ := bnc01_common_smooth hn₁ hStar.2
  have hχ : ContDiffOn ℝ 4 χ (Icc uIn s) :=
    (hSmooth.of_le (by simp)).contDiffOn.comp ((hPower.of_le (by simp)).mono hBand)
      (fun _ _ => mem_univ _)
  have hχPos (v : ℝ) (hv : v ∈ Icc uIn s) : 0 < derivWithin χ (Icc uIn s) v := by
    have hd := ((hPower.differentiableOn (by simp)) v (hBand hv)).differentiableAt
      (isOpen_Iio.mem_nhds (hBand hv))
    have h := ((hSmooth.differentiable (by simp) _).hasDerivAt.comp v hd.hasDerivAt)
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hUS v hv)]
    exact mul_pos (hHPos _) (hPowerPos v (hBand hv))
  obtain ⟨hChart,_,_,_⟩ := bnc01_compact_diffeomorphism hUS hχ hχPos
  have hχu : χ uIn = uIn :=
    bnc01_common_centre hn₁ hStar.2 (ht.le.trans hStar.1.le)
  have hStrict : StrictMonoOn χ (Iio (0 : ℝ)) := by
    intro x hx y hy hxy
    exact (bnc01_common_smooth hn₁ hStar.2).2.1 ((b0Vchart_lt_iff hn₁ hx hy).2 hxy)
  have hBoxD : D ⊆ (univ : Set ℝ) ×ˢ Icc uIn s := by
    intro p hp
    have hMem : F p ∈ P := by
      rcases le_total p.2 t with hl | hr
      · exact hSubL (mem_image_of_mem _ ⟨hp,hl⟩)
      · exact hSubR (mem_image_of_mem _ ⟨hp,hr⟩)
    have hLower : uIn ≤ χ p.2 := hMem.1.trans hMem.2.2.1
    exact ⟨mem_univ _,(hStrict.le_iff_le hu.2 (hDneg p hp)).mp (hχu.symm ▸ hLower),hp.2⟩
  obtain ⟨hUniqueL,hClosureL⟩ :=
    outgoing_image_geometry hChart (inter_subset_left.trans hBoxD) hL0.1 hL0.2
  obtain ⟨hUniqueR,hClosureR⟩ :=
    outgoing_image_geometry hChart (inter_subset_left.trans hBoxD) hR0.1 hR0.2
  exact ⟨hSubL,hUniqueL,hClosureL,hSubR,hUniqueR,hClosureR⟩

end CriticalCollapse.BnChainB
