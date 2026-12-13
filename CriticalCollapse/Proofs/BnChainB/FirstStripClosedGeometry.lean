module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripFixedConeLabels
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Elem EpsChainB NCData RrChainA RrChainC RrChainD Rrx294

private theorem closed_linear_cut {D : Set (ℝ × ℝ)}
    (hD : Convex ℝ D) (hClosure : D ⊆ closure (interior D))
    (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hf : Continuous f) (s : ℝ)
    (hWitness : ∃ p ∈ D, f p < s) :
    let T := D ∩ {p | f p ≤ s}
    UniqueDiffOn ℝ T ∧ T ⊆ closure (interior T) := by
  intro T
  let O : Set (ℝ × ℝ) := {p | f p < s}
  have ho : IsOpen O := isOpen_lt hf continuous_const
  obtain ⟨p,hp,hp'⟩ := hWitness
  obtain ⟨q,hq,hqD⟩ := mem_closure_iff_nhds.mp (hClosure hp) O (ho.mem_nhds hp')
  have hT : Convex ℝ T := hD.inter (convex_halfSpace_le f.isLinear s)
  have hSub : O ∩ interior D ⊆ T := by
    intro z hz
    exact ⟨interior_subset hz.2, (show f z < s from hz.1).le⟩
  have hN : (interior T).Nonempty :=
    ⟨q,(ho.inter isOpen_interior).subset_interior_iff.mpr hSub ⟨hq,hqD⟩⟩
  exact ⟨uniqueDiffOn_convex hT hN,
    fun _ hx => GT03.mem_closure_interior_of_convex hT hN hx⟩

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₃/P₄).
In the source real power chart, the actual first strip on either side
of the outgoing anomaly seam has unique derivatives and is contained
in the closure of its interior. The per-cone epsilon cutoff puts the
matching curve strictly below the seam on the initial cone, so both
one-sided derivative domains include genuine interior points. -/
theorem bncdCH_first_strip_closed_power_domains {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∃ e > 0, ∀ ε ∈ Ioo 0 e,
      let c := b0c n
      let t := uEps ε
      let s := firstStripPowerV c ε t
      let D := (fun p : ℝ × ℝ => (p.1,firstStripPowerV c ε p.2)) '' firstStrip c Λ uIn ε
      let L := D ∩ {p | p.2 ≤ s}
      let R := D ∩ {p | s ≤ p.2}
      UniqueDiffOn ℝ L ∧ L ⊆ closure (interior L) ∧
      UniqueDiffOn ℝ R ∧ R ⊆ closure (interior R) := by
  obtain ⟨U,hU,hLabels⟩ := firstStrip_fixedConeLabels hn hΛ
  obtain ⟨US,hUS,eS,heS,he16,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,?_⟩
  intro uIn hu
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  obtain ⟨e,he,hLabels⟩ := hLabels uIn huU
  refine ⟨min e eS,lt_min he heS,?_⟩
  intro ε hε c t s D L R
  obtain ⟨_,hLs,hRs,_,hut⟩ := hLabels ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hTs,hSb,hB0,_,_⟩ :=
    hSeam uIn hu.2 huS ε hε.1 (hε.2.le.trans (min_le_right _ _)) hut
  have ht : t < 0 := uEps_neg hε.1
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hPars := rrP_parameterShifts hc₀ hc₁ hε.1.le
    (hε.2.le.trans ((min_le_right _ _).trans he16))
  have hdLo : 3/4 ≤ (cEps c ε)^2 := hPars.2.2.2.1.le
  have hdHi : (cEps c ε)^2 < 1 := hPars.2.2.2.2.1.trans_lt hc₁
  have hd : cEps c ε ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le hdLo)
  let K := (curveCoeffEps c Λ ε)^(1-(cEps c ε)^2)
  let β := 2-alphaEps c ε
  have hK : 0 < K := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  have hβ : 0 < β := by
    dsimp [β,alphaEps]
    nlinarith [mul_pos (sub_pos.mpr hdHi) (by positivity : 0 < (cEps c ε)^2+2)]
  have hβ1 : β ≤ 1 := by dsimp [β,alphaEps]; nlinarith [sq_nonneg ((cEps c ε)^2)]
  have hNeg (p : ℝ × ℝ) (hp : p ∈ firstStrip c Λ uIn ε) : p.2 < 0 :=
    hp.2.trans_lt (hSb.trans hB0)
  have hPower (v : ℝ) (hv : v < 0) :
      firstStripPowerV c ε v = negativePowerChart (1-(cEps c ε)^2) v := by
    unfold firstStripPowerV firstStripIndex negativePowerChart
    rw [abs_of_neg hv]
    congr 2
    field_simp [ne_of_gt (sub_pos.mpr hdHi)]
  have hDomain : D = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧
      -(K*|p.1|^β) ≤ p.2 ∧ p.2 ≤ -(K*|t|^β)} := by
    have heq : EqOn (fun p : ℝ × ℝ => (p.1,firstStripPowerV c ε p.2))
        (fun p : ℝ × ℝ => (p.1,negativePowerChart (1-(cEps c ε)^2) p.2))
        (firstStrip c Λ uIn ε) :=
      fun p hp => Prod.ext rfl (hPower p.2 (hNeg p hp))
    exact heq.image_eq.trans (firstStripPower_eq_realFirstStrip hΛ hd hdHi ht)
  have hD0 := realFirstStrip_calculus hut ht hK hβ hβ1
  have hConv : Convex ℝ D := hDomain.symm ▸ hD0.1
  have hClosure : D ⊆ closure (interior D) := hDomain.symm ▸ hD0.2.2.2
  have hCurve : vCurveEps c Λ ε uIn < epsilonSeam c Λ ε :=
    (rr64bW_curveStrictMono hΛ hd) hu.2.le ht.le hut
  have hMem (v : ℝ) (hv : v ∈ Icc (vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε)) :
      (uIn,firstStripPowerV c ε v) ∈ D :=
    ⟨(uIn,v),⟨⟨le_rfl,hut.le,hv.1,(hv.2.trans_lt (hSb.trans hB0)).le⟩,hv.2⟩,rfl⟩
  let v : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have hV : Continuous v := continuous_snd
  have hLow := closed_linear_cut hConv hClosure v hV s
    ⟨_,hMem _ ⟨le_rfl,hCurve.le⟩,hLs⟩
  have hHigh := closed_linear_cut hConv hClosure (-v) hV.neg (-s)
    ⟨_,hMem _ ⟨hCurve.le,le_rfl⟩,neg_lt_neg hRs⟩
  have hEq : D ∩ {p | (-v) p ≤ -s} = R := by
    ext p
    change (p ∈ D ∧ -p.2 ≤ -s) ↔ p ∈ D ∧ s ≤ p.2
    rw [neg_le_neg_iff]
  rw [hEq] at hHigh
  exact ⟨hLow.1,hLow.2,hHigh.1,hHigh.2⟩

end CriticalCollapse.BnChainB
