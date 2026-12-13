module

public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.Skel.RR_F1_S1
public import CriticalCollapse.Proofs.CondRR_F1_S1.Chart
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData EpsChainB B0 RrChainA RrChainB RrChainC RrChainD
  DoubleNull Riixi300 Rrx294

set_option autoImplicit false

private theorem stripSides {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (hu : uIn < uEps eps) (htop : uEps eps < epsilonSeam c Λ eps)
    (hS : UniqueDiffOn ℝ (firstStrip c Λ uIn eps)) :
    let t := uEps eps
    let S := firstStrip c Λ uIn eps
    let left := S ∩ Prod.snd ⁻¹' Iic t
    let right := S ∩ Prod.snd ⁻¹' Ici t
    ∀ side ∈ ({left, right} : Set (Set (ℝ × ℝ))),
      UniqueDiffOn ℝ side ∨ side.Subsingleton := by
  intro t S left right
  have ht : t < 0 := uEps_neg he
  let C := vCurveEps c Λ eps
  let top := epsilonSeam c Λ eps
  have hneg : top < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hMono : StrictMonoOn C (Iic 0) := rr64bW_curveStrictMono hΛ hd
  by_cases hlow : C uIn < t
  · obtain ⟨_, hC, _⟩ := rr64b1_realIndexFirstStrip (uIn := uIn) hΛ he hd
    let d := cEps c eps
    let last := uCurve d Λ t
    have hlastNeg : last < 0 := xi_uCurve_neg_of_neg hd hΛ ht
    have hlast : C last = t := by
      change vCurveEps c Λ eps (uCurve d Λ t) = t
      rw [hC, Riid288.vCurve_uCurve (sq_pos_of_ne_zero hd) hΛ ht]
    have huLast : uIn < last := (hMono.lt_iff_lt (hu.trans ht).le hlastNeg.le).mp
      (hlast.symm ▸ hlow)
    have hlastT : last < t := (hMono.lt_iff_lt hlastNeg.le ht.le).mp (hlast.symm ▸ htop)
    have hleft : left = regionIIBootXi d Λ uIn uIn t := by
      ext p
      constructor
      · intro hp
        have hpV : C p.1 ≤ p.2 := hp.1.1.2.2.1
        have hpV' : vCurve d Λ p.1 ≤ p.2 := by
          rw [← hC]
          exact hpV
        have hpLast := (hMono.le_iff_le (hp.1.1.2.1.trans ht.le) hlastNeg.le).mp
          (hlast.symm ▸ hpV.trans hp.2)
        exact ⟨⟨hp.1.1.1, hp.1.1.2.1.trans_lt ht, hpV', hp.2.trans_lt ht⟩,
          hp.1.1.1, hpLast, hp.2⟩
      · intro hp
        have hpU : p.1 ≤ t := hp.2.2.1.trans hlastT.le
        have hpV : vCurveEps c Λ eps p.1 ≤ p.2 := by
          rw [hC]
          exact hp.1.2.2.1
        exact ⟨⟨⟨hp.1.1, hpU, hpV, hp.1.2.2.2.le⟩,
          hp.2.2.2.trans htop.le⟩, hp.2.2.2⟩
    have hlDiff : UniqueDiffOn ℝ left := by
      rw [hleft]
      have hV : vCurve d Λ uIn ≤ t := by
        rw [← hC]
        exact hlow.le
      exact (regionIIBootXi_calculus hd hΛ
        ⟨le_rfl, hu.trans ht, hV, ht⟩ huLast).1
    have hrDiff : UniqueDiffOn ℝ right := by
      intro p hp
      rcases hp.2.lt_or_eq with hAbove | hAt
      · have hopen : IsOpen (Prod.snd ⁻¹' Ioi t : Set (ℝ × ℝ)) :=
          isOpen_Ioi.preimage continuous_snd
        have hlocal := (hS.inter hopen) p ⟨hp.1, hAbove⟩
        exact hlocal.mono (fun _ hq => ⟨hq.1, hq.2.le⟩)
      · let box := Icc uIn last ×ˢ Icc t top
        have hbox : box ⊆ right := by
          intro q hq
          have hqu : q.1 ≤ t := hq.1.2.trans hlastT.le
          have hqC : C q.1 ≤ t := (hMono.monotoneOn (hqu.trans ht.le) hlastNeg.le
            hq.1.2).trans_eq hlast
          exact ⟨⟨⟨hq.1.1, hqu, hqC.trans hq.2.1, hq.2.2.trans hneg.le⟩, hq.2.2⟩, hq.2.1⟩
        have hpC : C p.1 ≤ t := hAt.symm ▸ hp.1.1.2.2.1
        have hpLast := (hMono.le_iff_le (hp.1.1.2.1.trans ht.le) hlastNeg.le).mp
          (hlast.symm ▸ hpC)
        have hpBox : p ∈ box := ⟨⟨hp.1.1.1, hpLast⟩, ⟨hp.2, hp.1.2⟩⟩
        exact (((uniqueDiffOn_Icc huLast).prod (uniqueDiffOn_Icc htop)) p hpBox).mono hbox
    intro side hside
    rcases (mem_insert_iff.mp hside) with rfl | hside
    · exact Or.inl hlDiff
    · rw [mem_singleton_iff] at hside
      exact Or.inl (hside.symm ▸ hrDiff)
  · have hmin (p : ℝ × ℝ) (hp : p ∈ S) : t ≤ C p.1 :=
      (le_of_not_gt hlow).trans (hMono.monotoneOn (hu.trans ht).le
        (hp.1.2.1.trans ht.le) hp.1.1)
    have hlSmall : left.Subsingleton := by
      intro p hp q hq
      have hpt : p.2 = t := le_antisymm hp.2 ((hmin p hp.1).trans hp.1.1.2.2.1)
      have hqt : q.2 = t := le_antisymm hq.2 ((hmin q hq.1).trans hq.1.1.2.2.1)
      have hpC : C p.1 = t := le_antisymm (hp.1.1.2.2.1.trans hp.2) (hmin p hp.1)
      have hqC : C q.1 = t := le_antisymm (hq.1.1.2.2.1.trans hq.2) (hmin q hq.1)
      exact Prod.ext (hMono.injOn (hp.1.1.2.1.trans ht.le) (hq.1.1.2.1.trans ht.le)
        (hpC.trans hqC.symm)) (hpt.trans hqt.symm)
    have hrS : right = S := inter_eq_left.mpr (fun p hp => (hmin p hp).trans hp.1.2.2.1)
    intro side hside
    rcases (mem_insert_iff.mp hside) with rfl | hside
    · exact Or.inr hlSmall
    · rw [mem_singleton_iff] at hside
      rw [hside, hrS]
      exact Or.inl hS

/-- RR-F1-S1 (RR-F1-DOWNSTREAM §3.5, II-6), conditional on RR-F1-CH. -/
theorem RR_F1_S1_of_skel (h_RR_F1_CH : Skel.RR_F1_CH) : Skel.RR_F1_S1 := by
  -- The chart identity on the B1 range is independent of the CH estimates.
  clear h_RR_F1_CH
  intro n Λ hn hΛ inherited U e uIn huIn V0 hV0 Ωb rb φb hbg hcentre eps he
    c t d b m I S F T w Ω r φ source _ _ _ _ _ _ hSol _ _
    R P L Vend seam H₀ H χ Fhat That z hz J hH hRange inv wHat rHat LHat
    Dr DrHat left right γHat γbarHat φHat
  -- S1 uses the full B1 range. Its mixed data give both strict strip widths there.
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB1⟩ :=
    inherited.choose_spec.2.choose_spec.2.2
  obtain ⟨η, XL, Ωm, rm, φm, hMixed, _⟩ := hB1 uIn huIn V0 hV0 Ωb rb φb hbg hcentre eps he
  have ht : t < 0 := uEps_neg he.1
  have hu : uIn < t := hMixed.u_lt
  have htop : t < epsilonSeam c Λ eps := by
    have hgap : t + η ≤ epsilonSeam c Λ eps := hMixed.eta_right
    linarith [hMixed.eta_pos]
  have he16 : eps ≤ 1/16 := (he.2.le.trans (min_le_left _ _)).trans
    inherited.choose_spec.2.choose_spec.2.1
  obtain ⟨hc0, hc1⟩ := (b0Par_c_sq_mem n hn).1
  have hd : d ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hb : 0 < b := sub_pos.mpr
    (((rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.2.1).trans_lt hc1)
  have hPow (v : ℝ) (hv : v < 0) : firstStripPowerV c eps v = negativePowerChart b v := by
    unfold firstStripPowerV firstStripIndex negativePowerChart
    rw [abs_of_neg hv]
    congr 2
    change 1/(2*(1/(2*b))) = b
    field_simp
  have hvend : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hzVend : z < Vend := hz.trans (by
    change firstStripPowerV c eps t < firstStripPowerV c eps (epsilonSeam c Λ eps)
    rw [hPow _ ht, hPow _ hvend]
    exact (negativePowerChart_diffeomorphism hb 1).strictMonoOn ht hvend htop)
  have hneg : MapsTo Prod.snd S (Iio (0 : ℝ)) := fun q hq => hq.2.trans_lt hvend
  have hTDiff : UniqueDiffOn ℝ T :=
    (negativePowerChart_nullReparam hb hneg 2).uniqueDiffOn_image (by norm_num) hSol.2.1
  refine ⟨fun q hq f _ => (stripChart_bondi hzVend hH (.inl hTDiff) hRange R P L).1 q hq f, ?_⟩
  intro side hside Tside Dside radial q hq j _
  have hSub : side ⊆ S := by
    rcases mem_insert_iff.mp hside with rfl | hside
    · exact inter_subset_left
    · rw [mem_singleton_iff.mp hside]
      exact inter_subset_left
  have hTSub : Tside ⊆ T := image_mono hSub
  have hSideDiff : UniqueDiffOn ℝ Tside ∨ Tside.Subsingleton := by
    rcases stripSides hΛ he.1 hd hu htop hSol.2.1 side hside with hDiff | hSmall
    · have hChart := negativePowerChart_nullReparam hb (fun _ hp => hneg (hSub hp)) 2
      exact .inl (hChart.uniqueDiffOn_image (by norm_num) hDiff)
    · exact .inr (hSmall.image F)
  exact (stripChart_bondi hzVend hH hSideDiff (hRange.mono hTSub Subset.rfl) R P L).2 q hq j

#print axioms RR_F1_S1_of_skel

end CriticalCollapse.Cond
