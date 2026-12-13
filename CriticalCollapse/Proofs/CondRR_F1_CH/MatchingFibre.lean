module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.Locex173.WcAux
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.Ren227.Taylor
public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
public import CriticalCollapse.Proofs.RrChainC.CorrectedOutgoingJets
public import CriticalCollapse.Proofs.RrChainC.CurveNormalizedJetPullback

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull EpsChainB RrChainB RrChainC

private theorem iteratedDerivWithin_of_subset
    {J I : Set ℝ} {f : ℝ → ℝ} {j : ℕ} {v : ℝ}
    (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ j f I) (hv : v ∈ J) :
    iteratedDerivWithin j f J v = iteratedDerivWithin j f I v := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hJI hJ hI hf hv]

/-- The corrected outgoing jet on the strip side agrees with its
reading on a nondegenerate incoming-end fibre. The strip and the fibre
can meet only at the evaluation point. Both use the same smooth
restriction of the anomaly and the same ambient raw logarithmic lapse. -/
theorem rrF1Ch_correctedFibreJets
    {E B : Set (ℝ × ℝ)} {z Vend lo hi u a b v : ℝ}
    {H : ℝ → ℝ} {L Lhat : ℝ × ℝ → ℝ}
    (hBE : B ⊆ E) (hB : UniqueDiffOn ℝ B) (hE : UniqueDiffOn ℝ E)
    (hL : ContDiffOn ℝ (3 : ℕ) L E)
    (hH : ContinuousOn H (Icc z Vend)) (hSide : Icc lo hi ⊆ Icc z Vend)
    (hlohi : lo < hi) (hMap : MapsTo Prod.snd B (Icc lo hi))
    (hSmooth : ContDiffOn ℝ (3 : ℕ) H (Icc lo hi))
    (hab : a < b) (hSub : Icc a b ⊆ Icc lo hi)
    (hFibre : MapsTo (fun w => (u,w)) (Icc a b) E)
    (hv : v ∈ Icc a b) (hp : (u,v) ∈ B) :
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let D := F '' B
    let J := Icc a b
    let K := Icc (χ a) (χ b)
    let f := fun w => L (u,w) - H w
    (∀ q ∈ B, Lhat (F q) = L q - H q.2) →
    ∀ j ≤ 3, iteratedDerivWithin j (f ∘ Function.invFunOn χ J) K (χ v) =
      ((partialV D)^[j] Lhat) (u, χ v) := by
  intro χ F D J K f hPull
  obtain ⟨hχ, hJac⟩ := firstStrip_correctedChart_sideDiffeo hH hSide
    ordConnected_Icc
    (show (Icc lo hi).Nontrivial from
      ⟨lo, ⟨le_rfl, hlohi.le⟩, hi, ⟨hlohi.le, le_rfl⟩, hlohi.ne⟩)
    (by exact hSmooth)
  let C : IsNullReparam 4 id id χ (Function.invFunOn χ (Icc lo hi))
      univ univ (Icc lo hi) (χ '' Icc lo hi) B D :=
    ⟨{
      ordConnected := ordConnected_univ
      ordConnected' := ordConnected_univ
      nontrivial := nontrivial_univ
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := strictMono_id.strictMonoOn _ },
      hχ, fun _ hq => ⟨mem_univ _, hMap hq⟩, rfl⟩
  let Lclean := fun q : ℝ × ℝ => L q - H q.2
  have hHJ : ContDiffOn ℝ (3 : ℕ) H J := hSmooth.mono hSub
  have hLJ : ContDiffOn ℝ (3 : ℕ) (fun w => L (u,w)) J :=
    hL.comp (contDiffOn_const.prodMk contDiffOn_id) hFibre
  have hf : ContDiffOn ℝ (3 : ℕ) f J := hLJ.sub hHJ
  have hUD := uniqueDiffOn_Icc hlohi
  have hUJ := uniqueDiffOn_Icc hab
  let R : Set (ℝ × ℝ) := univ ×ˢ Icc lo hi
  have hR : UniqueDiffOn ℝ R := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hUD
  have hBR : B ⊆ R := fun q hq => ⟨mem_univ _, hMap hq⟩
  have hHR : ContDiffOn ℝ (3 : ℕ) (H ∘ Prod.snd) R :=
    hSmooth.comp contDiffOn_snd (fun _ hq => hq.2)
  have hClean : ContDiffOn ℝ (3 : ℕ) Lclean B := (hL.mono hBE).sub (hHR.mono hBR)
  have hCleanJets (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j f J v = ((partialV B)^[j] Lclean) (u,v) := by
    have hj' : (j : WithTop ℕ∞) ≤ (3 : ℕ) := by exact_mod_cast hj
    have hRaw := P66ExtA.sourceSlice_partialV_jets hE hUJ hFibre hL j hj v hv
    have hRawB := Ren227.iterate_partialV_subset hBE hB hE hL hj hp
    have hAnomaly := P66ExtA.sourceSlice_partialV_jets hR hUD
      (fun w (hw : w ∈ Icc lo hi) => show (u,w) ∈ R from ⟨mem_univ _, hw⟩) hHR j hj v (hSub hv)
    have hAnomalyB := Ren227.iterate_partialV_subset hBR hB hR hHR hj hp
    have hAnomalyJ := iteratedDerivWithin_of_subset hSub hUJ hUD (hSmooth.of_le hj') hv
    have hSplit := Locex173.iterate_partialV_sub hB j
      ((hL.of_le hj').mono hBE) ((hHR.of_le hj').mono hBR) hp
    change ((partialV B)^[j] Lclean) (u,v) =
      ((partialV B)^[j] L) (u,v) - ((partialV B)^[j] (H ∘ Prod.snd)) (u,v) at hSplit
    change iteratedDerivWithin j H (Icc lo hi) v =
      ((partialV R)^[j] (H ∘ Prod.snd)) (u,v) at hAnomaly
    rw [hSplit, hRawB, hAnomalyB, ← hRaw, ← hAnomaly, ← hAnomalyJ]
    exact iteratedDerivWithin_sub hv hUJ ((hLJ.of_le hj') v hv) ((hHJ.of_le hj') v hv)
  have hJDeriv (w : ℝ) (hw : w ∈ J) : HasDerivWithinAt χ (Real.exp (H w)) J w :=
    (rrF1ChDef_hasDerivWithinAt hH (hSide (hSub hw))).mono (hSub.trans hSide)
  have hJets := rr64b2Seam_correctedOutgoingJets C hB
    (hSmooth.of_le (by norm_num)) hJac (by exact hClean) hPull hp
  have hPullback := rrF1T2_normalizedJetPullback hab hv
    (hHJ.of_le (by norm_num)) hJDeriv (by exact hf)
  have hHfirst := iteratedDerivWithin_of_subset (j := 1) hSub hUJ hUD
    (hSmooth.of_le (by norm_num)) hv
  have hHsecond := iteratedDerivWithin_of_subset (j := 2) hSub hUJ hUD
    (hSmooth.of_le (by norm_num)) hv
  have hFirst := hCleanJets 1 (by decide)
  have hSecond := hCleanJets 2 (by decide)
  have hThird := hCleanJets 3 (by decide)
  have hCharts := rrF1ChDef_subintervalDiffeomorphism hab 2
    (hHJ.of_le (by norm_num)) hJDeriv
  simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero,
    Function.iterate_succ_apply', Function.iterate_zero_apply] at hFirst hSecond hThird hHfirst hHsecond
  intro j hj
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · simp only [iteratedDerivWithin_zero, Function.iterate_zero_apply, Function.comp_apply]
    rw [hCharts.leftInvOn hv]
    exact (hPull _ hp).symm
  · rw [iteratedDerivWithin_one, hPullback.1]
    change Real.exp (-H v) * derivWithin f J v = partialV D Lhat (u, χ v)
    rw [hFirst]
    exact hJets.1.symm
  · rw [hPullback.2.1, rrF1ChDef_second hUJ
      (hHJ.of_le (by norm_num)) (hf.of_le (by norm_num)) hv,
      hHfirst, hFirst, hSecond]
    rw [show -2 * H v = (2 : ℕ) * (-H v) by push_cast; ring, Real.exp_nat_mul]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hJets.2.1.symm
  · rw [hPullback.2.2, rrF1ChDef_third hUJ (hHJ.of_le (by norm_num)) (by exact hf) hv,
      hHfirst, hHsecond, hFirst, hSecond, hThird]
    rw [show -3 * H v = (3 : ℕ) * (-H v) by push_cast; ring, Real.exp_nat_mul]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hJets.2.2.symm

/-- Read the corrected matching-fibre lapse directly from the
classical physical development. The strip inverse uses the B1
interval, while the smooth side may extend past its lower endpoint
to accommodate the Region I fibre. -/
theorem rrF1Ch_physicalCorrectedFibreJets
    {E B : Set (ℝ × ℝ)} {Λ b z z₀ Vend lo hi a vEnd u V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {H : ℝ → ℝ}
    (hb : 0 < b) (hz : z < Vend) (hz₀ : z₀ ≤ z)
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hB : UniqueDiffOn ℝ B)
    (hH : ContinuousOn H (Icc z₀ Vend))
    (hSide : Icc lo hi ⊆ Icc z₀ Vend) (hlohi : lo < hi)
    (hSmooth : ContDiffOn ℝ (3 : ℕ) H (Icc lo hi))
    (hMap : MapsTo Prod.snd B (Icc lo hi))
    (hGlobal : MapsTo Prod.snd B (Icc z Vend))
    (hab : a < vEnd) (hSub : Icc a vEnd ⊆ Icc lo hi)
    (hEnd : vEnd < 0) (hv : V ∈ Icc a vEnd) (hq : (u,V) ∈ B) :
    let m := 1/(2*b)
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let w := fun p : ℝ × ℝ => (p.1, negativePowerChart b⁻¹ p.2)
    let O := fun p => Ω (w p)/(b*(-(w p).2)^(b-1))
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let D := F '' B
    let J := Icc a vEnd
    let K := Icc (χ a) (χ vEnd)
    let inv := Function.invFunOn χ (Icc z Vend)
    let Lhat := fun p => Real.log (O (p.1,inv p.2)*Real.exp (-H (inv p.2)))
    let f := fun w => Real.log
      ((2*m*|w|^(2*m-1)*Ω (u,outgoingPowerInverse m w))*Real.exp (-H w))
    B ⊆ P '' (E ∩ Prod.snd ⁻¹' Iio 0) →
    (∀ W ∈ J, (u,outgoingPowerInverse m W) ∈ E) →
    ∀ j ≤ 3, iteratedDerivWithin j (f ∘ Function.invFunOn χ J) K (χ V) =
      ((partialV D)^[j] Lhat) (u,χ V) := by
  intro m P w O χ F D J K inv Lhat f hBSub hFibre j hj
  let Eneg := E ∩ Prod.snd ⁻¹' Iio 0
  have hENeg : ∀ p ∈ Eneg, p.2 < 0 := fun _ hp => hp.2
  have hSolNeg := Model2.isDoubleNullSolution_mono hSol (inter_subset_left : Eneg ⊆ E)
    (hSol.2.1.inter (isOpen_Iio.preimage continuous_snd))
  have hPower := (negativePowerChart_solution_iff hb hENeg 3).mpr hSolNeg
  let L := fun q => Real.log (O q)
  have hL : ContDiffOn ℝ (3 : ℕ) L (P '' Eneg) :=
    hPower.2.2.1.log fun p hp => (hPower.2.2.2.2.2.1 p hp).ne'
  have hPos := hPower.2.2.2.2.2.1
  have hm : 0 < m := div_pos one_pos (mul_pos (by norm_num) hb)
  have hmb : b⁻¹ = 2*m := by dsimp only [m]; field_simp
  have hBack (W : ℝ) : w (u,W) = (u,outgoingPowerInverse m W) := by
    exact Prod.ext rfl (by simp only [w, negativePowerChart, outgoingPowerInverse, hmb])
  have hNeg (W : ℝ) (hW : W ∈ J) : W < 0 := hW.2.trans_lt hEnd
  have hRawFibre : MapsTo (fun W => (u,W)) J (P '' Eneg) := by
    intro W hW
    have hr := hNeg W hW
    refine ⟨w (u,W), ⟨by rw [hBack]; exact hFibre W hW,
      (negativePowerChart_diffeomorphism hb 1).mapsTo_inv hr⟩, ?_⟩
    exact Prod.ext rfl ((negativePowerChart_diffeomorphism hb 1).rightInvOn hr)
  have hg := rrF1ChDef_diffeomorphism hz 0
    (contDiffOn_zero.mpr (hH.mono (Icc_subset_Icc_left hz₀)))
  have hPull (q : ℝ × ℝ) (h : q ∈ B) : Lhat (F q) = L q - H q.2 := by
    have hInv : inv (χ q.2) = q.2 := hg.leftInvOn (hGlobal h)
    change Real.log (O (q.1,inv (χ q.2))*Real.exp (-H (inv (χ q.2)))) = _
    rw [hInv, Real.log_mul (hPos q (hBSub h)).ne' (Real.exp_ne_zero _), Real.log_exp]
    rfl
  have hEq : EqOn f (fun W => L (u,W)-H W) J := by
    intro W hW
    have hW₀ := hNeg W hW
    have hWp : 0 < -W := neg_pos.mpr hW₀
    have hJac : (b*(-(w (u,W)).2)^(b-1))⁻¹ = 2*m*|W|^(2*m-1) := by
      simp only [w, negativePowerChart, neg_neg]
      rw [mul_inv, ← Real.rpow_mul hWp.le, ← Real.rpow_neg hWp.le, hmb, abs_of_neg hW₀]
      congr 2
      have hOne : 2*m*b = 1 := by dsimp only [m]; field_simp
      nlinarith only [hOne]
    change Real.log ((2*m*|W|^(2*m-1)*Ω (u,outgoingPowerInverse m W))*Real.exp (-H W)) =
      Real.log (Ω (w (u,W))/(b*(-(w (u,W)).2)^(b-1))) - H W
    have hWV : 0 < |W| := abs_pos.mpr hW₀.ne
    have hΩ : 0 < Ω (u,outgoingPowerInverse m W) := hSol.2.2.2.2.2.1 _ (hFibre W hW)
    rw [div_eq_mul_inv, hJac, hBack, mul_comm (Ω _),
      Real.log_mul (show (2*m*|W|^(2*m-1)*Ω (u,outgoingPowerInverse m W)) ≠ 0 by positivity)
        (Real.exp_ne_zero _), Real.log_exp]
    rfl
  have hJDeriv (W : ℝ) (hW : W ∈ J) : HasDerivWithinAt χ (Real.exp (H W)) J W :=
    (rrF1ChDef_hasDerivWithinAt hH (hSide (hSub hW))).mono (hSub.trans hSide)
  have hDiffeo := rrF1ChDef_subintervalDiffeomorphism hab 2
    ((hSmooth.mono hSub).of_le (by norm_num)) hJDeriv
  have hEqHat : EqOn (f ∘ Function.invFunOn χ J)
      ((fun W => L (u,W)-H W) ∘ Function.invFunOn χ J) K :=
    fun _ hW => hEq (hDiffeo.mapsTo_inv hW)
  rw [iteratedDerivWithin_congr hEqHat (hDiffeo.mapsTo hv)]
  exact rrF1Ch_correctedFibreJets hBSub hB hPower.2.1 hL hH hSide hlohi hMap
    hSmooth hab hSub hRawFibre hv hq hPull j hj

/-- A nondegenerate incoming-end fibre and its strip side can use
different lower cutoffs. The constant left extension of the anomaly
permits both in one chart, whose endpoint normalization stays fixed. -/
theorem rrF1Ch_correctedJetOnClippedFibre
    {E B : Set (ℝ × ℝ)} {Λ b z σ Vend a u V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {H : ℝ → ℝ}
    (hb : 0 < b) (hz : z < σ) (hσ : σ < Vend)
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ) (hB : UniqueDiffOn ℝ B)
    (hLeft : ∀ W ≤ σ, H W = H σ) (hRight : ContDiffOn ℝ (3 : ℕ) H (Icc σ Vend))
    (hGlobal : MapsTo Prod.snd B (Icc z Vend)) (ha : a < V) (hCap : V ≤ Vend)
    (hNeg : V < 0) (hq : (u,V) ∈ B)
    (hSameSide : (V ≤ σ ∧ MapsTo Prod.snd B (Iic σ)) ∨
      (σ ≤ a ∧ MapsTo Prod.snd B (Ici σ))) :
    let m := 1/(2*b)
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let w := fun p : ℝ × ℝ => (p.1, negativePowerChart b⁻¹ p.2)
    let O := fun p => Ω (w p)/(b*(-(w p).2)^(b-1))
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let D := F '' B
    let J := Icc a V
    let K := Icc (χ a) (χ V)
    let inv := Function.invFunOn χ (Icc z Vend)
    let Lhat := fun p => Real.log (O (p.1,inv p.2)*Real.exp (-H (inv p.2)))
    let f := fun w => Real.log
      ((2*m*|w|^(2*m-1)*Ω (u,outgoingPowerInverse m w))*Real.exp (-H w))
    B ⊆ P '' (E ∩ Prod.snd ⁻¹' Iio 0) →
    (∀ W ∈ J, (u,outgoingPowerInverse m W) ∈ E) →
    iteratedDerivWithin 3 (f ∘ Function.invFunOn χ J) K (χ V) =
      ((partialV D)^[3] Lhat) (u,χ V) := by
  intro m P w O χ F D J K inv Lhat f hBSub hFibre
  let z₀ := min z a
  have hLo : z₀ ≤ z := min_le_left _ _
  have hLa : z₀ ≤ a := min_le_right _ _
  have hLoσ : z₀ < σ := lt_of_le_of_lt hLo hz
  have hSmoothL : ContDiffOn ℝ (3 : ℕ) H (Icc z₀ σ) :=
    contDiffOn_const.congr fun W hW => hLeft W hW.2
  have hH : ContinuousOn H (Icc z₀ Vend) := by
    rw [← Icc_union_Icc_eq_Icc hLoσ.le hσ.le]
    exact hSmoothL.continuousOn.union_of_isClosed hRight.continuousOn isClosed_Icc isClosed_Icc
  rcases hSameSide with ⟨hvl,hMap⟩ | ⟨hav,hMap⟩
  · exact rrF1Ch_physicalCorrectedFibreJets hb (hz.trans hσ) hLo hSol hB
      hH (Icc_subset_Icc_right hσ.le) hLoσ hSmoothL
      (fun q h => ⟨hLo.trans (hGlobal h).1,hMap h⟩) hGlobal ha
      (Icc_subset_Icc hLa hvl) hNeg ⟨ha.le,le_rfl⟩ hq hBSub hFibre 3 le_rfl
  · exact rrF1Ch_physicalCorrectedFibreJets hb (hz.trans hσ) hLo hSol hB
      hH (Icc_subset_Icc_left hLoσ.le) hσ hRight
      (fun q h => ⟨hMap h,(hGlobal h).2⟩) hGlobal ha
      (Icc_subset_Icc hav hCap) hNeg ⟨ha.le,le_rfl⟩ hq hBSub hFibre 3 le_rfl

end CriticalCollapse.Cond
