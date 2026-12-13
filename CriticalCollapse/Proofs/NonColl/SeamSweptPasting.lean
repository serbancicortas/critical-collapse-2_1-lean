module

public import CriticalCollapse.Proofs.NonColl.SeamJointRegularity
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.Reg41.Bridge
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology

private theorem sweptDerivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a l h : ℝ} {E : ℝ → ℝ} (hlh : l < h)
    (hE : ∀ v ∈ Icc l h, ContDiffAt ℝ 1 E v)
    (hgap : ∀ v ∈ Icc l h, a < E v)
    {f : (ℝ × ℝ) → F} {A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] F)}
    (hf : ContinuousOn f {p | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)})
    (hA : ContinuousOn A {p | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)})
    (hd : ∀ p ∈ {p : ℝ × ℝ | p.2 ∈ Ioo l h ∧ p.1 ∈ Ioo a (E p.2)},
      HasFDerivAt f (A p) p)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)) :
    HasFDerivWithinAt f (A p) {p | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)} p := by
  let R : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo l h
  let D : Set (ℝ × ℝ) := {q | q.2 ∈ Icc l h ∧ q.1 ∈ Icc a (E q.2)}
  let X : (ℝ × ℝ) → (ℝ × ℝ) := fun q => (a + q.1 * (E q.2 - a), q.2)
  let Y : (ℝ × ℝ) → (ℝ × ℝ) := fun q => ((q.1 - a) / (E q.2 - a), q.2)
  have hR : closure R = Icc (0 : ℝ) 1 ×ˢ Icc l h := by
    change closure (Ioo (0 : ℝ) 1 ×ˢ Ioo l h) = _
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo hlh.ne]
  have hX (q : ℝ × ℝ) (hq : q.2 ∈ Icc l h) : ContDiffAt ℝ 1 X q := by
    have hEq : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => E q.2) q :=
      (hE q.2 hq).comp q contDiffAt_snd
    exact (contDiffAt_const.add (contDiffAt_fst.mul (hEq.sub contDiffAt_const))).prodMk
      contDiffAt_snd
  have hY (q : ℝ × ℝ) (hq : q.2 ∈ Icc l h) : ContDiffAt ℝ 1 Y q := by
    have hEq : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => E q.2) q :=
      (hE q.2 hq).comp q contDiffAt_snd
    exact ((contDiffAt_fst.sub contDiffAt_const).div (hEq.sub contDiffAt_const)
      (sub_ne_zero.mpr (hgap q.2 hq).ne')).prodMk contDiffAt_snd
  have hXR : MapsTo X (closure R) D := by
    rw [hR]
    intro q hq
    have hspan := sub_pos.mpr (hgap q.2 hq.2)
    refine ⟨hq.2, ?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg hq.1.1 hspan.le)
    · change a + q.1 * (E q.2 - a) ≤ E q.2
      linarith only [mul_le_mul_of_nonneg_right hq.1.2 hspan.le]
  have hYR : MapsTo Y D (closure R) := by
    rw [hR]
    intro q hq
    have hspan := sub_pos.mpr (hgap q.2 hq.1)
    exact ⟨⟨div_nonneg (sub_nonneg.mpr hq.2.1) hspan.le,
      (div_le_one hspan).mpr (sub_le_sub_right hq.2.2 a)⟩, hq.1⟩
  have hXY (q : ℝ × ℝ) (hq : q.2 ∈ Icc l h) : X (Y q) = q := by
    apply Prod.ext
    · change a + (q.1 - a) / (E q.2 - a) * (E q.2 - a) = q.1
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hgap q.2 hq).ne')]
      ring
    · rfl
  have hXYevent : X ∘ Y =ᶠ[𝓝 p] id := by
    have hn : ∀ᶠ q in 𝓝 p, E q.2 - a ≠ 0 := by
      have hc : ContinuousAt (fun q : ℝ × ℝ => E q.2 - a) p :=
        ((hE p.2 hp.1).continuousAt.comp continuous_snd.continuousAt).sub
          continuousAt_const
      exact hc.eventually_ne (sub_ne_zero.mpr (hgap p.2 hp.1).ne')
    filter_upwards [hn] with q hq
    apply Prod.ext
    · change a + (q.1 - a) / (E q.2 - a) * (E q.2 - a) = q.1
      rw [div_mul_cancel₀ _ hq]
      ring
    · rfl
  have hDp : p ∈ D := hp
  have hy := hYR hDp
  have hXreg : ContDiffOn ℝ 1 X (closure R) := by
    intro q hq
    rw [hR] at hq
    exact (hX q hq.2).contDiffWithinAt
  have hPull (q : ℝ × ℝ) (hq : q ∈ R) :
      HasFDerivAt (f ∘ X) ((A (X q)).comp (fderiv ℝ X q)) q := by
    have hq' : q.2 ∈ Icc l h := Ioo_subset_Icc_self hq.2
    have hspan := sub_pos.mpr (hgap q.2 hq')
    have hInt : (X q).2 ∈ Ioo l h ∧ (X q).1 ∈ Ioo a (E (X q).2) := by
      refine ⟨hq.2, lt_add_of_pos_right _ (mul_pos hq.1.1 hspan), ?_⟩
      change a + q.1 * (E q.2 - a) < E q.2
      linarith only [mul_lt_mul_of_pos_right hq.1.2 hspan]
    exact (hd _ hInt).comp q ((hX q hq').differentiableAt (by norm_num)).hasFDerivAt
  let B (q : ℝ × ℝ) := (A (X q)).comp (fderiv ℝ X q)
  have hB : ContinuousOn B (closure R) := by
    have hdiff : ContinuousOn (fderiv ℝ X) (closure R) := by
      have hUni : UniqueDiffOn ℝ (closure R) := by
        rw [hR]
        exact uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc hlh)
      apply (hXreg.continuousOn_fderivWithin hUni (by norm_num)).congr
      intro q hq
      have hq' := hq
      rw [hR] at hq'
      exact ((hX q hq'.2).differentiableAt (by norm_num)).fderivWithin (hUni q hq) |>.symm
    exact (hA.comp hXreg.continuousOn hXR).clm_comp hdiff
  have hcont := hf.comp hXreg.continuousOn hXR
  have hlimit : Tendsto (fun q => fderiv ℝ (f ∘ X) q) (𝓝[R] (Y p)) (𝓝 (B (Y p))) := by
    apply ((hB _ hy).mono subset_closure).congr'
    exact eventually_nhdsWithin_of_forall (fun q hq => (hPull q hq).fderiv.symm)
  have hBound := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (hPull q hq).differentiableAt.differentiableWithinAt)
    ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo l h))
    (isOpen_Ioo.prod isOpen_Ioo)
    (fun q hq => (hcont q hq).mono subset_closure) hlimit
  have hDy := ((hY p hp.1).differentiableAt (by norm_num)).hasFDerivAt
  have hDx := ((hX (Y p) hp.1).differentiableAt (by norm_num)).hasFDerivAt
  have hid : (fderiv ℝ X (Y p)).comp (fderiv ℝ Y p) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ((hDx.comp p hDy).congr_of_eventuallyEq hXYevent.symm).fderiv.symm.trans fderiv_id
  have hcomp := hBound.comp p hDy.hasFDerivWithinAt hYR
  have hcoeff : (B (Y p)).comp (fderiv ℝ Y p) = A p := by
    dsimp only [B]
    rw [ContinuousLinearMap.comp_assoc, hid, hXY p hp.1, ContinuousLinearMap.comp_id]
  rw [hcoeff] at hcomp
  exact hcomp.congr' (fun q hq => congrArg f (hXY q hq.1).symm) hDp

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, final pasting at the curve).
Taylor jets on both open sides that extend continuously to the swept band
are Taylor jets on the entire closed band, including the crossing. -/
theorem seamC3S1_taylorOnSweptBand
    {a l v h : ℝ} {E : ℝ → ℝ} {k : ℕ}
    {f : (ℝ × ℝ) → ℝ} {J : (ℝ × ℝ) → FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}
    (hlv : l < v) (hvh : v < h)
    (hE : ∀ w ∈ Icc l h, ContDiffAt ℝ 1 E w)
    (hgap : ∀ w ∈ Icc l h, a < E w)
    (hleft : HasFTaylorSeriesUpToOn k f J
      {p | p.2 ∈ Ioo l v ∧ p.1 ∈ Ioo a (E p.2)})
    (hright : HasFTaylorSeriesUpToOn k f J
      {p | p.2 ∈ Ioo v h ∧ p.1 ∈ Ioo a (E p.2)})
    (hzero : ∀ p ∈ {p : ℝ × ℝ | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)},
      (J p 0).curry0 = f p)
    (hcont : ∀ j : ℕ, j ≤ k →
      ContinuousOn (J · j) {p | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)}) :
    HasFTaylorSeriesUpToOn k f J {p | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)} ∧
      ContDiffOn ℝ k f {p | p.2 ∈ Icc l h ∧ p.1 ∈ Icc a (E p.2)} := by
  let D (lo hi : ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ Icc lo hi ∧ p.1 ∈ Icc a (E p.2)}
  have hopen (lo hi : ℝ) (hs : Icc lo hi ⊆ Icc l h) :
      IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo lo hi ∧ p.1 ∈ Ioo a (E p.2)} := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have h₁ := (isOpen_Ioo.preimage continuous_snd).mem_nhds hp.1
    have h₂ := (isOpen_lt continuous_const continuous_fst).mem_nhds hp.2.1
    have hE' : ContinuousAt (fun q : ℝ × ℝ => E q.2) p :=
      (hE p.2 (hs (Ioo_subset_Icc_self hp.1))).continuousAt.comp continuous_snd.continuousAt
    have h₃ := continuous_fst.continuousAt.eventually_lt hE' hp.2.2
    filter_upwards [h₁,h₂,h₃] with q hq₁ hq₂ hq₃
    exact ⟨hq₁,hq₂,hq₃⟩
  have hd (lo hi : ℝ) (hlhi : lo < hi) (hs : Icc lo hi ⊆ Icc l h)
      (hside : HasFTaylorSeriesUpToOn k f J
        {p | p.2 ∈ Ioo lo hi ∧ p.1 ∈ Ioo a (E p.2)})
      (j : ℕ) (hj : j < (k : WithTop ℕ∞)) (p : ℝ × ℝ) (hp : p ∈ D lo hi) :
      HasFDerivWithinAt (J · j) (J p j.succ).curryLeft (D lo hi) p := by
    have hj' : j + 1 ≤ k := by
      have : j < k := by exact_mod_cast hj
      omega
    have hdsub : D lo hi ⊆ D l h := fun _ hq => ⟨hs hq.1, hq.2⟩
    apply sweptDerivative hlhi (fun x hx => hE x (hs hx)) (fun x hx => hgap x (hs hx))
      ((hcont j (by omega)).mono hdsub)
      (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin j.succ => ℝ × ℝ) ℝ).continuous.comp_continuousOn
        (hcont j.succ hj')).mono hdsub) _ hp
    exact fun q hq => (hside.fderivWithin j hj q hq).hasFDerivAt ((hopen lo hi hs).mem_nhds hq)
  have hlsub : Icc l v ⊆ Icc l h := fun _ hx => ⟨hx.1, hx.2.trans hvh.le⟩
  have hrsub : Icc v h ⊆ Icc l h := fun _ hx => ⟨hlv.le.trans hx.1, hx.2⟩
  have hD : D l h = D l v ∪ D v h := by
    ext p
    constructor
    · intro hp
      exact (le_total p.2 v).elim (fun hv => Or.inl ⟨⟨hp.1.1, hv⟩,hp.2⟩)
        (fun hv => Or.inr ⟨⟨hv,hp.1.2⟩,hp.2⟩)
    · rintro (hp | hp)
      · exact ⟨hlsub hp.1, hp.2⟩
      · exact ⟨hrsub hp.1, hp.2⟩
  have hclosed (lo hi : ℝ) (hs : Icc lo hi ⊆ Icc l h) : IsClosed (D lo hi) := by
    let P : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc lo hi
    have hP : IsClosed P := isClosed_Icc.preimage continuous_snd
    have hc : ContinuousOn (fun p : ℝ × ℝ => E p.2) P := by
      intro p hp
      exact ((hE p.2 (hs hp)).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
    have hle := hP.isClosed_le continuous_fst.continuousOn hc
    convert hle.inter (isClosed_le continuous_const continuous_fst) using 1
    ext p
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩,
      fun hp => ⟨hp.1.1, hp.2, hp.1.2⟩⟩
  have hTaylor : HasFTaylorSeriesUpToOn k f J (D l h) := by
    refine ⟨hzero, ?_, fun j hj => hcont j (by exact_mod_cast hj)⟩
    intro j hj p hp
    rw [hD] at hp ⊢
    by_cases hpL : p ∈ D l v
    · apply (hd l v hlv hlsub hleft j hj p hpL).union
      by_cases hpR : p ∈ D v h
      · exact hd v h hvh hrsub hright j hj p hpR
      · exact HasFDerivWithinAt.of_notMem_closure
          (by simpa only [(hclosed v h hrsub).closure_eq] using hpR)
    · apply (HasFDerivWithinAt.of_notMem_closure
        (by simpa only [(hclosed l v hlsub).closure_eq] using hpL)).union
      exact hd v h hvh hrsub hright j hj p (hp.resolve_left hpL)
  exact ⟨hTaylor, hTaylor.contDiffOn⟩

open NCData Elem Rrx294 RrChainC in
private theorem firstStripBandShape {c Λ uIn ε l h : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hhi : h < epsilonSeam c Λ ε) :
    let E := inverseEpsilonCurve c Λ ε
    (∀ w ∈ Icc l h, ContDiffAt ℝ 1 E w) ∧
    (∀ w ∈ Icc l h, uIn < E w) ∧
    (∀ q : ℝ × ℝ, q.2 ∈ Icc l h →
      (q ∈ firstStrip c Λ uIn ε ↔ q.1 ∈ Icc uIn (E q.2))) := by
  let E := inverseEpsilonCurve c Λ ε
  have hv := uEps_neg hε
  have htNeg : epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε (uEps ε) hΛ hc hv
  have hm := rr64bW_curveStrictMono hΛ hc
  have hcoef : 0 < curveCoeffEps c Λ ε := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hneg (w : ℝ) (hw : w ∈ Icc l h) : w < 0 :=
    hw.2.trans_lt (hhi.trans htNeg)
  have hE (w : ℝ) (hw : w ∈ Icc l h) : ContDiffAt ℝ 1 E w := by
    have hne : (-w) / curveCoeffEps c Λ ε ≠ 0 :=
      (div_pos (neg_pos.mpr (hneg w hw)) hcoef).ne'
    unfold E inverseEpsilonCurve
    exact ((Real.contDiffAt_rpow_const_of_ne hne).comp w
      (contDiffAt_id.neg.div_const _)).neg
  have hEnds (w : ℝ) (hw : w ∈ Icc l h) :
      uIn < E w ∧ E w ≤ uEps ε ∧ E w < 0 ∧ vCurveEps c Λ ε (E w) = w := by
    obtain ⟨hen, heq⟩ := rr64bW_inverseCurve hΛ hc (hneg w hw)
    refine ⟨?_, ?_, hen, heq⟩
    · by_contra! hle
      have hb := hm.monotoneOn hen.le (hIn.trans hv.le) hle
      rw [heq] at hb
      exact (hlo.trans_le hw.1).not_ge hb
    · by_contra! hlt
      have hb := hm hv.le hen.le hlt
      rw [heq] at hb
      exact (hw.2.trans_lt hhi).not_ge hb.le
  have hmem (q : ℝ × ℝ) (hq : q.2 ∈ Icc l h) :
      q ∈ firstStrip c Λ uIn ε ↔ q.1 ∈ Icc uIn (E q.2) := by
    obtain ⟨_, hehi, hen, heq⟩ := hEnds q.2 hq
    constructor
    · intro hp
      refine ⟨hp.1.1, ?_⟩
      by_contra! hlt
      have hb := hm hen.le (hp.1.2.1.trans hv.le) hlt
      rw [heq] at hb
      exact hb.not_ge hp.1.2.2.1
    · intro hp
      have hb := hm.monotoneOn (hp.2.trans hen.le) hen.le hp.2
      rw [heq] at hb
      have ht : q.2 ≤ epsilonSeam c Λ ε := hq.2.trans hhi.le
      exact ⟨⟨hp.1, hp.2.trans hehi, hb, ht.trans htNeg.le⟩, ht⟩
  exact ⟨hE, fun w hw => (hEnds w hw).1, hmem⟩

private theorem sweptBandCalculus {a : ℝ} {W : Set ℝ} {E : ℝ → ℝ}
    (hW : UniqueDiffOn ℝ W) (hWdense : W ⊆ closure (interior W))
    (hE : ∀ w ∈ W, ContDiffAt ℝ 1 E w) (hgap : ∀ w ∈ W, a < E w) :
    let D : Set (ℝ × ℝ) := {q | q.2 ∈ W ∧ q.1 ∈ Icc a (E q.2)}
    UniqueDiffOn ℝ D ∧ D ⊆ closure (interior D) := by
  let D : Set (ℝ × ℝ) := {q | q.2 ∈ W ∧ q.1 ∈ Icc a (E q.2)}
  let X : (ℝ × ℝ) → (ℝ × ℝ) := fun q => (a + q.1 * (E q.2 - a), q.2)
  let Y : (ℝ × ℝ) → (ℝ × ℝ) := fun q => ((q.1 - a) / (E q.2 - a), q.2)
  let R := Icc (0 : ℝ) 1 ×ˢ W
  have hX (q : ℝ × ℝ) (hq : q.2 ∈ W) : ContDiffAt ℝ 1 X q := by
    have hEq : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => E q.2) q :=
      (hE q.2 hq).comp q contDiffAt_snd
    exact (contDiffAt_const.add (contDiffAt_fst.mul (hEq.sub contDiffAt_const))).prodMk
      contDiffAt_snd
  have hY (q : ℝ × ℝ) (hq : q.2 ∈ W) : ContDiffAt ℝ 1 Y q := by
    have hEq : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => E q.2) q :=
      (hE q.2 hq).comp q contDiffAt_snd
    exact ((contDiffAt_fst.sub contDiffAt_const).div (hEq.sub contDiffAt_const)
      (sub_ne_zero.mpr (hgap q.2 hq).ne')).prodMk contDiffAt_snd
  have hXY (q : ℝ × ℝ) (hq : q.2 ∈ W) : X (Y q) = q := by
    apply Prod.ext
    · change a + (q.1 - a) / (E q.2 - a) * (E q.2 - a) = q.1
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hgap q.2 hq).ne')]
      ring
    · rfl
  have hMap : MapsTo X R D := by
    intro q hq
    have hs := sub_pos.mpr (hgap q.2 hq.2)
    refine ⟨hq.2, le_add_of_nonneg_right (mul_nonneg hq.1.1 hs.le), ?_⟩
    change a + q.1 * (E q.2 - a) ≤ E q.2
    linarith only [mul_le_mul_of_nonneg_right hq.1.2 hs.le]
  have hImage : X '' R = D := by
    apply hMap.image_subset.antisymm
    intro q hq
    have hs := sub_pos.mpr (hgap q.2 hq.1)
    exact ⟨Y q, ⟨⟨div_nonneg (sub_nonneg.mpr hq.2.1) hs.le,
      (div_le_one hs).mpr (sub_le_sub_right hq.2.2 a)⟩, hq.1⟩, hXY q hq.1⟩
  change UniqueDiffOn ℝ D ∧ D ⊆ closure (interior D)
  refine ⟨?_, ?_⟩
  · rw [← hImage]
    refine (uniqueDiffOn_Icc_zero_one.prod hW).image
      (f' := fderiv ℝ X) (fun q hq =>
        ((hX q hq.2).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt) ?_
    intro q hq
    have hXYevent : X ∘ Y =ᶠ[𝓝 (X q)] id := by
      have hn : ∀ᶠ p in 𝓝 (X q), E p.2 - a ≠ 0 := by
        have hc : ContinuousAt (fun p : ℝ × ℝ => E p.2 - a) (X q) :=
          ((hE (X q).2 hq.2).continuousAt.comp
            (continuous_snd.continuousAt (x := X q))).sub continuousAt_const
        exact hc.eventually_ne (sub_ne_zero.mpr (hgap q.2 hq.2).ne')
      filter_upwards [hn] with p hp
      apply Prod.ext
      · change a + (p.1 - a) / (E p.2 - a) * (E p.2 - a) = p.1
        rw [div_mul_cancel₀ _ hp]
        ring
      · rfl
    have hYq : Y (X q) = q := by
      apply Prod.ext
      · change (a + q.1 * (E q.2 - a) - a) / (E q.2 - a) = q.1
        rw [add_comm a, add_sub_cancel_right,
          mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hgap q.2 hq.2).ne')]
      · rfl
    have hDy := ((hY (X q) hq.2).differentiableAt (by norm_num)).hasFDerivAt
    have hDx := ((hX (Y (X q)) hq.2).differentiableAt (by norm_num)).hasFDerivAt
    have hId := ((hDx.comp (X q) hDy).congr_of_eventuallyEq hXYevent.symm).fderiv.symm.trans
      fderiv_id
    rw [hYq] at hId
    apply Function.Surjective.denseRange
    intro b
    exact ⟨fderiv ℝ Y (X q) b, DFunLike.congr_fun hId b⟩
  · intro q hq
    rw [← hImage] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    let O := Ioo (0 : ℝ) 1 ×ˢ interior W
    have hpc : p ∈ closure O := by
      rw [show O = Ioo (0 : ℝ) 1 ×ˢ interior W from rfl, closure_prod_eq,
        closure_Ioo zero_ne_one]
      exact ⟨hp.1, hWdense hp.2⟩
    refine closure_mono (t := interior D) ?_
      (((hX p hp.2).continuousAt.continuousWithinAt (s := O)).mem_closure_image hpc)
    rintro q ⟨z,hz,rfl⟩
    have hzW := interior_subset hz.2
    have hspan := sub_pos.mpr (hgap z.2 hzW)
    rw [mem_interior_iff_mem_nhds]
    have hv : Prod.snd ⁻¹' W ∈ 𝓝 (X z) :=
      continuous_snd.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2)
    have hl : a < (X z).1 := lt_add_of_pos_right _ (mul_pos hz.1.1 hspan)
    have hh : (X z).1 < E (X z).2 := by
      change a + z.1 * (E z.2 - a) < E z.2
      linarith only [mul_lt_mul_of_pos_right hz.1.2 hspan]
    have hcont : ContinuousAt (fun p : ℝ × ℝ => E p.2) (X z) :=
      (hE (X z).2 hzW).continuousAt.comp (continuous_snd.continuousAt (x := X z))
    filter_upwards [hv, continuous_const.continuousAt.eventually_lt continuous_fst.continuousAt hl,
      continuous_fst.continuousAt.eventually_lt hcont hh] with p hp hpl hph
    exact ⟨hp, hpl.le, hph.le⟩

open NCData Elem Rrx294 RrChainC in
/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, physical endpoint).
The actual first-strip band admits classical pasting of common continuous
Taylor jets up to and including its intersection with the matching curve. -/
theorem seamC3S1_taylorOnFirstStripBand
    {c Λ uIn ε l h : ℝ} {k : ℕ}
    {f : (ℝ × ℝ) → ℝ} {J : (ℝ × ℝ) → FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hlv : l < uEps ε)
    (hvh : uEps ε < h) (hhi : h < epsilonSeam c Λ ε)
    (hleft : HasFTaylorSeriesUpToOn k f J
      (firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo l (uEps ε)))
    (hright : HasFTaylorSeriesUpToOn k f J
      (firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo (uEps ε) h))
    (hzero : ∀ p ∈ firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Icc l h,
      (J p 0).curry0 = f p)
    (hcont : ∀ j : ℕ, j ≤ k →
      ContinuousOn (J · j) (firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Icc l h)) :
    HasFTaylorSeriesUpToOn k f J (firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Icc l h) ∧
      ContDiffOn ℝ k f (firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Icc l h) := by
  let E := inverseEpsilonCurve c Λ ε
  obtain ⟨hE, hgap, hmem⟩ := firstStripBandShape hΛ hc hε hIn hlo hhi
  have hD : firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Icc l h =
      {q : ℝ × ℝ | q.2 ∈ Icc l h ∧ q.1 ∈ Icc uIn (E q.2)} := by
    ext q
    exact ⟨fun hq => ⟨hq.2, (hmem q hq.2).mp hq.1⟩,
      fun hq => ⟨(hmem q hq.1).mpr hq.2, hq.1⟩⟩
  rw [hD] at hzero hcont ⊢
  apply seamC3S1_taylorOnSweptBand hlv hvh hE hgap _ _ hzero hcont
  · apply hleft.mono
    intro q hq
    have hband : q.2 ∈ Icc l h := ⟨hq.1.1.le, (hq.1.2.trans hvh).le⟩
    exact ⟨(hmem q hband).mpr (Ioo_subset_Icc_self hq.2), hq.1⟩
  · apply hright.mono
    intro q hq
    have hband : q.2 ∈ Icc l h := ⟨(hlv.trans hq.1.1).le, hq.1.2.le⟩
    exact ⟨(hmem q hband).mpr (Ioo_subset_Icc_self hq.2), hq.1⟩

open NCData Elem Rrx294 RrChainC in
/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, within-domain derivatives).
The closed first-strip band and its sides have unique derivatives, and
each is approached by its own interior, including the curved boundary. -/
theorem seamC3S1_firstStripBandCalculus
    {c Λ uIn ε l h : ℝ} {W : Set ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hhi : h < epsilonSeam c Λ ε)
    (hW : W ⊆ Icc l h) (hUnique : UniqueDiffOn ℝ W)
    (hClosure : W ⊆ closure (interior W)) :
    let D := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' W
    UniqueDiffOn ℝ D ∧ D ⊆ closure (interior D) := by
  let E := inverseEpsilonCurve c Λ ε
  obtain ⟨hE, hgap, hmem⟩ := firstStripBandShape hΛ hc hε hIn hlo hhi
  have hD : firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' W =
      {q : ℝ × ℝ | q.2 ∈ W ∧ q.1 ∈ Icc uIn (E q.2)} := by
    ext q
    exact ⟨fun hq => ⟨hq.2, (hmem q (hW hq.2)).mp hq.1⟩,
      fun hq => ⟨(hmem q (hW hq.1)).mpr hq.2, hq.1⟩⟩
  simpa only [hD] using sweptBandCalculus hUnique hClosure
    (fun w hw => hE w (hW hw)) (fun w hw => hgap w (hW hw))

open NCData Elem Rrx294 RrChainC B0 in
/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, mixed jets at the crossing).
Continuous representatives of the canonical mixed derivatives suffice
for classical pasting. The ordered Taylor coefficients are reconstructed
from the within-domain coordinate derivatives on the physical sides. -/
theorem seamC3S1_firstStripBandOfMixedRepresentatives
    {c Λ uIn ε l h : ℝ} {k : ℕ} {f : (ℝ × ℝ) → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hlv : l < uEps ε)
    (hvh : uEps ε < h) (hhi : h < epsilonSeam c Λ ε) :
    let P := firstStrip c Λ uIn ε
    let D := P ∩ Prod.snd ⁻¹' Icc l h
    let S := P ∩ Prod.snd ⁻¹' Ioo l (uEps ε)
    let T := P ∩ Prod.snd ⁻¹' Ioo (uEps ε) h
    ∀ (_ : ∀ A : Set (ℝ × ℝ), (A = S ∨ A = T) → ContDiffOn ℝ k f A)
      (G : ℕ → ℕ → (ℝ × ℝ) → ℝ),
      EqOn (G 0 0) f D →
      (∀ i j, i + j ≤ k → ContinuousOn (G i j) D ∧
        ∀ A : Set (ℝ × ℝ), (A = S ∨ A = T) →
          EqOn (G i j) ((partialU A)^[i] ((partialV A)^[j] f)) A) →
      ContDiffOn ℝ k f D := by
  classical
  intro P D S T hside G h0 hG
  let J (q : ℝ × ℝ) (j : ℕ) :
      ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ :=
    ∑ w : Fin j → Bool,
      G ((List.ofFn w).count true) ((List.ofFn w).count false) q • reg41Mono w
  have hjCount {j : ℕ} (w : Fin j → Bool) :
      (List.ofFn w).count true + (List.ofFn w).count false = j := by
    rw [GGGou2.word_counts, List.length_ofFn]
  have hrw {A : Set (ℝ × ℝ)} {j : ℕ} (w : Fin j → Bool) :
      reg41Word A j w f = GGGou2.wordPartial A (List.ofFn w) f := by
    induction j with
    | zero => simp [reg41Word, GGGou2.wordPartial]
    | succ j ih =>
      rw [reg41Word, List.ofFn_succ, ih]
      cases w 0 <;>
        simp only [GGGou2.wordPartial, reg41Partial_true, reg41Partial_false] <;> rfl
  have htaylor (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) : HasFTaylorSeriesUpToOn k f J A := by
    have hreg := hside A hA
    obtain ⟨hU, hcl⟩ : UniqueDiffOn ℝ A ∧ A ⊆ closure (interior A) := by
      have hgeo (W : Set ℝ) (hw : W ⊆ Icc l h) (hop : IsOpen W) :=
        seamC3S1_firstStripBandCalculus hΛ hc hε hIn hlo hhi hw hop.uniqueDiffOn
          (by rw [hop.interior_eq]; exact subset_closure)
      rcases hA with rfl | rfl
      · exact hgeo (Ioo l (uEps ε)) (fun _ hw => ⟨hw.1.le, (hw.2.trans hvh).le⟩) isOpen_Ioo
      · exact hgeo (Ioo (uEps ε) h) (fun _ hw => ⟨(hlv.trans hw.1).le, hw.2.le⟩) isOpen_Ioo
    apply (hreg.ftaylorSeriesWithin hU).congr_series
    intro j hj q hq
    have hj' : j ≤ k := by exact_mod_cast hj
    ext m
    change iteratedFDerivWithin ℝ j f A q m = J q j m
    rw [reg41_multilinear_expand]
    simp only [J, sum_apply, smul_apply, smul_eq_mul, reg41Mono_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [iteratedFDerivWithin_dir_eq_reg41Word hU hreg j hj' w q hq, hrw,
      GGGou2.wordPartial_eq_canonical hU hcl (List.ofFn w) hreg (by simpa using hj') hq,
      ← (hG _ _ ((hjCount w).trans_le hj')).2 A hA hq, mul_comm]
  have hcont (j : ℕ) (hj : j ≤ k) : ContinuousOn (J · j) D := by
    exact continuousOn_finsetSum _ (fun w _ =>
      ((hG _ _ ((hjCount w).trans_le hj)).1).smul continuousOn_const)
  have hz (q : ℝ × ℝ) (hq : q ∈ D) : (J q 0).curry0 = f q := by
    have caller := h0 hq
    simpa [J, ContinuousMultilinearMap.curry0, reg41Mono_apply] using caller
  exact (seamC3S1_taylorOnFirstStripBand hΛ hc hε hIn hlo hlv hvh hhi
    (htaylor S (Or.inl rfl)) (htaylor T (Or.inr rfl)) hz hcont).2

end CriticalCollapse.NonColl
