module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter NCData Elem Rrx294 RrChainC
open scoped Topology

private theorem closure_sweptInterval {a l h : ℝ} {endpoint : ℝ → ℝ}
    (he : Continuous endpoint) (hlh : l < h) (ha : ∀ v ∈ Icc l h, a < endpoint v) :
    closure {p : ℝ × ℝ | p.2 ∈ Ioo l h ∧ a ≤ p.1 ∧ p.1 ≤ endpoint p.2} =
      {p : ℝ × ℝ | p.2 ∈ Icc l h ∧ a ≤ p.1 ∧ p.1 ≤ endpoint p.2} ∧
    {p : ℝ × ℝ | p.2 ∈ Icc l h ∧ a ≤ p.1 ∧ p.1 ≤ endpoint p.2} ⊆
      closure {p : ℝ × ℝ | p.2 ∈ Ioo l h ∧ a < p.1 ∧ p.1 < endpoint p.2} := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (a + q.1 * (endpoint q.2 - a), q.2)
  have hF : Continuous F :=
    (continuous_const.add (continuous_fst.mul
      ((he.comp continuous_snd).sub continuous_const))).prodMk continuous_snd
  have hclosed : IsClosed
      {p : ℝ × ℝ | p.2 ∈ Icc l h ∧ a ≤ p.1 ∧ p.1 ≤ endpoint p.2} :=
    (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst (he.comp continuous_snd)))
  have hsub : {p : ℝ × ℝ | p.2 ∈ Icc l h ∧ a ≤ p.1 ∧ p.1 ≤ endpoint p.2} ⊆
      closure {p : ℝ × ℝ | p.2 ∈ Ioo l h ∧ a < p.1 ∧ p.1 < endpoint p.2} := by
    intro p hp
    have hd := sub_pos.mpr (ha p.2 hp.1)
    let q : ℝ × ℝ := ((p.1 - a) / (endpoint p.2 - a), p.2)
    have hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc l h :=
      ⟨⟨div_nonneg (sub_nonneg.mpr hp.2.1) hd.le,
        (div_le_one hd).mpr (sub_le_sub_right hp.2.2 a)⟩, hp.1⟩
    have hFq : F q = p := by
      apply Prod.ext
      · change a + (p.1 - a) / (endpoint p.2 - a) * (endpoint p.2 - a) = p.1
        rw [div_mul_cancel₀ _ hd.ne']
        ring
      · rfl
    have hqcl : q ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo l h) := by
      rwa [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo hlh.ne]
    have hImage : F '' (Ioo (0 : ℝ) 1 ×ˢ Ioo l h) ⊆
        {p : ℝ × ℝ | p.2 ∈ Ioo l h ∧ a < p.1 ∧ p.1 < endpoint p.2} := by
      rintro _ ⟨x, hx, rfl⟩
      have hgap := sub_pos.mpr (ha x.2 (Ioo_subset_Icc_self hx.2))
      refine ⟨hx.2, ?_, ?_⟩
      · exact lt_add_of_pos_right _ (mul_pos hx.1.1 hgap)
      · dsimp only [F]
        linarith [mul_lt_mul_of_pos_right hx.1.2 hgap]
    exact closure_mono hImage
      (image_closure_subset_closure_image hF ⟨q, hqcl, hFq⟩)
  refine ⟨Subset.antisymm (closure_minimal (fun p hp => ?_) hclosed)
    (hsub.trans (closure_mono (fun p hp => ⟨hp.1, hp.2.1.le, hp.2.2.le⟩))), hsub⟩
  exact ⟨Ioo_subset_Icc_self hp.1, hp.2⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, swept strip near the seam).
The two physical strip sides have closed swept patches reaching the
matching curve, including at the crossing. Every transport slice stays
on its own side, and the closed patch is approached by its open interior. -/
theorem seamC3S1_firstStripSweptPatch {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (htop : uEps ε < epsilonSeam c Λ ε) (hIn : uIn ≤ uEps ε) :
    ∃ δ > 0,
      let v := uEps ε
      let E := inverseEpsilonCurve c Λ ε
      let P := firstStrip c Λ uIn ε
      let D := P ∩ Prod.snd ⁻¹' Icc (v - δ) (v + δ)
      let S := P ∩ Prod.snd ⁻¹' Ioo (v - δ) v
      let T := P ∩ Prod.snd ⁻¹' Ioo v (v + δ)
      IsClosed D ∧ closure S ∪ closure T = D ∧
      closure S ∩ closure T = Icc uIn (E v) ×ˢ {v} ∧
      D ⊆ closure (interior D) ∧
      ∀ A : Set (ℝ × ℝ), A = S ∨ A = T → ∀ p ∈ A,
        MapsTo (fun t : ℝ => (t,p.2)) (uIcc (E p.2) p.1) A := by
  let v := uEps ε
  let E := inverseEpsilonCurve c Λ ε
  let P := firstStrip c Λ uIn ε
  have hv : v < 0 := uEps_neg hε
  have htopNeg : epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε v hΛ hc hv
  have hmono := rr64bW_curveStrictMono hΛ hc
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  let δ := min (v - vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε - v) / 2
  have hd : 0 < δ := div_pos (lt_min (sub_pos.mpr hlow) (sub_pos.mpr htop)) two_pos
  have hdlo : vCurveEps c Λ ε uIn < v - δ := by
    dsimp only [δ] at hd ⊢
    linarith [min_le_left (v - vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε - v)]
  have hdhi : v + δ < epsilonSeam c Λ ε := by
    dsimp only [δ] at hd ⊢
    linarith [min_le_right (v - vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε - v)]
  have hcurve (w : ℝ) (hw : w ∈ Icc (v - δ) (v + δ)) :
      uIn < E w ∧ E w ≤ v ∧ E w < 0 ∧ vCurveEps c Λ ε (E w) = w := by
    obtain ⟨hen, heq⟩ := rr64bW_inverseCurve hΛ hc
      (hw.2.trans_lt (hdhi.trans htopNeg))
    have hlo : uIn < E w := by
      by_contra! hle
      have hbound := hmono.monotoneOn hen.le (hIn.trans hv.le) hle
      rw [heq] at hbound
      exact (hdlo.trans_le hw.1).not_ge hbound
    have hhi : E w ≤ v := by
      by_contra! hlt
      have hbound := hmono hv.le hen.le hlt
      rw [heq] at hbound
      exact (hw.2.trans_lt hdhi).not_ge hbound.le
    exact ⟨hlo, hhi, hen, heq⟩
  have hmem (p : ℝ × ℝ) (hp : p.2 ∈ Icc (v - δ) (v + δ)) :
      p ∈ P ↔ uIn ≤ p.1 ∧ p.1 ≤ E p.2 := by
    obtain ⟨_, hehi, hen, heq⟩ := hcurve p.2 hp
    constructor
    · intro hpP
      refine ⟨hpP.1.1, ?_⟩
      by_contra! hlt
      have hbound := hmono hen.le (hpP.1.2.1.trans hv.le) hlt
      rw [heq] at hbound
      exact hbound.not_ge hpP.1.2.2.1
    · rintro ⟨hpu, hpe⟩
      have hbound := hmono.monotoneOn (hpe.trans hen.le) hen.le hpe
      rw [heq] at hbound
      exact ⟨⟨hpu, hpe.trans hehi, hbound, hp.2.trans (hdhi.trans htopNeg).le⟩,
        hp.2.trans hdhi.le⟩
  refine ⟨δ, hd, ?_⟩
  dsimp only
  let D := P ∩ Prod.snd ⁻¹' Icc (v - δ) (v + δ)
  let S := P ∩ Prod.snd ⁻¹' Ioo (v - δ) v
  let T := P ∩ Prod.snd ⁻¹' Ioo v (v + δ)
  change IsClosed D ∧ closure S ∪ closure T = D ∧
    closure S ∩ closure T = Icc uIn (E v) ×ˢ {v} ∧ D ⊆ closure (interior D) ∧ _
  have hlo : v - δ < v := by linarith
  have hhi : v < v + δ := by linarith
  have hD : D = {p | p.2 ∈ Icc (v - δ) (v + δ) ∧ uIn ≤ p.1 ∧ p.1 ≤ E p.2} := by
    ext p
    exact ⟨fun hp => ⟨hp.2, (hmem p hp.2).mp hp.1⟩,
      fun hp => ⟨(hmem p hp.1).mpr hp.2, hp.1⟩⟩
  have hs : S = {p | p.2 ∈ Ioo (v - δ) v ∧ uIn ≤ p.1 ∧ p.1 ≤ E p.2} := by
    ext p
    exact ⟨fun hp => ⟨hp.2, (hmem p ⟨hp.2.1.le, hp.2.2.le.trans hhi.le⟩).mp hp.1⟩,
      fun hp => ⟨(hmem p ⟨hp.1.1.le, hp.1.2.le.trans hhi.le⟩).mpr hp.2, hp.1⟩⟩
  have ht : T = {p | p.2 ∈ Ioo v (v + δ) ∧ uIn ≤ p.1 ∧ p.1 ≤ E p.2} := by
    ext p
    exact ⟨fun hp => ⟨hp.2, (hmem p ⟨hlo.le.trans hp.2.1.le, hp.2.2.le⟩).mp hp.1⟩,
      fun hp => ⟨(hmem p ⟨hlo.le.trans hp.1.1.le, hp.1.2.le⟩).mpr hp.2, hp.1⟩⟩
  have hSc := (closure_sweptInterval hE hlo
    (fun w hw => (hcurve w ⟨hw.1, hw.2.trans hhi.le⟩).1)).1
  have hTc := (closure_sweptInterval hE hhi
    (fun w hw => (hcurve w ⟨hlo.le.trans hw.1, hw.2⟩).1)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst (hE.comp continuous_snd)))
  · rw [hs, ht, hSc, hTc, hD]
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro (⟨⟨h₁, h₂⟩, h⟩ | ⟨⟨h₁, h₂⟩, h⟩)
      · exact ⟨⟨h₁, h₂.trans hhi.le⟩, h⟩
      · exact ⟨⟨hlo.le.trans h₁, h₂⟩, h⟩
    · rintro ⟨⟨h₁, h₂⟩, h⟩
      rcases le_total p.2 v with hp | hp
      · exact Or.inl ⟨⟨h₁, hp⟩, h⟩
      · exact Or.inr ⟨⟨hp, h₂⟩, h⟩
  · rw [hs, ht, hSc, hTc]
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨_, h₁⟩, hp⟩, ⟨⟨h₂, _⟩, _⟩⟩
      have heq := le_antisymm h₁ h₂
      exact ⟨heq ▸ hp, heq⟩
    · rintro ⟨hp, hq⟩
      have h : uIn ≤ p.1 ∧ p.1 ≤ E p.2 := by simpa only [hq] using hp
      exact ⟨⟨⟨hq ▸ hlo.le, hq.le⟩, h⟩, ⟨⟨hq.ge, hq ▸ hhi.le⟩, h⟩⟩
  · have hsubset :
        {p : ℝ × ℝ | p.2 ∈ Ioo (v - δ) (v + δ) ∧ uIn < p.1 ∧ p.1 < E p.2} ⊆ D := by
      rw [hD]
      exact fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩
    have hopen : IsOpen
        {p : ℝ × ℝ | p.2 ∈ Ioo (v - δ) (v + δ) ∧ uIn < p.1 ∧ p.1 < E p.2} :=
      (isOpen_Ioo.preimage continuous_snd).inter
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst (hE.comp continuous_snd)))
    have hclose := (closure_sweptInterval hE (hlo.trans hhi)
      (fun w hw => (hcurve w hw).1)).2
    rw [← hD] at hclose
    exact hclose.trans (closure_mono (interior_maximal hsubset hopen))
  · intro A hA p hp
    change A = S ∨ A = T at hA
    rcases hA with hA | hA
    · rw [hA, hs] at hp ⊢
      have hpU := hp.2
      rw [uIcc_comm, uIcc_of_le hpU.2]
      exact fun s hsp => ⟨hp.1, hpU.1.trans hsp.1, hsp.2⟩
    · rw [hA, ht] at hp ⊢
      have hpU := hp.2
      rw [uIcc_comm, uIcc_of_le hpU.2]
      exact fun s hsp => ⟨hp.1, hpU.1.trans hsp.1, hsp.2⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, curve term).
The endpoint of the swept seam is the unique common point of the
Region I and first-strip seam segments. It lies strictly between the
initial cone and the centre corner. -/
theorem seamC3S1_firstStripCurveCrossing {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (htop : uEps ε < epsilonSeam c Λ ε) (hIn : uIn ≤ uEps ε) :
    let v := uEps ε
    let star := inverseEpsilonCurve c Λ ε v
    star ∈ Ioo uIn v ∧
      regionIEps uIn v c Λ ε ∩ (Prod.snd ⁻¹' {v}) = Icc star v ×ˢ {v} ∧
      firstStrip c Λ uIn ε ∩ (Prod.snd ⁻¹' {v}) = Icc uIn star ×ˢ {v} ∧
      (star, v) ∈ curveEps uIn v c Λ ε := by
  intro v star
  have hv : v < 0 := uEps_neg hε
  obtain ⟨hstar, hcross⟩ := rr64bW_inverseCurve hΛ hc hv
  have hmono := rr64bW_curveStrictMono hΛ hc
  have hlo : uIn < star := by
    by_contra! hle
    have h := hmono.monotoneOn hstar.le (hIn.trans hv.le) hle
    rw [hcross] at h
    exact hlow.not_ge h
  have hhi : star < v := by
    by_contra! hle
    have h := hmono.monotoneOn hv.le hstar.le hle
    rw [hcross] at h
    exact htop.not_ge h
  refine ⟨⟨hlo, hhi⟩, ?_, ?_, ⟨hlo.le, hhi.le, hcross.symm⟩⟩
  · ext ⟨u, w⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨_, hu, _, hcurve⟩, rfl⟩
      refine ⟨⟨?_, hu⟩, rfl⟩
      by_contra! hlt
      have h := hmono (hu.trans hv.le) hstar.le hlt
      rw [hcross] at h
      exact h.not_ge hcurve
    · rintro ⟨⟨hs, hu⟩, rfl⟩
      have h := hmono.monotoneOn hstar.le (hu.trans hv.le) hs
      rw [hcross] at h
      exact ⟨⟨hlo.le.trans hs, hu, hu, h⟩, rfl⟩
  · ext ⟨u, w⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hu, hu', hcurve, _⟩, _⟩, rfl⟩
      refine ⟨⟨hu, ?_⟩, rfl⟩
      by_contra! hlt
      have h := hmono hstar.le (hu'.trans hv.le) hlt
      rw [hcross] at h
      exact h.not_ge hcurve
    · rintro ⟨⟨hu, hs⟩, rfl⟩
      have h := hmono.monotoneOn (hs.trans hstar.le) hstar.le hs
      rw [hcross] at h
      exact ⟨⟨⟨hu, hs.trans hhi.le, h, hv.le⟩, htop.le⟩, rfl⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, admissible cutoff).
For a fixed admissible incoming cone, every sufficiently small positive
epsilon places the seam strictly between the two outgoing strip ends.
The cutoff depends only on the fixed source parameters and cone. -/
theorem seamC3S1_firstStripCrossingCutoff {c Λ uIn : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0) ^ (-(1 / (c ^ 2 + 1)))) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      cEps c ε ≠ 0 ∧ uIn < uEps ε ∧
      vCurveEps c Λ ε uIn < uEps ε ∧ uEps ε < epsilonSeam c Λ ε := by
  obtain ⟨σ, hσ, horder⟩ := exists_smallEps_orderCutoff hΛ hc hCut
  have hcurve : ContinuousAt (fun ε : ℝ => vCurveEps c Λ ε uIn) 0 := by
    have hc2 := pow_ne_zero 2 hc
    have hce : ContinuousAt (fun ε : ℝ => cEps c ε) 0 := by unfold cEps; fun_prop
    have hce0 : (cEps c 0) ^ 2 ≠ 0 := by simpa [cEps] using hc2
    have hpow := hce.pow 2
    have hz : ContinuousAt (zEps c) 0 :=
      continuousAt_const.sub (continuousAt_const.div
        (continuousAt_const.mul hpow) (mul_ne_zero (by norm_num) hce0))
    have hLambdaExp : ContinuousAt (fun ε : ℝ => 1 / (cEps c ε) ^ 2) 0 :=
      continuousAt_const.div hpow hce0
    have huExp : ContinuousAt (fun ε : ℝ => 1 + alphaEps c ε / (cEps c ε) ^ 2) 0 :=
      continuousAt_const.add ((hpow.mul (hpow.add continuousAt_const)).div hpow hce0)
    unfold vCurveEps
    exact (((continuousAt_const.rpow hz (Or.inl (by norm_num))).neg).mul
      (continuousAt_const.rpow hLambdaExp (Or.inl (abs_pos.mpr hΛ.ne).ne'))).mul
      (continuousAt_const.rpow huExp (Or.inl (abs_pos.mpr hIn.ne).ne'))
  have hcurve0 : vCurveEps c Λ 0 uIn < 0 :=
    vCurveEps_neg c Λ 0 uIn hΛ (by simpa [cEps] using hc) hIn
  have hu : Tendsto uEps (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    bn01_tendsto_zero.mono_right nhdsWithin_le_nhds
  have hgap := hu.sub (hcurve.tendsto.mono_left nhdsWithin_le_nhds)
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), uIn < uEps ε ∧ vCurveEps c Λ ε uIn < uEps ε := by
    filter_upwards [hu.eventually (Ioi_mem_nhds hIn),
      hgap.eventually (Ioi_mem_nhds (sub_pos.mpr hcurve0))] with ε hε hgapε
    exact ⟨hε, sub_pos.mp hgapε⟩
  obtain ⟨d, hd, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  refine ⟨min d σ, lt_min hd hσ, ?_⟩
  intro ε hε
  obtain ⟨hau, hal⟩ := hbound ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hce, hsmall⟩ := horder ε hε.1 (hε.2.trans_le (min_le_right _ _))
  exact ⟨hce, hau, hal, vCurveEps_gt_u_onInterval hΛ hce hIn
    (uEps_neg hε.1) hsmall _ ⟨hau.le, le_rfl⟩⟩

end CriticalCollapse.NonColl
