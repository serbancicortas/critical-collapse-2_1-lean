module

public import CriticalCollapse.Proofs.NonColl.SeamIncomingCrossing

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter NCData Elem Rrx294 RrChainC DoubleNull
open scoped Topology

private theorem matchingCurveSlope {c Λ ε u : ℝ} (hΛ : Λ < 0)
    (hc : cEps c ε ≠ 0) (hu : u < 0) :
    ∃ a, HasDerivAt (vCurveEps c Λ ε) a u ∧ a ≠ 0 := by
  let C := vCurveEps c Λ ε
  change ∃ a, HasDerivAt C a u ∧ a ≠ 0
  rw [show C = fun x => -(curveCoeffEps c Λ ε * |x| ^ ((cEps c ε)^2 + 2)) from
    funext (RrChainA.rrP_curveFormula hc)]
  let p : ℝ := (cEps c ε)^2 + 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hcoeff : 0 < curveCoeffEps c Λ ε := by
    have hneg := vCurveEps_neg c Λ ε u hΛ hc hu
    rw [RrChainA.rrP_curveFormula hc] at hneg
    exact pos_of_mul_pos_left (neg_lt_zero.mp hneg) (Real.rpow_nonneg (abs_nonneg u) _)
  have hpow := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (abs_ne_zero.mpr hu.ne))).comp u
    (hasDerivAt_abs_neg hu)
  have hd := (hpow.const_mul (curveCoeffEps c Λ ε)).neg
  refine ⟨_, hd, ?_⟩
  exact neg_ne_zero.mpr (mul_ne_zero hcoeff.ne'
    (mul_ne_zero (mul_ne_zero hp.ne' (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _).ne')
    (neg_ne_zero.mpr one_ne_zero)))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, outgoing curve terms).
A first-strip side and a Region I patch of the same common solution have
identical cubic outgoing values on the negative matching curve. -/
theorem seamC3S1_outgoingJetsOnMatchingCurve
    {c Λ uIn ε t : ℝ} {T D : Set (ℝ × ℝ)} {W K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hcurveT : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K T)
    (hTD : T ⊆ D) (hTc : T ⊆ closure (interior T))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ T Ω r φ) (hr : ∀ q ∈ D, 0 < r q)
    (hW : IsOpen W) (ht : t < 0) (htW : t ∈ W)
    (htK : inverseEpsilonCurve c Λ ε t ∈ K) :
    let E := inverseEpsilonCurve c Λ ε
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' W
    let L := fun q => Real.log (Ω q)
    S ⊆ D → S ⊆ closure (interior S) → IsDoubleNullSolution 3 Λ S Ω r φ →
    ∀ f ∈ ({φ,L} : Set ((ℝ × ℝ) → ℝ)),
      (partialV S)^[3] f (E t,t) = (partialV T)^[3] f (E t,t) := by
  intro E S L hSD hSc hsol f hf
  let C := vCurveEps c Λ ε
  have hv := uEps_neg hε
  have hC : Continuous C := by
    rw [show C = fun u => -(curveCoeffEps c Λ ε * |u| ^ ((cEps c ε)^2 + 2)) from
      funext (RrChainA.rrP_curveFormula hc)]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  let J := K ∩ C ⁻¹' W
  have hJ : IsOpen J := hK.inter (hW.preimage hC)
  have hEt : C (E t) = t := (rr64bW_inverseCurve hΛ hc ht).2
  have htJ : E t ∈ J := ⟨htK, by change C (E t) ∈ W; exact hEt.symm ▸ htW⟩
  have hmapS : MapsTo (fun u => (u,C u)) J S := by
    intro u hu
    have huK := hKr hu.1
    have hu₀ := huK.2.trans hv
    have hCu := vCurveEps_neg c Λ ε u hΛ hc hu₀
    have htop := (rr64bW_curveStrictMono hΛ hc) hu₀.le hv.le huK.2
    exact ⟨⟨⟨huK.1.le,huK.2.le,le_rfl,hCu.le⟩,htop.le⟩,hu.2⟩
  obtain ⟨a, ha, ha₀⟩ := matchingCurveSlope hΛ hc ((hKr htK).2.trans hv)
  have hMatch := (seamC3S1_scalarLapseCurveTerms htJ (hJ.uniqueDiffWithinAt htJ)
    hcommon hsol hI hSD hTD hSc hTc hr ha.hasDerivWithinAt hmapS
    (fun _ hu => hcurveT hu.1) f hf).2 ha₀
  rw [show vCurveEps c Λ ε (E t) = t from hEt] at hMatch
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, Function.id_def] using hMatch

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, outgoing curve terms).
The first-strip scalar and log-lapse cubic outgoing data at the moving
matching point converge to the corresponding Region I values. The
explicit curve has nonzero slope at strictly negative incoming coordinate. -/
theorem seamC3S1_matchingCurveOutgoingSeed
    {c Λ uIn ε : ℝ} {T D : Set (ℝ × ℝ)} {W K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKp : inverseEpsilonCurve c Λ ε (uEps ε) ∈ K)
    (hcurveT : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K T)
    (hTD : T ⊆ D) (hTc : T ⊆ closure (interior T))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ T Ω r φ) (hr : ∀ q ∈ D, 0 < r q) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' W
    let L := fun q => Real.log (Ω q)
    IsOpen W → S ⊆ D → S ⊆ closure (interior S) → IsDoubleNullSolution 3 Λ S Ω r φ →
    ∀ f ∈ ({φ,L} : Set (ℝ × ℝ → ℝ)),
      Tendsto (fun t => (partialV S)^[3] f (E t,t)) (𝓝[W] v)
        (𝓝 ((partialV T)^[3] f p)) := by
  intro v E p S L hW hSD hSc hsol f hf
  have hv : v < 0 := uEps_neg hε
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  have hEnear : Tendsto E (𝓝[W] v) (𝓝 (E v)) :=
    hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hseed : ∀ᶠ t in 𝓝[W] v, t < 0 ∧ t ∈ W ∧ E t ∈ K := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv), self_mem_nhdsWithin,
      hEnear.eventually (hK.mem_nhds hKp)] with t ht hw hk
    exact ⟨ht,hw,hk⟩
  have hp : p ∈ T := by
    have h := hcurveT hKp
    change (E v, vCurveEps c Λ ε (inverseEpsilonCurve c Λ ε v)) ∈ T at h
    rw [(rr64bW_inverseCurve hΛ hc hv).2] at h
    exact h
  have hTend : Tendsto (fun t => (E t,t)) (𝓝[W] v) (𝓝[T] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hE.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hseed] with t ht
    have h := hcurveT ht.2.2
    change (E t, vCurveEps c Λ ε (inverseEpsilonCurve c Λ ε t)) ∈ T at h
    rw [(rr64bW_inverseCurve hΛ hc ht.1).2] at h
    exact h
  have hfT : ContDiffOn ℝ 3 f T := by
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact hI.2.2.2.2.1
    · exact hI.2.2.1.log (fun q hq => (hI.2.2.2.2.2.1 q hq).ne')
  have hT3 := Calc.contDiffOn_iterate_partialV hI.2.1 3 0 (by simpa using hfT)
  apply ((hT3.continuousOn p hp).tendsto.comp hTend).congr'
  filter_upwards [hseed] with t ht
  exact (seamC3S1_outgoingJetsOnMatchingCurve hΛ hc hε hK hKr hcurveT hTD hTc
    hcommon hI hr hW ht.1 ht.2.1 ht.2.2 hSD hSc hsol f hf).symm

end CriticalCollapse.NonColl
