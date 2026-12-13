module

public import CriticalCollapse.Proofs.NonColl.SeamLocalRadius

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter Elem NCData Rrx294 RrChainC
open scoped Topology

private theorem seamC3S1_compactRadiusBand
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {uIn star v : ℝ}
    (hI : uIn ≤ star) (hv : star < v)
    (hSub : Icc uIn star ×ˢ {v} ⊆ D) (hR : ContinuousOn r D)
    (hPos : ∀ p ∈ Icc uIn star ×ˢ {v}, 0 < r p) :
    ∃ s m r₀ : ℝ, 0 < s ∧ star < m ∧ m < v ∧ 0 < r₀ ∧
      ∀ p ∈ D ∩ (Icc uIn m ×ˢ Icc (v-s) (v+s)), r₀ ≤ r p := by
  let E := Icc uIn star ×ˢ ({v} : Set ℝ)
  have hE : IsCompact E := isCompact_Icc.prod isCompact_singleton
  have hEne : E.Nonempty := ⟨(star,v),⟨⟨hI,le_rfl⟩,rfl⟩⟩
  obtain ⟨q,hq,hqMin⟩ := hE.exists_isMinOn hEne (hR.mono hSub)
  let r₀ := r q / 2
  have hr₀ : 0 < r₀ := half_pos (hPos q hq)
  obtain ⟨O,hO,hEq⟩ := continuousOn_iff'.mp hR (Ioi r₀) isOpen_Ioi
  have hEO : E ⊆ O := by
    intro p hp
    have hlt : r₀ < r p := (half_lt_self (hPos q hq)).trans_le (hqMin hp)
    have hmem : p ∈ r ⁻¹' Ioi r₀ ∩ D := ⟨hlt,hSub hp⟩
    rw [hEq] at hmem
    exact hmem.1
  obtain ⟨d,hd,hdO⟩ := hE.exists_cthickening_subset_open hO hEO
  let s := min d (v-star)/2
  have hs : 0 < s := half_pos (lt_min hd (sub_pos.mpr hv))
  have hsd : s ≤ d := (half_le_self (le_of_lt (lt_min hd (sub_pos.mpr hv)))).trans (min_le_left _ _)
  refine ⟨s,star+s,r₀,hs,by linarith,?_,hr₀,?_⟩
  · dsimp [s]
    linarith [min_le_right d (v-star)]
  intro p hp
  let y := (min p.1 star,v)
  have hy : y ∈ E := ⟨⟨le_min hp.2.1.1 hI,min_le_right _ _⟩,rfl⟩
  have hdist : dist p y ≤ s := by
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    constructor
    · change |p.1-min p.1 star| ≤ s
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases le_total p.1 star with h | h
      · rw [min_eq_left h,sub_self]
        exact hs.le
      · rw [min_eq_right h]
        exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hp.2.1.2)
    · change |p.2-v| ≤ s
      exact abs_le.mpr ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
  have hpO := hdO (Metric.mem_cthickening_of_dist_le p y d E hy (hdist.trans hsd))
  have hp' : p ∈ r ⁻¹' Ioi r₀ ∩ D := hEq.symm ▸ ⟨hpO,hp.1⟩
  exact (show r₀ < r p from hp'.1).le

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). The classical first-strip
solution has equal within-domain jets on the two closed sides of the
seam. Positivity on the seam itself yields the compact positive-radius
neighbourhood. The open sides approach every seam point, including the
initial cone and moving matching-curve endpoint, and their jets converge
to the whole-strip jets there. -/
theorem seamC3S1_prescribedClosedSideJets
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0)^(-(1 / (c^2+1)))) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    let v := uEps ε
    let G := regionIEps uIn v c Λ ε
    let B := firstStrip c Λ uIn ε
    let S := B ∩ Prod.snd ⁻¹' Iio v
    let T := B ∩ Prod.snd ⁻¹' Ioi v
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    IsDoubleNullSolution 3 Λ G Ω r φ →
    (∀ p ∈ B ∩ Prod.snd ⁻¹' {v}, 0 < r p) →
    IsDoubleNullSolution 3 Λ S Ω r φ →
    IsDoubleNullSolution 3 Λ T Ω r φ →
    IsDoubleNullSolution 3 Λ B Ω r φ ∧ ∃ δ > 0,
      let P := B ∩ Prod.snd ⁻¹' Icc (v-δ) v
      let Q := B ∩ Prod.snd ⁻¹' Icc v (v+δ)
      let L := fun p => Real.log (Ω p)
      UniqueDiffOn ℝ P ∧ UniqueDiffOn ℝ Q ∧
      ∀ p ∈ B ∩ Prod.snd ⁻¹' {v},
        (∀ i j, i+j ≤ 3 →
          ((partialU P)^[i] ((partialV P)^[j] φ)) p =
            ((partialU Q)^[i] ((partialV Q)^[j] φ)) p ∧
          ((partialU P)^[i] ((partialV P)^[j] L)) p =
            ((partialU Q)^[i] ((partialV Q)^[j] L)) p) ∧
        (∀ i j, i+j ≤ 4 →
          ((partialU P)^[i] ((partialV P)^[j] r)) p =
            ((partialU Q)^[i] ((partialV Q)^[j] r)) p) ∧
        ∀ A : Set (ℝ × ℝ), (A = S ∨ A = T) → NeBot (𝓝[A] p) ∧
          (∀ i j, i+j ≤ 3 →
            Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
              (𝓝 (((partialU B)^[i] ((partialV B)^[j] φ)) p)) ∧
            Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
              (𝓝 (((partialU B)^[i] ((partialV B)^[j] L)) p))) ∧
          (∀ i j, i+j ≤ 4 →
            Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
              (𝓝 (((partialU B)^[i] ((partialV B)^[j] r)) p))) := by
  obtain ⟨e₁,he₁,hStrip⟩ := seamC3S1_prescribedWholeStripWithLocalRadius hΛ hc hIn hCut
  obtain ⟨e₂,he₂,hCross⟩ := seamC3S1_firstStripCrossingCutoff hΛ hc hIn hCut
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro ε hε v G B S T Ω r φ hCommon hRegion hr hS hT
  obtain ⟨hce,hiv,hlo,hhi⟩ :=
    hCross ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hStar,_,hSeam,_⟩ := seamC3S1_firstStripCurveCrossing hΛ hce hε.1 hlo hhi hiv.le
  have hSourceRadius : ∃ s m r₀ : ℝ,
      0 < s ∧ inverseEpsilonCurve c Λ ε v < m ∧ m < v ∧ 0 < r₀ ∧
      ∀ p ∈ (G ∪ B) ∩ (Icc uIn m ×ˢ Icc (v-s) (v+s)), r₀ ≤ r p := by
    refine seamC3S1_compactRadiusBand hStar.1.le hStar.2 ?_ hCommon.2.2.2.1.continuousOn ?_
    · rw [← hSeam]
      exact inter_subset_left.trans subset_union_right
    · rw [← hSeam]
      exact hr
  obtain ⟨hB,_,_,_⟩ :=
    hStrip ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩ hCommon hRegion hSourceRadius hS hT
  let δ := min (v-vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε-v)/2
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)) two_pos
  have hδlo : vCurveEps c Λ ε uIn < v-δ := by
    dsimp only [δ]
    linarith [min_le_left (v-vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε-v)]
  have hδhi : v+δ < epsilonSeam c Λ ε := by
    dsimp only [δ]
    linarith [min_le_right (v-vCurveEps c Λ ε uIn) (epsilonSeam c Λ ε-v)]
  have hleft : v-δ < v := by linarith
  have hright : v < v+δ := by linarith
  let P := B ∩ Prod.snd ⁻¹' Icc (v-δ) v
  let Q := B ∩ Prod.snd ⁻¹' Icc v (v+δ)
  have sideCalculus {l h : ℝ} (hl : v-δ ≤ l) (hh : h ≤ v+δ) (hlh : l < h) :=
    seamC3S1_firstStripBandCalculus hΛ hce hε.1 hiv.le hδlo hδhi
      (Icc_subset_Icc hl hh) (uniqueDiffOn_Icc hlh)
      (by rw [interior_Icc,closure_Ioo hlh.ne])
  obtain ⟨hP,hPc⟩ := sideCalculus le_rfl hright.le hleft
  obtain ⟨hQ,hQc⟩ := sideCalculus hleft.le le_rfl hright
  let L := fun p => Real.log (Ω p)
  have hL : ContDiffOn ℝ 3 L B := hB.2.2.1.log (fun p hp => (hB.2.2.2.2.2.1 p hp).ne')
  refine ⟨hB,δ,hδ,hP,hQ,?_⟩
  intro p hp
  have hv : p.2 = v := hp.2
  have hpP : p ∈ P := ⟨hp.1,⟨hv.symm ▸ hleft.le,hv.le⟩⟩
  have hpQ : p ∈ Q := ⟨hp.1,⟨hv.ge,hv.symm ▸ hright.le⟩⟩
  have hMatch {f : ℝ × ℝ → ℝ} {k : ℕ} (hreg : ContDiffOn ℝ k f B)
      (i j : ℕ) (hij : i+j ≤ k) :
      ((partialU P)^[i] ((partialV P)^[j] f)) p =
        ((partialU Q)^[i] ((partialV Q)^[j] f)) p := by
    have hreg' : ContDiffOn ℝ (i+j : ℕ) f B := hreg.of_le (by exact_mod_cast hij)
    exact (mainNoncollapsing_mixedJetRestrict inter_subset_left hP hB.2.1 i j hreg' hpP).trans
      (mainNoncollapsing_mixedJetRestrict inter_subset_left hQ hB.2.1 i j hreg' hpQ).symm
  refine ⟨fun i j hij => ⟨hMatch hB.2.2.2.2.1 i j hij,hMatch hL i j hij⟩,
    fun i j hij => hMatch hB.2.2.2.1 i j hij,?_⟩
  intro A hA
  have hInteriorS : interior P ⊆ S := by
    intro q hq
    have hqB : q ∈ P := interior_subset hq
    have hImage : q.2 ∈ interior (Iic v) := by
      apply interior_maximal _ (isOpenMap_snd _ isOpen_interior) (mem_image_of_mem _ hq)
      rintro _ ⟨x,hx,rfl⟩
      exact (show x ∈ P from interior_subset hx).2.2
    rw [interior_Iic] at hImage
    exact ⟨hqB.1,hImage⟩
  have hInteriorT : interior Q ⊆ T := by
    intro q hq
    have hqB : q ∈ Q := interior_subset hq
    have hImage : q.2 ∈ interior (Ici v) := by
      apply interior_maximal _ (isOpenMap_snd _ isOpen_interior) (mem_image_of_mem _ hq)
      rintro _ ⟨x,hx,rfl⟩
      exact (show x ∈ Q from interior_subset hx).2.1
    rw [interior_Ici] at hImage
    exact ⟨hqB.1,hImage⟩
  have hSub : A ⊆ B := by rcases hA with rfl | rfl <;> exact inter_subset_left
  have hUnique : UniqueDiffOn ℝ A := by
    rcases hA with rfl | rfl
    · exact hS.2.1
    · exact hT.2.1
  have hAccum : p ∈ closure A := by
    rcases hA with rfl | rfl
    · exact closure_mono hInteriorS (hPc hpP)
    · exact closure_mono hInteriorT (hQc hpQ)
  have hLim {f : ℝ × ℝ → ℝ} {k : ℕ} (hreg : ContDiffOn ℝ k f B)
      (i j : ℕ) (hij : i+j ≤ k) :
      Tendsto ((partialU A)^[i] ((partialV A)^[j] f)) (𝓝[A] p)
        (𝓝 (((partialU B)^[i] ((partialV B)^[j] f)) p)) := by
    have hreg' : ContDiffOn ℝ (i+j : ℕ) f B := hreg.of_le (by exact_mod_cast hij)
    have hDeriv : ContDiffOn ℝ 0 ((partialU B)^[i] ((partialV B)^[j] f)) B := by
      apply Loc4.contDiffOn_iterate_dirD (e := (1,0)) hB.2.1 i 0
      simpa only [zero_add] using Calc.contDiffOn_iterate_partialV hB.2.1 j i hreg'
    have hCont := hDeriv.continuousOn
    exact ((hCont p hp.1).mono_left (nhdsWithin_mono _ hSub)).congr' <|
      (eventually_nhdsWithin_iff.mpr (.of_forall fun q hq =>
        (mainNoncollapsing_mixedJetRestrict hSub hUnique hB.2.1 i j hreg' hq).symm))
  exact ⟨mem_closure_iff_nhdsWithin_neBot.mp hAccum,
    fun i j hij => ⟨hLim hB.2.2.2.2.1 i j hij,hLim hL i j hij⟩,
    fun i j hij => hLim hB.2.2.2.1 i j hij⟩

end CriticalCollapse.NonColl
