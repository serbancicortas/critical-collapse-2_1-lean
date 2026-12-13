module

public import CriticalCollapse.Proofs.BnChainB.FixedFirstStripChart
public import CriticalCollapse.Proofs.BnChainB.CommonFirstStripTransition

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 Elem NCData RrChainB RrChainC Rrx294 DoubleNull BnChainA

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, L.147–151).
For the fixed source background, the corrected integral coordinate and
the common BNC chart are related on both closed first-strip sides.
The negative physical band and the compact power-exponent set are
derived from the moving interfaces and the compact parameter set. -/
theorem bncdCH_actual_first_strip_transition
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn V0 : ℝ}, uIn < 0 → |uIn| ≤ U → 0 < V0 →
    ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
    ∀ {vStar : ℝ}, vStar < 0 → ∀ {E : Set ℝ}, IsCompact E → E ⊆ Ioc (0 : ℝ) (1/16) →
    (∀ ε ∈ E, ε < eps1 uIn) →
    let c := b0c n
    let l := fun ε => firstStripPowerV c ε (uEps ε)
    let b := fun ε => firstStripPowerV c ε (epsilonSeam c Λ ε)
    let Hhat := fun ε V => ε*(2-ε)*Real.log
      (2*partialV (b0D uIn) (fun p => r (toUV n p)) (uEps ε,outgoingPowerInverse (firstStripIndex c ε) V))
    let H := fun ε V => if l ε < V then Hhat ε V else Hhat ε (l ε)
    let F := fun ε => renormalizedV (H ε) (b ε)
    let χ := bnc01CommonCoordinate n vStar ∘ b0Vchart n
    ∃ B > uIn, B < 0 ∧ ∃ C ≥ 1, ∃ L > 0,
      ∀ ε ∈ E, ∀ a b : ℝ, a < b →
        (a = uIn ∧ b = uEps ε) ∨ (a = uEps ε ∧ b = epsilonSeam c Λ ε) →
        let P := Icc (firstStripPowerV c ε a) (firstStripPowerV c ε b)
        let I := Icc (χ a) (χ b)
        let S := Icc (F ε (firstStripPowerV c ε a)) (F ε (firstStripPowerV c ε b))
        let χi := invFunOn χ (Icc uIn B)
        let x := F ε ∘ ((fun v : ℝ => -(-v)^(1-(cEps c ε)^2)) ∘ χi)
        let xi := (χ ∘ outgoingPowerInverse (firstStripIndex c ε)) ∘ invFunOn (F ε) P
        (∀ v ∈ Icc a b, χ v ∈ I ∧ x (χ v) = F ε (firstStripPowerV c ε v)) ∧
        IsIncrDiffeoOn 4 x xi I S ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          (∀ ξ ∈ I, |iteratedDerivWithin j x I ξ| ≤ C) ∧
          (∀ W ∈ S, |iteratedDerivWithin j xi S W| ≤ C)) ∧
        (∀ ξ ∈ I, C⁻¹ ≤ derivWithin x I ξ) ∧
        ContDiffOn ℝ 3 (fun ξ => Real.log (derivWithin x I ξ)) I ∧
        ∀ j : ℕ, j ≤ 3 → ∀ ξ ∈ I,
          |iteratedDerivWithin j (fun z => Real.log (derivWithin x I z)) I ξ| ≤ L := by
  obtain ⟨U,hU,source⟩ := bncdCH_first_strip_on_fixed_background hn hΛ
  refine ⟨min U (1/2),lt_min hU (by norm_num),?_⟩
  intro uIn V0 hu huU hV0 Ω2 r φ hSol vStar hStar E hE he hCut c l b Hhat H F χ
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hIn ε (hε : ε ∈ E) : uIn < uEps ε := by
    have h₁ := huU.trans (min_le_right U (1/2))
    rw [abs_of_neg hu] at h₁
    exact ((bn01_between_iff hu (by linarith) (he hε).1).2 (hCut ε hε)).1
  let s := epsilonSeam c Λ
  let q := fun ε => 1-(cEps c ε)^2
  have hq ε (hε : ε ∈ E) : 0 < q ε :=
    sub_pos.mpr ((rrP_parameterShifts hc0 hc1 (he hε).1.le (he hε).2).2.2.2.2.1.trans_lt hc1)
  have hce ε (hε : ε ∈ E) : cEps c ε ≠ 0 :=
    sq_pos_iff.mp (by linarith only
      [(rrP_parameterShifts hc0 hc1 (he hε).1.le (he hε).2).2.2.2.1])
  have hNeg ε (hε : ε ∈ E) : s ε < 0 :=
    vCurveEps_neg c Λ ε _ hΛ (hce ε hε) (uEps_neg (he hε).1)
  have huc : ContinuousOn uEps E := bn01_continuousOn.mono (fun _ ht => (he ht).1)
  have hsq : Continuous (fun ε => (cEps c ε)^2) := by unfold cEps; fun_prop
  have hsc : ContinuousOn s E := by
    have hSqNe ε (hε : ε ∈ E) := pow_ne_zero 2 (hce ε hε)
    have hi : ContinuousOn (fun ε => 1/(cEps c ε)^2) E :=
      continuousOn_const.div hsq.continuousOn hSqNe
    have hz : ContinuousOn (fun ε => zEps c ε) E :=
      continuousOn_const.sub (continuousOn_const.div
        (continuousOn_const.mul hsq.continuousOn)
        (fun ε hε => mul_ne_zero (by norm_num) (hSqNe ε hε)))
    have hcoeff : ContinuousOn (curveCoeffEps c Λ) E :=
      (continuousOn_const.rpow hz (fun _ _ => Or.inl (by norm_num))).mul
        (continuousOn_const.rpow hi (fun _ _ => Or.inl (abs_ne_zero.mpr hΛ.ne)))
    have hp := huc.abs.rpow (hsq.continuousOn.add (continuousOn_const (c := (2:ℝ))))
      (fun ε hε => Or.inl (abs_ne_zero.mpr (uEps_neg (he hε).1).ne))
    exact (hcoeff.mul hp).neg.congr
      (fun ε hε => RrChainA.rrP_curveFormula (hce ε hε) (uEps ε))
  let T := (s '' E ∪ uEps '' E) ∪ {uIn/2}
  have hT : IsCompact T :=
    ((hE.image_of_continuousOn hsc).union (hE.image_of_continuousOn huc)).union isCompact_singleton
  have hTneg : T ⊆ Iio (0 : ℝ) := by
    rintro v ((⟨ε,hε,rfl⟩ | ⟨ε,hε,rfl⟩) | hv)
    · exact hNeg ε hε
    · exact uEps_neg (he hε).1
    · rcases mem_singleton_iff.mp hv with rfl
      change uIn / 2 < 0
      linarith only [hu]
  obtain ⟨B,hB,hMax⟩ := hT.exists_isGreatest ⟨uIn/2,Or.inr (mem_singleton _)⟩
  have huB : uIn < B := (show uIn < uIn/2 by linarith).trans_le
    (hMax (Or.inr (mem_singleton _)))
  have hqC : Continuous q := continuous_const.sub hsq
  have hqCompact : IsCompact (q '' E) := hE.image hqC
  have hqPositive : q '' E ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨ε,hε,rfl⟩
    exact hq ε hε
  have hm (ε : ℝ) (hε : ε ∈ E) : 1/(2*firstStripIndex c ε) = q ε := by
    change 1/(2*(1/(2*q ε))) = q ε
    field_simp [(hq ε hε).ne']
  have hpAll (ε : ℝ) (hε : ε ∈ E) (v : ℝ) (hv : v < 0) :
      firstStripPowerV c ε v = -(-v)^q ε := by
    change -|v|^(1/(2*firstStripIndex c ε)) = -(-v)^q ε
    rw [abs_of_neg hv,hm ε hε]
  have hiAll (ε : ℝ) (hε : ε ∈ E) : outgoingPowerInverse (firstStripIndex c ε) =
      fun V : ℝ => -(-V)^(q ε)⁻¹ := by
    funext V
    have hh : 2*firstStripIndex c ε = (q ε)⁻¹ := by
      change 2*(1/(2*q ε)) = (q ε)⁻¹
      field_simp [(hq ε hε).ne']
    simp only [outgoingPowerInverse,hh]
  obtain ⟨_,_,K,hK,chart⟩ := source hu (huU.trans (min_le_left _ _)) hV0 Ω2 r φ hSol hE he hCut
  obtain ⟨C,hC,L,hL,transition⟩ := bncdCH_common_to_first_strip_chart (n := n)
    (by omega) hStar huB (hTneg hB) hqCompact hqPositive K hK
  refine ⟨B,huB,hTneg hB,C,hC,L,hL,?_⟩
  intro ε hε a b' hab hSide P I S χi x xi
  have hAb : Icc a b' ⊆ Icc uIn B := by
    intro v hv
    rcases hSide with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hv.1,hv.2.trans (hMax (Or.inl (Or.inr (mem_image_of_mem _ hε))))⟩
    · exact ⟨(hIn ε hε).le.trans hv.1,hv.2.trans (hMax (Or.inl (Or.inl (mem_image_of_mem _ hε))))⟩
  have aNeg := (hAb (show a ∈ Icc a b' from ⟨le_rfl,hab.le⟩)).2.trans_lt (hTneg hB)
  have bNeg := (hAb (show b' ∈ Icc a b' from ⟨hab.le,le_rfl⟩)).2.trans_lt (hTneg hB)
  have hPowSide :
      (firstStripPowerV c ε a = firstStripPowerV c ε uIn ∧ firstStripPowerV c ε b' = l ε) ∨
      (firstStripPowerV c ε a = l ε ∧ firstStripPowerV c ε b' = b ε) := by
    rcases hSide with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  obtain ⟨hF,fJet,fLow,_,_,_⟩ := chart ε hε _ _ hPowSide
  rw [hpAll ε hε a aNeg,hpAll ε hε b' bNeg] at hF fJet fLow
  have htrans := transition (q ε) (mem_image_of_mem _ hε) a b' hab hAb
    (F ε) _ _ hF fJet fLow
  have hχ : StrictMonoOn χ (Icc uIn B) := by
    intro v hv w hw hlt
    exact (bnc01_common_smooth (by omega : 1 ≤ n) hStar).2.1
      ((b0Vchart_lt_iff (by omega : 1 ≤ n) (hv.2.trans_lt (hTneg hB))
        (hw.2.trans_lt (hTneg hB))).2 hlt)
  refine ⟨?_,?_⟩
  · intro v hv
    have hLeft := hχ.injOn.leftInvOn_invFunOn (hAb hv)
    refine ⟨⟨hχ.monotoneOn (hAb ⟨le_rfl,hab.le⟩) (hAb hv) hv.1,
      hχ.monotoneOn (hAb hv) (hAb ⟨hab.le,le_rfl⟩) hv.2⟩,?_⟩
    change F ε (-(-(χi (χ v)))^q ε) = F ε (firstStripPowerV c ε v)
    rw [show χi (χ v) = v from hLeft,hpAll ε hε v ((hAb hv).2.trans_lt (hTneg hB))]
  · simpa only [x,xi,χi,P,I,S,hiAll ε hε,hpAll ε hε a aNeg,hpAll ε hε b' bNeg] using htrans

end CriticalCollapse.BnChainB
