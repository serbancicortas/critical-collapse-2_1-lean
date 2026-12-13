module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.BnChainA.PrescribedConeUniqueness
public import CriticalCollapse.Proofs.RrChainC.StripSeamBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BnChainA DoubleNull Elem EpsChainB Geom LocRi191 NCData RrChainB RrChainC Rrx294

/-- Proposition 6.5, Step 5 (L.2732). On the first strip of any realization of the
prescribed lower polygon, RR-64-B1 gives the absolute radius and the leading
terms of both incoming derivatives, with constants fixed before the cone. -/
theorem regionIIEpsilonPart2_lowerStripLeading {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ A > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb)
      (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
      let c := b0c n
      let ce := cEps c ε
      let t := uEps ε
      let s := epsilonSeam c Λ ε
      let Q := kM uIn t s
      uIn < t → t < s → ∀ O R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ Q O R F → HasCenterData Q (phiCenterLog ce) O R F →
      (∀ v ∈ Icc t s, 0 < partialV Q R (t,v)) →
      (∀ v ∈ Icc t s, R (t,v) = rb (toUV n (t,v)) ∧ F (t,v) = (1-ε)*φb (toUV n (t,v))) →
      ∀ p ∈ firstStrip c Λ uIn ε,
        |R p-|p.1|/2| ≤ A*|p.1|^(ce^2+2) ∧
        |partialU Q R p+1/2| ≤ A*|p.1|^2 ∧
        abs (partialU Q F p-ce/|p.1|) ≤ A*|p.1|^(1-alphaC ce) := by
  obtain ⟨U,hU,e,he,he16,_,_,_,_,Cr,hCr,Cu,hCu,_,_,_,_,C,hC,_,_,_,_,run⟩ :=
    rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let A := max Cr (max Cu C)
  refine ⟨U,hU,e,he,he16,A,hCr.trans_le (le_max_left _ _),?_⟩
  intro uIn hu V₀ hV Ωb rb φb hBg hCen ε hε c ce t s Q hut hts O R F hs ha hv htr
  obtain ⟨_,_,_,_,_,_,d,_,_,_,_,hTop,hQ,hSD,hS,_,hSizes,_,_,hPoint,_⟩ :=
    run uIn hu V₀ hV Ωb rb φb hBg hCen ε hε
  have hDom : d.domain = Q := Subset.antisymm d.sub hQ
  have hd := d.solution
  rw [hDom] at hd
  obtain ⟨_,hr,hφ⟩ := bnasm_covered_cone_uniqueness hΛ hut hts hs hd
    (fun p hp off => lt_of_le_of_ne (ha.1 p hp).1
      (Ne.symm fun hz => off ((ha.1 p hp).2.mp hz)))
    (fun p hp off => d.positive p (hQ hp) off)
    (fun p hp => ⟨(ha.1 p hp.1).2.mpr hp.2,(ha.2 p hp.1 hp.2).1,
      (ha.2 p hp.1 hp.2).2.2.2.2.1,(ha.2 p hp.1 hp.2).2.1⟩)
    (fun p hp => by simpa only [hDom] using d.centre p ⟨hQ hp.1,hp.2⟩)
    hv (fun v hv' => by
      have ht' := hTop v ⟨hut.le,le_rfl,hv'⟩
      exact ⟨ht'.1.trans (htr v hv').1.symm,ht'.2.trans (htr v hv').2.symm⟩)
  have hpar := (b0Par_c_sq_mem n hn).1
  have hshift := rrP_parameterShifts hpar.1 hpar.2 hε.1.le (hε.2.le.trans ((min_le_left _ _).trans he16))
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hshift.2.2.2.1)
  have hb : 0 < 1-ce^2 := sub_pos.mpr (hshift.2.2.2.2.1.trans_lt hpar.2)
  have hneg := vCurveEps_neg c Λ ε t hΛ hce (uEps_neg hε.1)
  let S := firstStrip c Λ uIn ε
  let Y := fun q : ℝ × ℝ => (q.1,negativePowerChart (1-ce^2) q.2)
  have hSQ : S ⊆ Q := hSD.trans d.sub
  intro p hp
  have hR := (hSizes p hp).2.2.2.2
  have hP := (hPoint (Y p) (mem_image_of_mem Y hp)).1
  have hGauge := (negativePowerChart_partials hb (fun z (hz : z ∈ S) => hz.2.trans_lt hneg)
    hS.2.1 hp (hS.2.2.2.2.1.differentiableOn (by norm_num) p hp)).1
  change abs (partialU (Y '' S) (d.scalar ∘ (fun q : ℝ × ℝ =>
    (q.1,negativePowerChart (1-ce^2)⁻¹ q.2))) (Y p)-ce/|p.1|) ≤ C*|p.1|^(1-alphaC ce) at hP
  rw [hGauge,Model2.partialU_subset hSD hS.2.1 hp
    (d.solution.2.2.2.2.1.differentiableOn (by norm_num) p (hSD hp)),hDom,
    ← partialU_congr hφ (hSQ hp)] at hP
  change |d.radius p-|p.1|/2| ≤ Cr*|p.1|^(ce^2+2) ∧
    |partialU d.domain d.radius p+1/2| ≤ Cu*|p.1|^2 at hR
  rw [hDom,← hr (hSQ hp),← partialU_congr hr (hSQ hp)] at hR
  exact ⟨hR.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hR.2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
    hP.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩

/-- Proposition 6.5, Step 5 (L.2732). On the seam of any realization of the
prescribed lower polygon, RR-64-B1 gives the absolute radius and the leading
terms of both incoming derivatives, with constants fixed before the cone. -/
theorem regionIIEpsilonPart2_lowerSeamLeading {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ A > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb)
      (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
      let c := b0c n
      let ce := cEps c ε
      let t := uEps ε
      let s := epsilonSeam c Λ ε
      let Q := kM uIn t s
      uIn < t → t < s → ∀ O R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ Q O R F → HasCenterData Q (phiCenterLog ce) O R F →
      (∀ v ∈ Icc t s, 0 < partialV Q R (t,v)) →
      (∀ v ∈ Icc t s, R (t,v) = rb (toUV n (t,v)) ∧ F (t,v) = (1-ε)*φb (toUV n (t,v))) →
      ∀ u ∈ Icc uIn t,
        |R (u,s)-|u|/2| ≤ A*|u|^(ce^2+2) ∧
        |partialU Q R (u,s)+1/2| ≤ A*|u|^2 ∧
        abs (partialU Q F (u,s)-ce/|u|) ≤ A*|u|^(1-alphaC ce) := by
  obtain ⟨U,hU,e,he,he16,A,hA,H⟩ := regionIIEpsilonPart2_lowerStripLeading hn hΛ
  refine ⟨U,hU,e,he,he16,A,hA,?_⟩
  intro uIn hu V₀ hV Ωb rb φb hBg hCen ε hε c ce t s Q hut hts O R F hs ha hv htr u hi
  have hε16 := (hε.2.le.trans (min_le_left _ _)).trans he16
  have hce : ce ≠ 0 := mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne'
  exact H uIn hu V₀ hV Ωb rb φb hBg hCen ε hε hut hts O R F hs ha hv htr (u,s)
    (strip2Z0_incomingInFirstStrip hΛ hce hε.1 hi)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_lowerSeamLeading
