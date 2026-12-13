module

public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.EpsChainB.FirstStripContinuationBoundary
public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.Prio4.FirstStripPropagator
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk

@[expose] public section

namespace CriticalCollapse.Prio4

open Set NCData Elem Rrx294 RrChainC EpsChainB

/-- RR-64-B1 and RIIE1-D2SHARP, mixed continuation on the truncated
domain. The incoming edge, terminal edge and corner of the
nondegenerate mixed carrier are all limits of its interior points. -/
theorem firstStrip_mixedCarrier_subset_closureInterior {uIn t cap : ℝ}
    (hIn : uIn < t) (hCap : t < cap) :
    Geom.kM uIn t cap ⊆ closure (interior (Geom.kM uIn t cap)) := by
  exact Cext206.bn17_mem_closure_interior hIn hCap

/-- RIIE1-D2SHARP ( C-AQ). The characteristic
from a first-strip point to the perturbed matching curve stays in
the first strip, including both endpoints. The same segment belongs
to the background and truncated perturbed carriers and their
interior closures, so the transport can use the original derivatives
on both developments. -/
theorem firstStrip_pairedTransportDomains {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ (c eps : ℝ), 0 < eps → 3/4 ≤ (cEps c eps)^2 →
      ∀ uIn ∈ Ico (-U) 0,
      let t := uEps eps
      let cap := epsilonSeam c Λ eps
      let S := firstStrip c Λ uIn eps
      let D := B0.b0D uIn
      let De := Geom.kM uIn t cap
      uIn < t → ∀ p ∈ S,
        let b := inverseEpsilonCurve c Λ eps p.2
        p.1 ≤ b ∧ b ≤ t ∧
        (b,p.2) ∈ regionIEps uIn t c Λ eps ∧
        ∀ s ∈ Icc p.1 b, (s,p.2) ∈ S ∧ (s,p.2) ∈ D ∧ (s,p.2) ∈ De ∧
          (s,p.2) ∈ closure (interior D) ∧ (s,p.2) ∈ closure (interior De) := by
  obtain ⟨U,hU,H⟩ := firstStrip_continuationBoundary hΛ
  refine ⟨U,hU,?_⟩
  intro c eps he ha uIn hu t cap S D De hIn p hp b
  have ht := uEps_neg he
  have hc := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hcap : cap < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hv : p.2 < 0 := hp.2.trans_lt hcap
  have hAbove : ∀ q ∈ S, q.1 < q.2 := (H c eps he ha uIn hu hIn).2
  have hCapStrict : t < cap :=
    hAbove (t,cap) ⟨⟨hIn.le,le_rfl,le_rfl,hcap.le⟩,le_rfl⟩
  have hDeD : De ⊆ D := fun _ hq => ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt hcap⟩
  have hcl : De ⊆ closure (interior De) :=
    firstStrip_mixedCarrier_subset_closureInterior hIn hCapStrict
  obtain ⟨hb,hMatch⟩ := rr64bW_inverseCurve hΛ hc hv
  change b < 0 at hb
  change vCurveEps c Λ eps b = p.2 at hMatch
  have hMono := rr64bW_curveStrictMono hΛ hc
  have hp₀ : p.1 < 0 := hp.1.2.1.trans_lt ht
  have hpb : p.1 ≤ b := by
    by_contra! h
    have hlt := hMono hb.le hp₀.le h
    rw [hMatch] at hlt
    exact (not_lt_of_ge hp.1.2.2.1) hlt
  have hbt : b ≤ t := by
    by_contra! h
    have hlt := hMono ht.le hb.le h
    rw [hMatch] at hlt
    exact (not_lt_of_ge hp.2) hlt
  have hSegment (s : ℝ) (hs : s ∈ Icc p.1 b) : (s,p.2) ∈ S := by
    have hs₀ := (hs.2.trans hbt).trans_lt ht
    have hsCurve : vCurveEps c Λ eps s ≤ p.2 := by
      rw [← hMatch]
      exact hMono.monotoneOn hs₀.le hb.le hs.2
    exact ⟨⟨hp.1.1.trans hs.1,hs.2.trans hbt,hsCurve,hv.le⟩,hp.2⟩
  have hEnd := hSegment b ⟨hpb,le_rfl⟩
  refine ⟨hpb,hbt,⟨hp.1.1.trans hpb,hbt,(hAbove _ hEnd).le,hMatch.ge⟩,?_⟩
  intro s hs
  have hsS := hSegment s hs
  have hsDe : (s,p.2) ∈ De := ⟨hsS.1.1,hsS.1.2.1,(hAbove _ hsS).le,hsS.2⟩
  exact ⟨hsS,hDeD hsDe,hsDe,closure_mono (interior_mono hDeD) (hcl hsDe),hcl hsDe⟩

private theorem firstStrip_unscaleRadius {A N m X Y v : ℝ}
    (hA : 0 < A) (hm : 1/2 ≤ m) (hmN : m ≤ N) (hX : 0 ≤ X) (hY : 0 < Y)
    (hlo : A⁻¹*(X+Y) ≤ 2*m*Y*v) (hhi : 2*m*Y*v ≤ A*(X+Y)) :
    (X+Y)/((2*N*A)*Y) ≤ v ∧ v ≤ (2*N*A)*(X+Y)/Y := by
  have hJ : 0 < 2*m*Y := mul_pos (by linarith) hY
  have hJlo : Y ≤ 2*m*Y := by nlinarith only [mul_nonneg (show 0 ≤ 2*m-1 by linarith) hY.le]
  have hJhi : 2*m*Y ≤ 2*N*Y :=
    mul_le_mul_of_nonneg_right (by linarith) hY.le
  have hB : A ≤ 2*N*A := by nlinarith only [mul_nonneg (show 0 ≤ 2*N-1 by linarith) hA.le]
  constructor
  · have h : (X+Y)/A/(2*m*Y) ≤ v := by
      apply (div_le_iff₀ hJ).2
      rw [div_eq_inv_mul,mul_comm v]
      exact hlo
    rw [div_div] at h
    apply le_trans _ h
    apply div_le_div_of_nonneg_left (add_nonneg hX hY.le) (mul_pos hA hJ)
    calc
      A*(2*m*Y) ≤ A*(2*N*Y) := mul_le_mul_of_nonneg_left hJhi hA.le
      _ = (2*N*A)*Y := by ring
  · have h : v ≤ A*(X+Y)/(2*m*Y) := by
      apply (le_div_iff₀ hJ).2
      rw [mul_comm v]
      exact hhi
    exact h.trans ((div_le_div_of_nonneg_left (by positivity) hY hJlo).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hY.le))

/-- RIIE1-D2SHARP ( C-AQ). The radius comparison
on the first strip gives the Duhamel propagator and its stronger
matching-endpoint estimate in the original derivative domain of the
perturbation. This applies to a larger mixed development once it
covers the truncated carrier. -/
theorem firstStrip_ambientPropagator {n : ℕ} {Λ c A : ℝ} (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ e > 0, ∃ H > 0,
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ e → uIn ∈ Ico (-U) 0 →
      let t := uEps eps
      let cap := epsilonSeam c Λ eps
      let S := firstStrip c Λ uIn eps
      uIn < t →
      ∀ {E : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ},
        Geom.kM uIn t cap ⊆ E → ContDiffOn ℝ 1 r E →
        (∀ p ∈ S,
          let Xe := |p.1|^((cEps c eps)^2+2)
          let W := |firstStripPowerV c eps p.2|^(2*firstStripIndex c eps-1)
          let v := firstStripDerivative S c eps (fun _ => 0) false r p
          A⁻¹*(Xe+W) ≤ v ∧ v ≤ A*(Xe+W) ∧
            |r p-|p.1|/2| ≤ A*Xe) →
        ∀ p ∈ S,
          let b := inverseEpsilonCurve c Λ eps p.2
          let X := |p.1|^(c^2+2)
          let Y := |p.2|^(c^2)
          r (b,p.2)/r p ≤ H*(|b|/|p.1|) ∧
          partialV E r (b,p.2)/partialV E r p ≤ H*(Y/X) ∧
          ∀ s ∈ Icc p.1 b,
            let T := |s|^(c^2+2)
            Real.sqrt (r (s,p.2)/r p)*(partialV E r (s,p.2)/partialV E r p)^2 ≤
              H*(Real.sqrt (|s|/|p.1|)*((T+Y)/(X+Y))^2) := by
  obtain ⟨U₀,hU₀,HD⟩ := firstStrip_pairedTransportDomains hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let B := max (2*(n:ℝ)*A) 4
  have hB4 : 4 ≤ B := le_max_right _ _
  have hB : 0 < B := (by norm_num : (0:ℝ) < 4).trans_le hB4
  obtain ⟨U₁,hU₁,_,e₁,he₁,he₁',HP⟩ := firstStrip_propagator_of_radiusRows hn hΛ hB
  obtain ⟨U₂,hU₂,_,e₂,he₂,_,H₂,hH₂,HM⟩ := firstStrip_matchingRatio_of_radiusRows hn hΛ hB hc
  let Ugeometry := min U₀ (min U₁ U₂)
  let Uradius := min 1 (1/(4*A))
  let U := min Ugeometry Uradius
  let e := min e₁ e₂
  let H := max H₂ (65536*B^5)
  have hUradius : 0 < Uradius := lt_min one_pos (by positivity)
  refine ⟨U,lt_min (lt_min hU₀ (lt_min hU₁ hU₂)) hUradius,e,lt_min he₁ he₂,H,
    hH₂.trans_le (le_max_left _ _),?_⟩
  intro eps uIn he hecut hu t cap S hIn E r hSub hr hRows
  have he1 := hecut.trans (min_le_left e₁ e₂)
  have he2 := hecut.trans (min_le_right e₁ e₂)
  have huGe : -Ugeometry ≤ uIn := (neg_le_neg (min_le_left _ _)).trans hu.1
  have hu0 : uIn ∈ Ico (-U₀) 0 :=
    ⟨(neg_le_neg (min_le_left U₀ (min U₁ U₂))).trans huGe,hu.2⟩
  have hu1 : -U₁ ≤ uIn :=
    (neg_le_neg ((min_le_right U₀ (min U₁ U₂)).trans (min_le_left U₁ U₂))).trans huGe
  have hu2 : -U₂ ≤ uIn :=
    (neg_le_neg ((min_le_right U₀ (min U₁ U₂)).trans (min_le_right U₁ U₂))).trans huGe
  have hcp := RrChainA.rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hcp.1 hcp.2 he.le (he1.trans he₁')
  have ha : (3/4:ℝ) ≤ (cEps c eps)^2 := hPar.2.2.2.1.le
  have hac : (cEps c eps)^2 ≤ c^2 := hPar.2.2.2.2.1
  have ha1 : (cEps c eps)^2 < 1 := hac.trans_lt hcp.2
  have hden : 0 < 2*(1-(cEps c eps)^2) := by linarith
  have hm : 1/2 ≤ firstStripIndex c eps := by
    change 1/2 ≤ 1/(2*(1-(cEps c eps)^2))
    apply (le_div_iff₀ hden).2
    linarith
  have hmN : firstStripIndex c eps ≤ (n:ℝ) := by
    change 1/(2*(1-(cEps c eps)^2)) ≤ (n:ℝ)
    apply (div_le_iff₀ hden).2
    have hnEq : (n:ℝ)*(2*(1-c^2)) = 1 := by
      rw [hc]
      field_simp [hn0.ne']
      ring
    exact hnEq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith) hn0.le)
  have ha₀ : 0 < (cEps c eps)^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have ht := uEps_neg he
  have hv : cap < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  obtain ⟨hS,hCurve,_⟩ := RrChainD.rr64b1_realIndexFirstStrip (uIn := uIn) hΛ he hd
  have hInv : uCurve (cEps c eps) Λ cap = t := by
    change uCurve (cEps c eps) Λ (vCurveEps c Λ eps t) = t
    rw [hCurve,Riid288.uCurve_vCurve ha₀ hΛ ht]
  have hlt : uIn < uCurve (cEps c eps) Λ cap := hInv ▸ hIn
  have hBase : (uIn,cap) ∈ regionII (cEps c eps) Λ uIn :=
    ⟨le_rfl,hu.2,(Riixi300.xi_vCurve_le_iff_le_uCurve hd hΛ hu.2 hv).2 hlt.le,hv⟩
  have hDiff : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (firstStrip c Λ uIn eps)
    rw [hS]
    exact (Riixi300.regionIIBootXi_calculus hd hΛ hBase hlt).1
  have hGeom := HD c eps he ha uIn hu0 hIn
  have hSE : S ⊆ E := by
    intro p hp
    have hh := hGeom p hp
    obtain ⟨u,v⟩ := p
    exact hSub (hh.2.2.2 u ⟨le_rfl,hh.1⟩).2.2.1
  have hV (p : ℝ × ℝ) (hp : p ∈ S) : partialV S r p = partialV E r p :=
    Model2.partialV_subset hSE hDiff hp (hr.differentiableOn one_ne_zero p (hSE hp))
  have hRaw (p : ℝ × ℝ) (hp : p ∈ S) :
      let Xe := |p.1|^((cEps c eps)^2+2)
      let Ye := |p.2|^((cEps c eps)^2)
      (Xe+Ye)/(B*Ye) ≤ partialV S r p ∧
      partialV S r p ≤ B*(Xe+Ye)/Ye ∧ |p.1|/B ≤ r p ∧ r p ≤ B*|p.1| := by
    intro Xe Ye
    obtain ⟨hLo,hHi,hErr⟩ := hRows p hp
    simp only [rr64bW_powerChartWeight ha1, firstStripDerivative, firstStripJacobian,
      Bool.false_eq_true, ite_false, mul_one] at hLo hHi
    have hY : 0 < Ye := Real.rpow_pos_of_pos (abs_pos.mpr (hp.2.trans_lt hv).ne) _
    obtain ⟨hL,hH⟩ := firstStrip_unscaleRadius hA hm hmN
      (Real.rpow_nonneg (abs_nonneg p.1) _) hY hLo hHi
    have hAB : 2*(n:ℝ)*A ≤ B := le_max_left _ _
    have hx0 : p.1 < 0 := hp.1.2.1.trans_lt ht
    have hx : 0 < |p.1| := abs_pos.mpr hx0.ne
    have hxSmall : |p.1| ≤ Uradius := by
      rw [abs_of_neg hx0]
      exact neg_le.mp ((neg_le_neg (min_le_right Ugeometry Uradius)).trans (hu.1.trans hp.1.1))
    have hX₂ : Xe ≤ |p.1|^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hx (hxSmall.trans (min_le_left _ _)) (by linarith)
    have hxA : A*|p.1| ≤ 1/4 := by
      have hh := (le_div_iff₀ (show 0 < 4*A by positivity)).mp
        (hxSmall.trans (min_le_right _ _))
      linarith
    have hRerr : A*Xe ≤ |p.1|/4 := by
      refine (mul_le_mul_of_nonneg_left hX₂ hA.le).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hxA hx.le]
    have hRlo : |p.1|/4 ≤ r p := by linarith only [(abs_le.mp hErr).1,hRerr]
    have hRhi : r p ≤ |p.1| := by linarith only [(abs_le.mp hErr).2,hRerr,hx.le]
    refine ⟨(div_le_div_of_nonneg_left (by positivity) (by positivity) ?_).trans hL,?_,
      (div_le_div_of_nonneg_left hx.le (by norm_num) hB4).trans hRlo,
      hRhi.trans (le_mul_of_one_le_left hx.le (by linarith))⟩
    · exact mul_le_mul_of_nonneg_right hAB hY.le
    · exact hH.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAB (by positivity)) hY.le)
  intro p hp b X Y
  obtain ⟨hb,hR,hRatio⟩ := HM eps uIn he he2 hu2 r hRaw p hp
  have hX : 0 < X := Real.rpow_pos_of_pos (abs_pos.mpr (hp.1.2.1.trans_lt ht).ne) _
  have hY : 0 ≤ Y := Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,?_⟩
  · rw [← hV (b,p.2) hb,← hV p hp]
    exact hRatio.trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hY hX (le_add_of_nonneg_right hY)) hH₂.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro s hs T
    obtain ⟨hsg,_,_,hK⟩ := HP c eps uIn hc he he1 hu1 r hRaw p hp s hs
    rw [← hV (s,p.2) hsg,← hV p hp]
    exact hK.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CriticalCollapse.Prio4
