module

public import CriticalCollapse.Proofs.RrChainB.CentreActualRegion
public import CriticalCollapse.Proofs.RrChainB.CompactTaylor

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Ri211 RiEps DoubleNull

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): on the actual
epsilon region the normalized energy set is bounded above. Centre jets,
the compact majorant, the positive weight floor, and the radius comparison
are all derived from the source solutions/data and geometry. The finite
bound is qualitative and is never used as a uniform estimate. -/
theorem rr63Dc2I2_actualFiniteness {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsB > 0, ∀ c theta uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 ≤ theta →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min epsB (eps1 uIn)) →
      ∀ O r phi OE rE phiE : ℝ × ℝ → ℝ,
      let D0 := regionK (c^2) (curveCoeffEps c Λ 0/4) uIn
      let D := regionIEps uIn (uEps eps) c Λ eps
      IsDoubleNullSolution 3 Λ D0 O r phi →
      HasCenterData D0 (fun s => -c*Real.log (-s)) O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      HasCenterData D (fun s => -((1-eps)*c)*Real.log (-s)) OE rE phiE →
      ∀ p ∈ D,
        BddAbove ((fun q => deltaEnergy D (scalarDifference phi phiE eps) (uEps eps) q /
          (eps^2*(r q)^5*(|q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta))^2)) ''
          {q ∈ deltaTriangle (uEps eps) p | q.1 < q.2}) := by
  obtain ⟨Uj,hUj,epsJ,heJ,HJ⟩ := rr63Dc2J_actualRegion hn hΛ
  obtain ⟨Ut,hUt,hUt1,HT⟩ := rr63Dc2J_uniformTube hn hΛ
  let U := min Uj Ut
  let epsB := min epsJ (min (1/16 : ℝ) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|))))
  have hU : 0 < U := lt_min hUj hUt
  have heB : 0 < epsB := lt_min heJ (lt_min (by norm_num) (by positivity))
  refine ⟨U,hU,epsB,heB,?_⟩
  intro c theta uIn eps hc ht hu he O r phi OE rE phiE D0 D hs hd hsE hdE p hp
  have huJ : uIn ∈ Ico (-Uj) 0 := ⟨by linarith [hu.1,min_le_left Uj Ut],hu.2⟩
  have huT : uIn ∈ Ico (-Ut) 0 := ⟨by linarith [hu.1,min_le_right Uj Ut],hu.2⟩
  have heJ' : eps ∈ Ioo 0 (min epsJ (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
      (he.2.trans_le (min_le_right _ _))⟩
  have heB' : eps ≤ min (1/16 : ℝ) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|))) :=
    ((he.2.trans_le (min_le_left _ _)).le).trans (min_le_right _ _)
  have hJ := HJ c uIn eps hc huJ heJ' O r phi OE rE phiE hs hd hsE hdE
  obtain ⟨hce,huA,hh,htube⟩ := HT c eps uIn hc he.1
    (heB'.trans (min_le_left _ _)) huT (he.2.trans_le (min_le_right _ _))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 : (7/8 : ℝ) ≤ c^2 := by
    rw [hc,le_div_iff₀ (by positivity)]
    linarith only [hnR]
  have hc1 : c^2 < 1 := by
    rw [hc,div_lt_iff₀ (by positivity)]
    linarith
  have hu1 : -1 ≤ uIn := by linarith [huT.1,hUt1]
  have hsubRegion : D ⊆ D0 := RrChainA.rrP_enlargedRegionInclusion hΛ hc0 hc1 he.1
    (heB'.trans (min_le_left _ _)) hu1 (heB'.trans (min_le_right _ _))
  have hsub : deltaTriangle (uEps eps) p ⊆ D :=
    rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hp
  have hK : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hs2 : IsDoubleNullSolution 2 Λ D0 O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),
      hs.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hgarf : D0 ⊆ GarfExact.D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  apply rr63Dc2I2_compactNormalizedEnergy hsE.2.1 hJ.1 hsub
    (Z0 := |p.2|^(c^2-1/2+theta))
  · intro s hs'
    have hsi : s ∈ Icc uIn (uEps eps) := ⟨hp.1.trans hs'.1,hs'.2.1⟩
    obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 s hsi
    have hv := hjet 0 1 (by norm_num)
    have hu' := hjet 1 0 (by norm_num)
    have hvv := hjet 0 2 (by norm_num)
    have huv := hjet 1 1 (by norm_num)
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at hv hu' hvv huv
    refine ⟨hv,hu',hvv,?_⟩
    have hcomm := partialU_partialV_comm (hJ.1.of_le (by norm_num)) hsE.2.1
      (hsub hs') (rr63Dc2J_centreAccumulation huA hh htube hsi)
    exact hcomm.symm.trans huv
  · exact he.1
  · exact Real.rpow_pos_of_pos (abs_pos.mpr
      (hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce
        (hp.2.1.trans_lt (uEps_neg he.1)))).ne) _
  · intro q hq
    have hq0 := hsubRegion (hsub hq)
    by_cases hlt : q.1 < q.2
    · have htri := riaEs_region_triangle (sq_nonneg c) hK hq0
      have hctr := LocRi191.riaIe_source_centre hlt hs2 hd hgarf htri
      have hrad := (LocRi191.improveA3_radius_monotonicity hs2 hΛ.le hlt htri
        (fun z hz => (hd.1 z (htri hz)).1)
        (fun s hs' => ⟨(hctr s hs').1,(hctr s hs').2.1,(hctr s hs').2.2.1⟩)).2.2
      linarith only [hrad,hlt]
    · have heq : q.1 = q.2 := le_antisymm hq.2.2.1 (not_lt.mp hlt)
      have hr := (hd.1 q hq0).1
      linarith only [heq,hr]
  · intro q hq
    have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce
      (hp.2.1.trans_lt (uEps_neg he.1)))
    have hqu : |q.1| ≤ 1 := by
      rw [abs_of_neg ((hsub hq).2.1.trans_lt (uEps_neg he.1))]
      linarith [(hsub hq).1,hu1]
    have H := (rr63Dc2I2_triangleWeight hv
      (show 0 ≤ c^2-1/2+theta by linarith only [hc0,ht]) hq hqu).2
    convert H using 1
    congr 2
    ring

end CriticalCollapse.RrChainB
