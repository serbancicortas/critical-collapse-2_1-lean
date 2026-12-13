module

public import CriticalCollapse.Proofs.Spr247.Graph
public import CriticalCollapse.Proofs.Gt222.FirstSingularity
public import CriticalCollapse.Proofs.Spb235.Common

@[expose] public section

namespace CriticalCollapse.Spr247
open Set Filter Topology Geom Sst246

/-- Graph node SPB-R0#small-r-point-near-q (step 2 (i)-(ii)).
Standing `Λ < 0 D` a maximal classical `C³` development with
`b_Γ = {(t*,t*)}`, `t* < 2 r_in` (`t* > 0` is derived), `u_e` the SPB-SLICE(b) number;
`q = (u_q, β(u_q)) ∈ G` (so `q` is a first singular point, SPB-STRUCT(d), and `u_q < v_q` is
derived); `x ∈ D` trapped (`∂_v r(x) < 0`) with `x ≪ q` (SPB-TN); `δ > 0`; `σ > 0` with
`u_q - σ > u_x` and `v_q - σ > max (v_x, u_q + σ)`. Conclusion: there is
`y ∈ ([u_q-σ,u_q] × [v_q-σ,v_q]) \ {q}` with `r(y) < δ` (GT-24), with `y ∈ P(q) \ {q}` and `y ∈ D`;
and there is `y' ∈ D`, `y' ≪ q`, `r(y') < δ`, `u_{y'} > u_x`, `v_{y'} > max (v_x, u_q + σ/2)`. -/
theorem spbR0_smallRPointNearQ {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE)
    {q : ℝ × ℝ} (hq : uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1)
    {x : ℝ × ℝ} (hxD : x ∈ D) (_hxt : partialV D r x < 0) (_hxq1 : x.1 < q.1) (_hxq2 : x.2 < q.2)
    {δ : ℝ} (hδ : 0 < δ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : x.1 < q.1 - σ)
    (hσ2 : max x.2 (q.1 + σ) < q.2 - σ) :
    (∃ y ∈ (Icc (q.1 - σ) q.1 ×ˢ Icc (q.2 - σ) q.2) \ {q},
        r y < δ ∧ y ∈ pastBox rIn q \ {q} ∧ y ∈ D) ∧
    (∃ y' ∈ D, y'.1 < q.1 ∧ y'.2 < q.2 ∧ r y' < δ ∧ x.1 < y'.1 ∧
        max x.2 (q.1 + σ / 2) < y'.2) := by
  classical
  have hd := hm.1
  have h0 : 0 < tS := tStar_pos hd hb
  obtain ⟨⟨⟨-, hsl, -⟩, ⟨uE0, -, huniq⟩, -, -, -⟩, uE1, hspec1, -, -, -, -, -, -, -, -, -,
    hfs, -⟩ := spbStruct hm hΛ hb h0 htS
  have e1 : uE = uE0 := huniq uE huE
  have e2 : uE1 = uE0 := huniq uE1 ⟨hspec1.1, hspec1.2.1, hspec1.2.2⟩
  have e3 : uE1 = uE := e2.trans e1.symm
  subst e3
  have hfsp : IsFirstSingularPoint rIn D q := hfs q hq
  -- u_q < v_q
  have hoff : q.1 < q.2 := by
    have h := hsl q.1 (le_trans huE.1.le hq.1) hq.2.1
    rw [hq.2.2]
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]; linarith [hq.2.1]
    · linarith [hq.2.1]
  -- step (i): GT-24
  obtain ⟨y, hy, hyr⟩ := Gt222.gt24_smallRadius hm hΛ hfsp hoff
    (q := ((q.1 - σ, q.2 - σ) : ℝ × ℝ)) (by simp only; linarith) (by simp only; linarith) hδ
  have hyD : y ∈ D := Gt222.gt24_puncturedRectangle_subset (q := ((q.1 - σ, q.2 - σ) : ℝ × ℝ))
    hfsp hy
  have hyP : y ∈ pastBox rIn q \ {q} := ⟨⟨hy.1.2, hy.1.1.1.2, hy.1.1.2.2⟩, hy.2⟩
  have hy1 : q.1 - σ ≤ y.1 := hy.1.1.1.1
  have hy2 : q.2 - σ ≤ y.2 := hy.1.1.2.1
  refine ⟨⟨y, ⟨hy.1.1, hy.2⟩, hyr, hyP, hyD⟩, ?_⟩
  -- step (ii): shift to y' ≪ q
  have hyT : y ∈ domainOfDependence rIn := hd.2.1 hyD
  have hxT : x ∈ domainOfDependence rIn := hd.2.1 hxD
  have hx0 : 0 ≤ x.1 := hxT.1
  have hyle1 : y.1 ≤ q.1 := hy.1.1.1.2
  have hyle2 : y.2 ≤ q.2 := hy.1.1.2.2
  have hxy1 : x.1 < y.1 := by linarith
  have hxy2 : x.2 < y.2 := by
    have := (max_lt_iff.1 hσ2).1
    linarith
  set η0 : ℝ := min (min (σ / 2) (y.1 - x.1)) (y.2 - x.2) with hη0
  have hη0pos : 0 < η0 := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hγD : ∀ η : ℝ, 0 < η → η < η0 → ((y.1 - η, y.2 - η) : ℝ × ℝ) ∈ D := by
    intro η hη hηη
    have h1 : η < y.1 - x.1 := lt_of_lt_of_le hηη ((min_le_left _ _).trans (min_le_right _ _))
    refine hd.2.2.2.1 y hyD _ ⟨?_, ?_, ?_⟩ (by simp only; linarith) (by simp only; linarith)
    · simp only; linarith
    · simp only; linarith [hyT.2.1]
    · simp only; linarith [hyT.2.2]
  have hcont : ContinuousWithinAt r D y := Spb235.r_continuousOn hd y hyD
  have hevr : ∀ᶠ z in nhdsWithin y D, r z < δ := hcont.eventually (eventually_lt_nhds hyr)
  have hγt : Tendsto (fun η : ℝ => ((y.1 - η, y.2 - η) : ℝ × ℝ)) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin y D) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun η : ℝ => ((y.1 - η, y.2 - η) : ℝ × ℝ)) := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero] at this
      have h2 : Tendsto (fun η : ℝ => ((y.1 - η, y.2 - η) : ℝ × ℝ)) (nhds 0) (nhds y) := by
        simpa using this
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hη0pos] with η hη
      exact hγD η hη.1 hη.2
  obtain ⟨η, hηr, hηI⟩ := ((hγt.eventually hevr).and (Ioo_mem_nhdsGT hη0pos)).exists
  have hη1 : η < y.1 - x.1 := lt_of_lt_of_le hηI.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hη2 : η < y.2 - x.2 := lt_of_lt_of_le hηI.2 (min_le_right _ _)
  have hη3 : η < σ / 2 := lt_of_lt_of_le hηI.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hmax := max_lt_iff.1 hσ2
  refine ⟨((y.1 - η, y.2 - η) : ℝ × ℝ), hγD η hηI.1 hηI.2, ?_, ?_, hηr, ?_, ?_⟩
  · simp only; linarith [hηI.1]
  · simp only; linarith [hηI.1]
  · simp only; linarith
  · simp only
    refine max_lt (by linarith) (by linarith)

end CriticalCollapse.Spr247
