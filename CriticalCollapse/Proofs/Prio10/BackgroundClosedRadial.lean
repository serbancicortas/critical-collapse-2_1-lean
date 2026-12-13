module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.B0ChainB.Positivity

@[expose] public section
namespace CriticalCollapse.Prio10
open Set Filter B0 B0x287 B0ChainB Elem
open scoped Topology

/-- BD-DEC, B0-MONO and the endpoint in P65-BONDI-DIFFS L.97–102.
On the nonpositive half of the standing background, the normalized
centre gives a positive radial derivative for negative V. At zero,
continuity gives nonnegativity and strict decrease in u from the
radius wave equation rules out equality. -/
theorem bd_background_closed_radial {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    {O r φ : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) :
    ∀ p ∈ b0P n uIn V0, p.2 ≤ 0 → 0 < partialV (b0P n uIn V0) r p := by
  let D := b0P n uIn V0
  let rV := partialV D r
  have hn1 : 1 ≤ n := by omega
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hBg
  have hCV := (paperChart_solutionAndPartialV hn huIn hV0 hBg.1).2
  have hNeg (p : ℝ × ℝ) (hp : p ∈ D) (hV : p.2 < 0) : 0 < rV p := by
    have hImage : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D hn1]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hV⟩
    obtain ⟨q,hq,rfl⟩ := hImage
    have hLow := (hMono q hq).2.1
    rw [hCV q hq] at hLow
    have hDen : 0 < 2*(n : ℝ)*|b0VGamma n q.2|^(2*(n : ℝ)-1) := by
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact mul_pos (mul_pos (by norm_num) hnR)
        (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hq.2.2).ne) _)
    exact (div_pos_iff_of_pos_right hDen).mp ((by norm_num : (0 : ℝ) < 1/2).trans_le hLow)
  have hReg : ContDiffOn ℝ 3 rV D := Calc.contDiffOn_partialV hBg.1.2.1 hBg.1.2.2.2.1
  have hZero (u : ℝ) (hu : u ∈ Ico uIn 0) : 0 ≤ rV (u,0) ∧ |u|/2 ≤ r (u,0) := by
    have hΓ : b0VGamma n u < 0 := b0Vchart_neg hu.2
    have hMap : MapsTo (fun v : ℝ => (u,v)) (Icc (b0VGamma n u) V0) D :=
      fun v hv => ⟨hu.1,hu.2,hv.1,hv.2⟩
    have hLine := (continuous_const.prodMk continuous_id).continuousOn
      (s := Icc (b0VGamma n u) V0) (f := fun v : ℝ => (u,v))
    have hRvLim : Tendsto (fun v => rV (u,v)) (𝓝[<] 0) (𝓝 (rV (u,0))) :=
      (((hReg.continuousOn.comp hLine hMap).continuousAt
        (Icc_mem_nhds hΓ hV0)).tendsto.mono_left nhdsWithin_le_nhds)
    have hRLim : Tendsto (fun v => r (u,v)) (𝓝[<] 0) (𝓝 (r (u,0))) :=
      (((hBg.1.2.2.2.1.continuousOn.comp hLine hMap).continuousAt
        (Icc_mem_nhds hΓ hV0)).tendsto.mono_left nhdsWithin_le_nhds)
    have hnR : (0 : ℝ) < 2 * (n : ℝ) := by
      have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hCv : Continuous (b0vOfV n) :=
      (continuous_abs.rpow_const (fun _ => Or.inr hnR.le)).neg
    have hAt : b0vOfV n 0 = 0 := by simp [b0vOfV,Real.zero_rpow hnR.ne']
    have hLowerLim : Tendsto (fun v => (b0vOfV n v-u)/2) (𝓝[<] 0) (𝓝 (-u/2)) := by
      simpa only [hAt,zero_sub] using
        (((hCv.tendsto 0).mono_left nhdsWithin_le_nhds).sub_const u).div_const 2
    refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hRvLim ?_,?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hΓ] with v hv
      exact (hNeg (u,v) (hMap ⟨hv.1.le,hv.2.le.trans hV0.le⟩) hv.2).le
    · rw [abs_of_neg hu.2]
      refine le_of_tendsto_of_tendsto hLowerLim hRLim ?_
      filter_upwards [Ioo_mem_nhdsLT hΓ] with v hv
      have hImage : (u,v) ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D hn1]
        exact ⟨hu.1,hu.2,hv.1.le,hv.2⟩
      obtain ⟨q,hq,heq⟩ := hImage
      have hq1 : q.1 = u := congrArg Prod.fst heq
      have hq2 : q.2 = b0vOfV n v := by
        have hh : b0Vchart n q.2 = v := congrArg Prod.snd heq
        rw [← hh,b0vOfV_b0Vchart hn hq.2.2]
      have hl := (hMono q hq).2.2
      rwa [heq,hq1,hq2] at hl
  rintro ⟨u,v⟩ hp hv
  rcases hv.lt_or_eq with hV | rfl
  · exact hNeg (u,v) hp hV
  · have hu : u ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
    have hu' : u < u/2 := by linarith [hu.2]
    have hHalf : u/2 < 0 := div_neg_of_neg_of_pos hu.2 (by norm_num)
    have hMap : MapsTo (fun s : ℝ => (s,0)) (Icc u (u/2)) D :=
      fun s hs => ⟨hu.1.trans hs.1,hs.2.trans_lt hHalf,(b0Vchart_neg (hs.2.trans_lt hHalf)).le,hV0.le⟩
    have hDer (s : ℝ) (hs : s ∈ Icc u (u/2)) :
        HasDerivWithinAt (fun x => rV (x,0)) (partialU D rV (s,0)) (Icc u (u/2)) s := by
      unfold partialU
      exact
      ((hReg.differentiableOn (by norm_num) _ (hMap hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
        ((hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ 0)) hMap)
    have hAnti : StrictAntiOn (fun s => rV (s,0)) (Icc u (u/2)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (fun s hs => (hDer s hs).continuousWithinAt)
        (fun s hs => (hDer s (interior_subset hs)).mono interior_subset) ?_
      intro s hs
      have hm := hMap (interior_subset hs)
      have hR : 0 < r (s,0) := (div_pos (abs_pos.mpr hm.2.1.ne) (by norm_num)).trans_le (hZero s ⟨hm.1,hm.2.1⟩).2
      have hw := (hBg.1.2.2.2.2.2.2 (s,0) hm).2.1
      have hsNeg : Λ * O (s,0) * r (s,0) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hΛ (hBg.1.2.2.2.2.2.1 _ hm)) hR
      linarith only [hw,hsNeg]
    exact (hZero (u/2) ⟨hu.1.trans hu'.le,hHalf⟩).1.trans_lt
      (hAnti ⟨le_rfl,hu'.le⟩ ⟨hu'.le,le_rfl⟩ hu')

end CriticalCollapse.Prio10
