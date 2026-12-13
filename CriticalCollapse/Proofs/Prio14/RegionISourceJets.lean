module

public import CriticalCollapse.Proofs.Prio7.BackgroundScalarJets

@[expose] public section
namespace CriticalCollapse.Prio14
open Set DoubleNull Gt36 Ri211 NCData GarfExact

/-- Graph node S2-K20, Region I calculus (arXiv v1 L.1254-1259).
Third outgoing jets preserve subtraction on the closed solution domain. -/
theorem pureV_third_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D) :
    EqOn (partialV D (partialV D (partialV D (fun q => f q - g q))))
      (fun q => partialV D (partialV D (partialV D f)) q -
        partialV D (partialV D (partialV D g)) q) D := by
  have hvf : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hvg : ContDiffOn ℝ 2 (partialV D g) D := contDiffOn_partialV hg hD
  have hvvf : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := contDiffOn_partialV hvf hD
  have hvvg : ContDiffOn ℝ 1 (partialV D (partialV D g)) D := contDiffOn_partialV hvg hD
  have e1 : EqOn (partialV D (fun q => f q - g q))
      (fun q => partialV D f q - partialV D g q) D := fun q hq =>
    partialV_sub (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  have e2 : EqOn (partialV D (partialV D (fun q => f q - g q)))
      (fun q => partialV D (partialV D f) q - partialV D (partialV D g) q) D := by
    intro q hq
    rw [partialV_congr e1 hq]
    exact partialV_sub (hD q hq) (hvf.differentiableOn (by norm_num) q hq)
      (hvg.differentiableOn (by norm_num) q hq)
  intro q hq
  rw [partialV_congr e2 hq]
  exact partialV_sub (hD q hq) (hvvf.differentiableOn one_ne_zero q hq)
    (hvvg.differentiableOn one_ne_zero q hq)

/-- Graph node S2-K20, Region I calculus (arXiv v1 L.1254-1259).
Restricting a classical C3 scalar to a uniquely differentiable closed
subdomain preserves all three outgoing jets. -/
theorem pureV_third_subset {D Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hsub : Q ⊆ D) (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ 3 f D) :
    EqOn (partialV Q (partialV Q (partialV Q f)))
      (partialV D (partialV D (partialV D f))) Q := by
  have hv : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hvv : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := contDiffOn_partialV hv hD
  have e1 : EqOn (partialV Q f) (partialV D f) Q := fun p hp =>
    Model2.partialV_subset hsub hQ hp (hf.differentiableOn (by norm_num) p (hsub hp))
  have e2 : EqOn (partialV Q (partialV Q f)) (partialV D (partialV D f)) Q := by
    intro p hp
    rw [partialV_congr e1 hp]
    exact Model2.partialV_subset hsub hQ hp (hv.differentiableOn (by norm_num) p (hsub hp))
  intro p hp
  rw [partialV_congr e2 hp]
  exact Model2.partialV_subset hsub hQ hp (hvv.differentiableOn one_ne_zero p (hsub hp))

/-- Graph node S2-K20, Region I supplier (BDFAM-CLOSE section 2.6;
arXiv v1 L.967-979,L1147-L1200). Landed uniform Region I estimates and
the explicit Garfinkle solution supply every primitive radius/scalar
jet through order three, on the enlarged source background region.
One coefficient and cutoff precede the parameter sign, cone and fields.
Only the actual solution and full centre data are premises. -/
theorem regionI_background_source_jets {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ C ≥ 1, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) →
      uIn < 0 → |uIn| ≤ U → ∀ O r phi : ℝ × ℝ → ℝ,
      let D := regionK (c ^ 2) (curveCoeffEps c Lambda 0 / 4) uIn
      IsDoubleNullSolution 3 Lambda D O r phi →
      HasCenterData D (phiCenterLog c) O r phi → ∀ p ∈ D,
        (1 / 4 ≤ partialV D r p ∧ partialV D r p ≤ 3 / 4 ∧
          1 / 4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3 / 4 ∧
          (p.2 - p.1) / 4 ≤ r p ∧ r p ≤ 3 * (p.2 - p.1) / 4) ∧
        O p ≤ C * (|p.1| / |p.2|) ^ (c ^ 2) ∧
        |partialU D phi p| ≤ C / |p.1| ∧
        |partialV D phi p| ≤ C * |p.1 * p.2| ^ (-1 / 2 : ℝ) ∧
        |partialV D (partialV D r) p| ≤
          C * r p * (|p.1| / |p.2|) ^ (c ^ 2 + 1) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
          C * |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) ∧
        |partialV D (partialV D phi) p| ≤ C *
          (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-3 / 2 : ℝ) +
            r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialV D (partialV D (partialV D phi)) p| ≤ C *
          (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-5 / 2 : ℝ) +
            |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
  obtain ⟨C0, hC0, A, hA, UA, hUA, hUA1, HA⟩ := Ria279.rr63aU_estimates7 hn hLambda
  obtain ⟨B, hB, UB, hUB, hUB1, HB⟩ := Prio7.rr63Dc2_backgroundScalarJets hn hLambda
  let C := 1 + A + B
  have hCA : A ≤ C := by dsimp [C]; linarith only [hB]
  have hCB : B ≤ C := by dsimp [C]; linarith only [hA]
  have hC1 : 1 ≤ C := by dsimp [C]; linarith only [hA, hB]
  have hAC : A + 1 ≤ C := by dsimp [C]; linarith only [hB]
  refine ⟨C, hC1, min UA UB, lt_min hUA hUB, (min_le_left _ _).trans hUA1, ?_⟩
  intro c uIn hc hu hcut O r phi D hs hd p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl, hs.2.1, hs.2.2.1.of_le (by norm_num), hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.2⟩
  have H := HA c (curveCoeffEps c Lambda 0 / 4) uIn
    (RrChainB.rr63Dc2I2_backgroundParameter hn hc) hu
    (hcut.trans (min_le_left _ _)) O r phi hs2 hd
  have HS := HB c uIn hc hu (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
  have hgeom := (H.2.2.1.1 p hp).1
  have hfirst := H.2.2.1.2.1 p hp
  have hhigh := H.2.2.2.1 p hp
  have hthird := H.2.2.2.2.1.2.1 p hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hO, _⟩ := H.1 p hp
  have hK : 0 < curveCoeffEps c Lambda 0 / 4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num)
  have hsub : D ⊆ D0 := by
    intro q hq
    exact ⟨hq.2.2.1, hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  have hg : ContDiffOn ℝ 3 (GarfExact.phi c) D0 :=
    (garfExact_smooth c).2.of_le (by norm_num)
  have eg := pureV_third_subset hsub garfExact_uniqueDiff hs.2.1 hg hp
  have es := pureV_third_sub hs.2.1 hs.2.2.2.2.1 (hg.mono hsub) hp
  change |partialV D (partialV D (partialV D (fun q => phi q - GarfExact.phi c q))) p| ≤ _ at hthird
  rw [es] at hthird
  dsimp only at hthird
  rw [eg] at hthird
  obtain ⟨hc0, hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hgar := GarfR.garfinkleApproximationProposition_boundsFromExplicitFormulas c
    ⟨by linarith only [hc0], hc1⟩ (hsub hp)
  have hsum := abs_sub_le (partialV D (partialV D (partialV D phi)) p)
    (partialV D0 (partialV D0 (partialV D0 (GarfExact.phi c))) p) 0
  simp only [sub_zero] at hsum
  have hr : 0 ≤ r p := (hd.1 p hp).1
  refine ⟨⟨hgeom.1, hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2.1,
    hgeom.2.2.2.2.1, hgeom.2.2.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hO.trans (mul_le_mul_of_nonneg_right hCA (by positivity))
  · exact HS.1.trans (div_le_div_of_nonneg_right hCB (abs_nonneg _))
  · exact HS.2.1.trans (mul_le_mul_of_nonneg_right hCB (by positivity))
  · exact hfirst.2.2.2.2.trans (by gcongr)
  · exact hhigh.2.2.2.2.2.2.1.trans (by gcongr)
  · exact HS.2.2.1.trans (by gcongr)
  · have hW1 : 0 ≤ |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-5 / 2 : ℝ) := by positivity
    have hW2 : 0 ≤ |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2) := by positivity
    have hq := hgar.2.2.2.2.2.1
    have hh : |partialV D (partialV D (partialV D phi)) p| ≤
        (A + 1) * (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-5 / 2 : ℝ) +
          |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
      nlinarith only [hsum, hthird, hq, mul_nonneg hA.le hW1, hW2]
    exact hh.trans (mul_le_mul_of_nonneg_right hAC (add_nonneg hW1 hW2))

end CriticalCollapse.Prio14
