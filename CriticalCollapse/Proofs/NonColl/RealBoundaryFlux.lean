module

public import CriticalCollapse.Proofs.NonColl.RealTriangle
public import CriticalCollapse.Proofs.NonColl.RealScalarCurve
public import CriticalCollapse.Proofs.Rii283.SourceRestriction
public import CriticalCollapse.Proofs.Rii283.BulkSourceGeometry
public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.Eiib299.Main

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

private theorem realFluxPower {a b p q H : ℝ} (hab : a ≤ b) (hb : b < 0)
    (he : 0 < q + 2 * p + 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, |f t| ≤ H * |t| ^ p) :
    (∫ t in a..b, |t| ^ q * f t ^ 2) ≤ H ^ 2 * |a| ^ (q + 2 * p + 1) / (q + 2 * p + 1) := by
  have hct (s : ℝ) : ContinuousOn (fun t : ℝ => |t| ^ s) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hb).ne))
  have hI : IntervalIntegrable (fun t : ℝ => |t| ^ q * f t ^ 2) volume a b :=
    ((hct q).mul (hf.pow 2)).intervalIntegrable_of_Icc hab
  have hM := intervalIntegral.integral_mono_on hab hI
    (((hct (q + 2 * p)).intervalIntegrable_of_Icc hab).const_mul (H ^ 2)) (fun t ht => by
      have hx := abs_pos.mpr (ht.2.trans_lt hb).ne
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
      rw [sq_abs] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx.le q)
      refine hmul.trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, mul_left_comm, ← Real.rpow_add hx]
      push_cast
      ring_nf)
  rw [intervalIntegral.integral_const_mul] at hM
  have hp := negative_power_integral_le (q := -(q + 2 * p)) (by linarith) hab hb
  rw [neg_neg, show 1 - -(q + 2 * p) = q + 2 * p + 1 by ring] at hp
  exact (hM.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg H))).trans_eq (by ring)

private theorem realFluxPartials {m : ℝ} {S D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hS : UniqueDiffOn ℝ S) (hneg : ∀ p ∈ S, p.2 < 0)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)) S D)
    (hf : DifferentiableOn ℝ f D) :
    let w := fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)
    let j := fun W : ℝ => 2 * m * |W| ^ (2 * m - 1)
    ∀ p ∈ S, partialU S (f ∘ w) p = partialU D f (w p) ∧
      partialV S (f ∘ w) p = j p.2 * partialV D f (w p) := by
  intro w j p hp
  have hpos : 0 < -p.2 := neg_pos.mpr (hneg p hp)
  have h0 := (((hasDerivAt_id p.2).neg).rpow_const (p := 2 * m) (Or.inl hpos.ne')).neg
  change HasDerivAt (fun t : ℝ => -(-t) ^ (2 * m))
    (-(-1 * (2 * m) * (-p.2) ^ (2 * m - 1))) p.2 at h0
  have hw : HasDerivAt (inverseVChart m) (j p.2) p.2 := by
    have hEq : inverseVChart m =ᶠ[nhds p.2] fun t => -(-t) ^ (2 * m) := by
      filter_upwards [Iio_mem_nhds (hneg p hp)] with t ht
      simp [inverseVChart, abs_of_neg ht]
    refine (h0.congr_of_eventuallyEq hEq).congr_deriv ?_
    simp only [j, abs_of_neg (hneg p hp)]
    ring
  have hdiff := (hf _ (hmap hp)).hasFDerivWithinAt.comp p
    (hasFDerivAt_fst.prodMk (hw.comp_hasFDerivAt p hasFDerivAt_snd)).hasFDerivWithinAt hmap
  constructor
  · simpa [w, partialU, Function.comp_def, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] using partialU_eq_of_hasFDerivWithinAt hdiff (hS p hp)
  · have hv := partialV_eq_of_hasFDerivWithinAt hdiff (hS p hp)
    have hE : partialV S (f ∘ w) p = fderivWithin ℝ f D (w p) (0,j p.2) := by
      simpa [w, j, partialV, Function.comp_def, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul] using hv
    rw [show (0,j p.2) = j p.2 • ((0,1) : ℝ × ℝ) by simp, map_smul, smul_eq_mul] at hE
    exact hE

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3, source L.1512–1528):
both scalar energy boundary fluxes and their pointwise source estimates
hold on every real outgoing-chart bootstrap triangle. The curve-data
constant A is fixed before the positivity cutoff and flux constants. -/
theorem l94Audit_realBoundaryFlux {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde,vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBoot c Λ uIn uTilde vTilde
      let RI := regionI c Λ uIn
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ E,
        let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
        let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn p.1 p.2
        let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φC := fun u => φ (u,vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
        let ψ := fun q => φ (w q) - φa (w q)
        (∀ W ∈ Icc (a p.1) V, |partialV S ψ (b W,W)| ≤ C * |W| ^ (m * (4 * m - 1) / (6 * m - 1))) ∧
        (∫ W in a p.1..V, partialV S ψ (b W,W) ^ 2) ≤ C * |p.1| ^ (2 + (4 * m - 1) / (4 * m ^ 2)) ∧
        (∀ t ∈ Icc p.1 (b V), |partialU S ψ (t,a t)| ≤ C * |t| ^ (1 - alphaC c)) ∧
        (∫ t in p.1..b V, |t| ^ (c ^ 2) * partialU S ψ (t,a t) ^ 2) ≤ C * |p.1| ^ ((5 * m - 1) / (2 * m ^ 2)) ∧
        3 + c ^ 2 - 2 * alphaC c = (5 * m - 1) / (2 * m ^ 2) := by
  intro m
  have hm : 2 ≤ m := by dsimp [m]; rw [le_div_iff₀ (by linarith)]; linarith
  have hm' : 0 < m := by linarith
  have hq := show 0 < c ^ 2 by linarith
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  let α := alphaC c
  let β := 2 - α
  let q := c ^ 2
  let K₀ := Riid288.curveK c Λ
  have hK₀ : 0 < K₀ := Riid288.curveK_pos c hΛ
  let K := K₀ ^ (1 - q)
  have hK : 0 < K := Real.rpow_pos_of_pos hK₀ _
  let e := (3 / 2 - α) / (q + 2) - 1 / 2
  let ρ := m * (4 * m - 1) / (6 * m - 1)
  have hρ : 0 < ρ := by dsimp only [ρ]; exact div_pos (mul_pos hm' (by linarith)) (by linarith)
  let g := 2 + (4 * m - 1) / (4 * m ^ 2)
  let k := (5 * m - 1) / (2 * m ^ 2)
  have hk : 0 < k := by dsimp only [k]; exact div_pos (by linarith) (by positivity)
  have hqm : q = 1 - 1 / (2 * m) := by
    dsimp [m,q]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
    ring
  have hpowV : 2 * m - 1 + 2 * m * e = ρ := by
    dsimp [e,α,alphaC,ρ]
    change 2 * m - 1 + 2 * m * ((3 / 2 - q * (q + 1)) / (q + 2) - 1 / 2) = _
    rw [hqm]
    field_simp [hm'.ne', show (6 * m - 1) ≠ 0 by linarith]
    ring_nf
    field_simp [show (-1 + m * 6) ≠ 0 by linarith]
    ring
  have hpowInt : β * (2 * ρ + 1) = g := by
    dsimp [β,α,alphaC,ρ,g]
    change (2 - q * (q + 1)) * (2 * (m * (4 * m - 1) / (6 * m - 1)) + 1) = _
    rw [hqm]
    field_simp [hm'.ne', show (6 * m - 1) ≠ 0 by linarith]
    ring_nf
    field_simp [show (-1 + m * 6) ≠ 0 by linarith]
    ring
  have hpowU : 3 + q - 2 * α = k := by
    dsimp [α,alphaC,k]
    change 3 + q - 2 * (q * (q + 1)) = _
    rw [hqm]
    field_simp [hm'.ne']
    <;> ring
  obtain ⟨US, hUS, CS, hCS, HS⟩ := l94Audit_realScalarCurve hc hc1 hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let UR := Riabc272.bootstrapThreshold Λ q (R1fu287.r1fK c |Λ|)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1
    (by simpa only [R1fu287.r1fK, Riid288.curveK] using Riid288.curveK_pos c hΛ)
  let U := min (min 1 UR) (min US UC)
  let CV := 2 * m * (CS * (1 + A * K₀ ^ (1 / 2 : ℝ)) * K₀ ^ (-((3 / 2 - α) / (q + 2))))
  let CU := CS * (1 + A)
  have hCV : 0 < CV := by dsimp [CV]; positivity
  have hCU : 0 < CU := by dsimp [CU]; positivity
  let IV := CV ^ 2 * K ^ (2 * ρ + 1) / (2 * ρ + 1)
  let IU := CU ^ 2 / k
  have hIV : 0 ≤ IV := by dsimp only [IV]; positivity
  have hIU : 0 ≤ IU := by dsimp only [IU]; positivity
  let C := CV + CU + IV + IU
  refine ⟨U, lt_min (lt_min one_pos hUR) (lt_min hUS hUC), C, by dsimp only [C]; positivity, ?_⟩
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde E RI D hSol hData p hp a b V S θC φC φa w ψ
  let χ := l94Audit_realChartDiffeomorphism hm' 1
  let R := regionII c Λ uIn
  let j := fun W : ℝ => 2 * m * |W| ^ (2 * m - 1)
  have hcut : |uIn| ≤ UR := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1,(min_le_left (min 1 UR) (min US UC)).trans (min_le_right 1 UR)]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hsolRI := Model2.isDoubleNullSolution_mono hSol subset_union_left hRI
  have huS : uIn ∈ Ico (-US) 0 := ⟨by
    linarith only [huIn.1,(min_le_right (min 1 UR) (min US UC)).trans (min_le_left US UC)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by
    linarith only [huIn.1,(min_le_right (min 1 UR) (min US UC)).trans (min_le_right US UC)],huIn.2⟩
  have hcurve := HC uIn huC Ω2 r φ hData
  have hApx := HS uIn huS Ω2 r φ hsolRI hData
  have hP : p ∈ R := hp.1
  obtain ⟨hub, haV, hneg, hvert, hhor, hDiff⟩ := l94Audit_realTriangle hc hc1 hΛ hP
  have hV0 : V < 0 := χ.mapsTo hp.1.2.2.2
  have hboundX (z : ℝ × ℝ) (hz : z ∈ curveC c Λ uIn) : |z.1| ≤ 1 := by
    obtain ⟨hu,_⟩ := Riid288.mem_curveC_iff_vCurve.mp hz
    rw [abs_of_neg hu.2]
    linarith only [hu.1,huIn.1,(min_le_left (min 1 UR) (min US UC)).trans (min_le_left 1 UR)]
  have hCV' : CV ≤ C := by dsimp only [C]; linarith
  have hCU' : CU ≤ C := by dsimp only [C]; linarith
  have hIV' : IV ≤ C := by dsimp only [C]; linarith
  have hIU' : IU ≤ C := by dsimp only [C]; linarith
  have haeq : a p.1 = -(K * |p.1| ^ β) := l94Audit_realChartCurve hcn hc1 hΛ hp.1.2.1
  by_cases hlt : a p.1 < V
  · have hUD := hDiff hlt
    have hsub : regionIIBoot c Λ uIn p.1 p.2 ⊆ E := Bulk.sourceBoot_subset hcn hΛ hTilde hp
    have hmapB : MapsTo w S (regionIIBoot c Λ uIn p.1 p.2) := by
      rintro Q ⟨z,hz,rfl⟩
      have hvz : z.2 < 0 := hz.1.2.2.2
      change (z.1,inverseVChart m (l94VChart m z.2)) ∈ _
      rw [χ.leftInvOn hvz]
      rw [regionIIUVRect_eq_sourceSet] at hz
      exact hz
    have hmapR : MapsTo w S R := fun z hz => (hmapB hz).1
    have hmapD : MapsTo w S D := fun z hz => Or.inr (hsub (hmapB hz))
    have Hf := realFluxPartials hUD (fun z hz => (hneg z hz).2) hmapD
      (hSol.2.2.2.2.1.differentiableOn (by norm_num))
    have Ha := realFluxPartials hUD (fun z hz => (hneg z hz).2) hmapR
      (hApx.1.differentiableOn one_ne_zero)
    have hw : ContDiffOn ℝ 1 w S := contDiffOn_fst.prodMk
      (((l94Audit_inverseSmooth m).of_le (by simp)).comp contDiffOn_snd (fun q hq => (hneg q hq).2))
    have hf : ContDiffOn ℝ 1 (φ ∘ w) S := (hSol.2.2.2.2.1.of_le (by norm_num)).comp hw hmapD
    have hfa := hApx.1.comp hw hmapR
    have hψ : ContDiffOn ℝ 1 ψ S := hf.sub hfa
    have hboundary (z : ℝ × ℝ) (hz : z ∈ S) (hCz : w z ∈ curveC c Λ uIn) :
        partialU S ψ z = partialU RI φ (w z) - partialU R φa (w z) ∧
        partialV S ψ z = j z.2 * (partialV RI φ (w z) - partialV R φa (w z)) := by
      have hpRI := (hcurve (w z) hCz).1
      have hrestrict := XiOde.partials_restrict subset_union_left (hRI _ hpRI)
        (hSol.2.2.2.2.1.differentiableOn (by norm_num) _ (hmapD hz))
      have hU := partialU_sub (hUD z hz) (hf.differentiableOn one_ne_zero z hz) (hfa.differentiableOn one_ne_zero z hz)
      have hV := partialV_sub (hUD z hz) (hf.differentiableOn one_ne_zero z hz) (hfa.differentiableOn one_ne_zero z hz)
      constructor
      · calc
          partialU S ψ z = partialU S (φ ∘ w) z - partialU S (φa ∘ w) z := hU
          _ = partialU RI φ (w z) - partialU R φa (w z) :=
            congrArg₂ (· - ·) ((Hf z hz).1.trans hrestrict.1.symm) (Ha z hz).1
      · calc
          partialV S ψ z = partialV S (φ ∘ w) z - partialV S (φa ∘ w) z := hV
          _ = j z.2 * partialV RI φ (w z) - j z.2 * partialV R φa (w z) :=
            congrArg₂ (· - ·) ((Hf z hz).2.trans (congrArg (j z.2 * ·) hrestrict.2.symm)) (Ha z hz).2
          _ = _ := (mul_sub _ _ _).symm
    have hVert : MapsTo (fun W => (b W,W)) (Icc (a p.1) V) S := fun W hW =>
      (hhor W hW).2.2 _ ⟨(hhor W hW).1,le_rfl⟩
    have hHor : MapsTo (fun t => (t,a t)) (Icc p.1 (b V)) S := fun t ht =>
      (hvert t ht).2.2 _ ⟨le_rfl,(hvert t ht).2.1⟩
    have hptV (W : ℝ) (hW : W ∈ Icc (a p.1) V) : |partialV S ψ (b W,W)| ≤ CV * |W| ^ ρ := by
      have hz := hVert hW
      have hW0 := (hneg _ hz).2
      have hvW := χ.symm.mapsTo hW0
      have htr : w (b W,W) ∈ curveC c Λ uIn := by
        apply Riid288.mem_curveC_iff_vCurve.mpr
        exact ⟨⟨(hmapR hz).1,(hmapR hz).2.1⟩,(Riid288.vCurve_uCurve hq hΛ hvW).symm⟩
      have hs := Eiib299.dvPhi_curveC_bound hc hc1 hΛ hA hData htr (hboundX _ htr)
      have hv := (hApx.2 _ htr).1
      obtain ⟨hh, ht⟩ := Riid288.mem_curveC_iff_vCurve.mp htr
      have huPow : |(w (b W,W)).1| ^ (3 / 2 - α) =
          K₀ ^ (-((3 / 2 - α) / (q + 2))) * |(w (b W,W)).2| ^ ((3 / 2 - α) / (q + 2)) := by
        have heq : |(w (b W,W)).1| = K₀ ^ (-(1 / (q + 2))) * |(w (b W,W)).2| ^ (1 / (q + 2)) := by
          change |uCurve c Λ (inverseVChart m W)| = _
          rw [Riid288.uCurve_eq hq hΛ,abs_neg,abs_of_nonneg (by positivity)]
        rw [heq,Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK₀.le,
          ← Real.rpow_mul (abs_nonneg (w (b W,W)).2)]
        congr 1 <;> congr 1 <;> ring
      have hwPow : |inverseVChart m W| ^ e = |W| ^ (2 * m * e) := by
        rw [inverseVChart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg W) _), ← Real.rpow_mul (abs_nonneg W)]
      rw [(hboundary _ hz htr).2, abs_mul, abs_of_nonneg (by dsimp [j]; positivity), abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hCS.le) (Real.rpow_nonneg (abs_nonneg _) _))) (by dsimp [j]; positivity)).trans_eq ?_
      have hu0 := abs_pos.mpr hh.2.ne
      have hv0 := abs_pos.mpr hvW.ne
      calc
        _ = j W * (CS * (1 + A * K₀ ^ (1 / 2 : ℝ)) *
              (|(w (b W,W)).1| ^ (-(1 / 2 : ℝ)) * |(w (b W,W)).1| ^ (2 - α)) *
              |(w (b W,W)).2| ^ (-(1 / 2 : ℝ))) := by dsimp only [K₀]; ring
        _ = CV * |W| ^ ρ := by
          rw [← Real.rpow_add hu0, show -(1 / 2 : ℝ) + (2 - α) = 3 / 2 - α by ring, huPow]
          have he : |(w (b W,W)).2| ^ ((3 / 2 - α) / (q + 2)) * |(w (b W,W)).2| ^ (-(1 / 2 : ℝ)) =
              |W| ^ (2 * m * e) := by
            rw [← Real.rpow_add hv0]
            exact hwPow
          dsimp only [j,CV]
          rw [← hpowV, Real.rpow_add (abs_pos.mpr hW0.ne), ← he]
          ring
    have hptU (t : ℝ) (ht : t ∈ Icc p.1 (b V)) : |partialU S ψ (t,a t)| ≤ CU * |t| ^ (1 - α) := by
      have hz := hHor ht
      have ht0 := (hneg _ hz).1
      have hv := vCurve_neg_of_neg hcn hΛ ht0
      have htEq : w (t,a t) = (t,vCurve c Λ t) := Prod.ext rfl (χ.leftInvOn hv)
      have htr : w (t,a t) ∈ curveC c Λ uIn := by
        rw [htEq]
        exact Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1.trans ht.1,ht0⟩,rfl⟩
      have h2 := (hcurve _ htr).1.2.2.1
      rw [htEq] at h2
      have hq2 : |(w (t,a t)).2| ≤ |(w (t,a t)).1| := by rw [htEq,abs_of_neg hv,abs_of_neg ht0]; linarith
      rw [(hboundary _ hz htr).1]
      exact Eiib299.duPsi_uv_curveC_bound hc hc1 hΛ hA hCS.le hData htr (hboundX _ htr) hq2 (hApx.2 _ htr).2
    have hbV : b V < 0 := (hneg _ (hVert ⟨haV,le_rfl⟩)).1
    have haC : ContinuousOn a (Icc p.1 (b V)) := by
      have hg : ContinuousOn (fun t => -(K * |t| ^ β)) (Icc p.1 (b V)) := by
        have hβ : 0 < β := by dsimp [β,α,alphaC]; nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
        exact (SmallB151.continuous_negPow hβ.le).continuousOn
      exact hg.congr (fun t ht => l94Audit_realChartCurve hcn hc1 hΛ (ht.2.trans_lt hbV))
    have hbC : ContinuousOn b (Icc (a p.1) V) := by
      have huC : Continuous (uCurve c Λ) := by
        unfold uCurve
        exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by unfold alphaC; positivity)))).neg
      exact huC.continuousOn.comp (l94Audit_inverseSmooth m).continuousOn (fun W hW => mem_univ _)
        |>.mono (fun W hW => hW.2.trans_lt hV0)
    have hUv := (contDiffOn_partialU (n := 0) hψ hUD).continuousOn
    have hVv := (contDiffOn_partialV (n := 0) hψ hUD).continuousOn
    have hVint := realFluxPower (q := 0) haV hV0 (by positivity : 0 < 0 + 2 * ρ + 1)
      (hVv.comp (hbC.prodMk continuousOn_id) hVert) hptV
    have hUint := realFluxPower (q := q) (p := 1 - α) hub hbV
      (by convert hk using 1; rw [← hpowU]; ring)
      (hUv.comp (continuousOn_id.prodMk haC) hHor) hptU
    have hVeq : |a p.1| ^ (2 * ρ + 1) = K ^ (2 * ρ + 1) * |p.1| ^ g := by
      rw [haeq,abs_neg,abs_of_nonneg (by positivity),Real.mul_rpow hK.le (by positivity),
        ← Real.rpow_mul (abs_nonneg p.1),hpowInt]
    have hV' : (∫ W in a p.1..V, partialV S ψ (b W,W) ^ 2) ≤ IV * |p.1| ^ g := by
      have H : (∫ W in a p.1..V, partialV S ψ (b W,W) ^ 2) ≤
          CV ^ 2 * |a p.1| ^ (2 * ρ + 1) / (2 * ρ + 1) := by
        simpa only [Real.rpow_zero,one_mul,zero_add,Function.comp_apply,id_eq] using hVint
      exact H.trans_eq (by rw [hVeq]; dsimp only [IV]; ring)
    have hU' : (∫ t in p.1..b V, |t| ^ q * partialU S ψ (t,a t) ^ 2) ≤ IU * |p.1| ^ k := by
      have he : q + 2 * (1 - α) + 1 = k := by rw [← hpowU]; ring
      rw [he] at hUint
      exact hUint.trans_eq (by dsimp only [IU]; ring)
    exact ⟨fun W hW => (hptV W hW).trans (mul_le_mul_of_nonneg_right hCV' (by positivity)),
      hV'.trans (mul_le_mul_of_nonneg_right hIV' (by positivity)),
      fun t ht => (hptU t ht).trans (mul_le_mul_of_nonneg_right hCU' (by positivity)),
      hU'.trans (mul_le_mul_of_nonneg_right hIU' (by positivity)), hpowU⟩
  · have he : a p.1 = V := le_antisymm haV (le_of_not_gt hlt)
    have hv := hp.1.2.2.2
    have hvcneg := vCurve_neg_of_neg hcn hΛ hp.1.2.1
    have hvc : vCurve c Λ p.1 = p.2 := χ.strictMonoOn.injOn hvcneg hv he
    have hb' : b V = p.1 := by
      dsimp [b,V]
      rw [χ.leftInvOn hv, ← hvc, Riid288.uCurve_vCurve hq hΛ hp.1.2.1]
    have hSsub : S ⊆ {(p.1,V)} := by
      rintro z ⟨x,hx,rfl⟩
      have hh : uCurve c Λ p.2 = p.1 := by rw [← hvc, Riid288.uCurve_vCurve hq hΛ hp.1.2.1]
      rw [regionIIUVRect_eq_sourceSet, hh] at hx
      have h₁ := le_antisymm hx.2.2.1 hx.2.1
      have h₂ : x.2 = p.2 := by
        apply le_antisymm hx.2.2.2
        have hvx : vCurve c Λ x.1 ≤ x.2 := hx.1.2.2.1
        rwa [h₁,hvc] at hvx
      simp [h₁,h₂,V]
    have hd0 (z : ℝ × ℝ) : fderivWithin ℝ ψ S z = 0 := by
      apply fderivWithin_zero_of_not_accPt
      intro hz
      exact (Set.Infinite.of_accPt hz) ((finite_singleton _).subset hSsub)
    refine ⟨?_,?_,?_,?_,hpowU⟩
    · intro W hW
      simp only [partialV,hd0,zero_apply,abs_zero]
      positivity
    · rw [he,intervalIntegral.integral_same]
      positivity
    · intro t ht
      simp only [partialU,hd0,zero_apply,abs_zero]
      positivity
    · rw [hb',intervalIntegral.integral_same]
      positivity

end CriticalCollapse.NonColl
