module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalJets
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenObstruction
public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedWeights

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull FirstStripFrozen
open scoped Topology

set_option autoImplicit false

/-- Iterated within-domain derivatives agree on any relatively open
restriction. The ambient carrier may have a boundary at the evaluation
point, including the outer edge of the first strip. -/
theorem mainNoncollapsing_outgoingJets_openRestriction
    {S G : Set (ℝ × ℝ)} (hG : IsOpen G) (f : ℝ × ℝ → ℝ) (j : ℕ) :
    EqOn ((partialV (S ∩ G))^[j] f) ((partialV S)^[j] f) (S ∩ G) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', partialV_congr ih hp]
    unfold partialV
    rw [fderivWithin_inter (hG.mem_nhds hp.2)]

/-- The same relative-open restriction preserves the cubic renormalized
derivative and its first outgoing derivative. This covers both strict
sides of the seam, with no open-domain assumption at the outer edge. -/
theorem mainNoncollapsing_weightedJets_openRestriction
    {S G : Set (ℝ × ℝ)} (hG : IsOpen G) {H : ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hEq : EqOn f g (S ∩ G)) :
    EqOn (dVh3 (S ∩ G) H f) (dVh3 S H g) (S ∩ G) ∧
      EqOn (dVh4 (S ∩ G) H f) (dVh4 S H g) (S ∩ G) := by
  have hj (j : ℕ) := (mainNoncollapsing_outgoingJetCongr hEq j).trans
    (mainNoncollapsing_outgoingJets_openRestriction hG g j)
  have h₁ (p : ℝ × ℝ) (hp : p ∈ S ∩ G) := hj 1 hp
  have h₂ (p : ℝ × ℝ) (hp : p ∈ S ∩ G) := hj 2 hp
  have h₃ (p : ℝ × ℝ) (hp : p ∈ S ∩ G) := hj 3 hp
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h₁ h₂ h₃
  have hc : EqOn (dVh3 (S ∩ G) H f) (dVh3 S H g) (S ∩ G) := by
    intro p hp
    unfold dVh3
    rw [h₁ p hp, h₂ p hp, h₃ p hp]
  refine ⟨hc, fun p hp => ?_⟩
  unfold dVh4
  rw [partialV_congr hc hp]
  unfold partialV
  rw [fderivWithin_inter (hG.mem_nhds hp.2)]

/-- The image of either strict outgoing side is the corresponding
relatively open subset of the whole image when the chart is increasing.
The derivative restrictions therefore retain the other closed edges. -/
theorem mainNoncollapsing_outgoingImageSides
    {I : Set ℝ} {χ : ℝ → ℝ} {S : Set (ℝ × ℝ)} {b : ℝ}
    (hχ : StrictMonoOn χ I) (hb : b ∈ I) (hS : MapsTo Prod.snd S I) :
    let F := fun p : ℝ × ℝ => (p.1, χ p.2)
    let T := F '' S
    F '' (S ∩ Prod.snd ⁻¹' Iio b) = T ∩ Prod.snd ⁻¹' Iio (χ b) ∧
      F '' (S ∩ Prod.snd ⁻¹' Ioi b) = T ∩ Prod.snd ⁻¹' Ioi (χ b) := by
  intro F T
  constructor
  · ext q
    constructor
    · rintro ⟨p,⟨hp, hp'⟩,rfl⟩
      exact ⟨mem_image_of_mem F hp, hχ (hS hp) hb hp'⟩
    · rintro ⟨⟨p,hp,rfl⟩,hp'⟩
      exact ⟨p,⟨hp,(hχ.lt_iff_lt (hS hp) hb).mp hp'⟩,rfl⟩
  · ext q
    constructor
    · rintro ⟨p,⟨hp, hp'⟩,rfl⟩
      exact ⟨mem_image_of_mem F hp, hχ hb (hS hp) hp'⟩
    · rintro ⟨⟨p,hp,rfl⟩,hp'⟩
      exact ⟨p,⟨hp,(hχ.lt_iff_lt hb (hS hp)).mp hp'⟩,rfl⟩

/-- On one smooth side, the third and fourth frozen renormalized
derivatives are the corresponding iterates of the weighted outgoing
operator. The anomaly uses its ordinary derivatives at the endpoints. -/
theorem mainNoncollapsing_renormalizedIterates
    {S : Set (ℝ × ℝ)} {H : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S)
    (hH : ∀ p ∈ S, DifferentiableAt ℝ H p.2)
    (hH' : ∀ p ∈ S, DifferentiableAt ℝ (deriv H) p.2)
    (hf : ContDiffOn ℝ 3 f S) :
    let D := fun F (p : ℝ × ℝ) => Real.exp (-H p.2) * partialV S F p
    EqOn (D^[3] f) (dVh3 S H f) S ∧ EqOn (D^[4] f) (dVh4 S H f) S := by
  intro D
  let A := fun p : ℝ × ℝ => Real.exp (-H p.2)
  let A2 := fun p : ℝ × ℝ => Real.exp (-2 * H p.2)
  let H1 := fun p : ℝ × ℝ => deriv H p.2
  let f1 := partialV S f
  let f2 := partialV S f1
  have hf1 : ContDiffOn ℝ 2 f1 S := contDiffOn_partialV hf hS
  have hf2 : ContDiffOn ℝ 1 f2 S := contDiffOn_partialV hf1 hS
  have hA (p : ℝ × ℝ) (hp : p ∈ S) : HasDerivAt (fun x => Real.exp (-H x))
      (-Real.exp (-H p.2) * deriv H p.2) p.2 := by
    convert ((hH p hp).hasDerivAt.neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hA2 (p : ℝ × ℝ) (hp : p ∈ S) : HasDerivAt (fun x => Real.exp (-2 * H x))
      (-2 * Real.exp (-2 * H p.2) * deriv H p.2) p.2 := by
    convert ((hH p hp).hasDerivAt.const_mul (-2)).exp using 1
    ring
  have liftDerivative {G : ℝ → ℝ} {z : ℝ × ℝ} {k : ℝ} (hz : z ∈ S)
      (h : HasDerivAt G k z.2) :
      DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => G q.2) S z ∧
        partialV S (fun q : ℝ × ℝ => G q.2) z = k := by
    have hSnd : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd
    have hF := (h.comp_hasFDerivAt z hSnd).hasFDerivWithinAt (s := S)
    change HasFDerivWithinAt (fun q : ℝ × ℝ => G q.2)
      (k • ContinuousLinearMap.snd ℝ ℝ ℝ) S z at hF
    exact ⟨hF.differentiableWithinAt, by
      rw [partialV, hF.fderivWithin (hS z hz)]
      simp⟩
  have hSq (p : ℝ × ℝ) : A p * A p = A2 p := by
    dsimp [A,A2]
    rw [← Real.exp_add]
    congr 1
    ring
  have hCube (p : ℝ × ℝ) : A p * A2 p = Real.exp (-3 * H p.2) := by
    dsimp [A,A2]
    rw [← Real.exp_add]
    congr 1
    ring
  have hSecond : EqOn (D (D f)) (fun p => A2 p * (f2 p - H1 p * f1 p)) S := by
    intro p hp
    have ⟨hDiffer,hJet⟩ := liftDerivative hp (hA p hp)
    change A p * partialV S (fun q => A q * f1 q) p = _
    change DifferentiableWithinAt ℝ A S p at hDiffer
    change partialV S A p = -A p * deriv H p.2 at hJet
    rw [partialV_mul (hS p hp) hDiffer (hf1.differentiableOn (by norm_num) p hp),hJet]
    change A p * (-A p * deriv H p.2 * f1 p + A p * f2 p) = A2 p * (f2 p - H1 p * f1 p)
    rw [← hSq p]
    dsimp only [H1]
    ring
  have hThird : EqOn (D (D (D f))) (dVh3 S H f) S := by
    intro p hp
    have ⟨hD2,hJet2⟩ := liftDerivative hp (hA2 p hp)
    have ⟨hD1,hJet1⟩ := liftDerivative hp (hH' p hp).hasDerivAt
    have hd₁ := hf1.differentiableOn (by norm_num) p hp
    have hd₂ := hf2.differentiableOn (by norm_num) p hp
    change A p * partialV S (D (D f)) p = _
    change DifferentiableWithinAt ℝ A2 S p at hD2
    change partialV S A2 p = -2 * A2 p * deriv H p.2 at hJet2
    change DifferentiableWithinAt ℝ H1 S p at hD1
    change partialV S H1 p = deriv (deriv H) p.2 at hJet1
    rw [partialV_congr hSecond hp]
    change A p * partialV S (fun q => A2 q * (f2 - H1 * f1) q) p = _
    rw [partialV_mul (hS p hp) hD2 (hd₂.sub (hD1.mul hd₁))]
    change A p * (partialV S A2 p * (f2 p - H1 p * f1 p) +
      A2 p * partialV S (fun q => f2 q - (H1 * f1) q) p) = _
    rw [partialV_sub (hS p hp) hd₂ (hD1.mul hd₁)]
    change A p * (partialV S A2 p * (f2 p - H1 p * f1 p) +
      A2 p * (partialV S f2 p - partialV S (fun q => H1 q * f1 q) p)) = _
    rw [partialV_mul (hS p hp) hD1 hd₁, hJet2, hJet1]
    unfold dVh3
    rw [← hCube]
    change A p * (-2 * A2 p * deriv H p.2 * (f2 p - H1 p * f1 p) +
      A2 p * (partialV S f2 p - (deriv (deriv H) p.2 * f1 p + H1 p * f2 p))) = _
    dsimp only [f1,f2,H1]
    ring
  have hFourth : EqOn (D (D (D (D f)))) (dVh4 S H f) S := by
    intro p hp
    change A p * partialV S (D (D (D f))) p = _
    rw [partialV_congr hThird hp]
    rfl
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
    And.intro hThird hFourth

/-- A positive outgoing Jacobian transports each weighted derivative to
one ordinary derivative in the image. This formulation permits a
closed outer edge in both carriers. -/
theorem mainNoncollapsing_renormalizedChartJets
    {S T : Set (ℝ × ℝ)} {I : Set ℝ} {χ H : ℝ → ℝ}
    {f g : ℝ × ℝ → ℝ} (j : ℕ)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hI : MapsTo Prod.snd S I)
    (hχ : ∀ V ∈ I, HasDerivWithinAt χ (Real.exp (H V)) I V)
    (hg : ContDiffOn ℝ j g T)
    (hF : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) S T)
    (he : EqOn (fun p : ℝ × ℝ => g (p.1,χ p.2)) f S) :
    let D := fun F (p : ℝ × ℝ) => Real.exp (-H p.2) * partialV S F p
    EqOn (fun p : ℝ × ℝ => ((partialV T)^[j] g) (p.1,χ p.2)) (D^[j] f) S := by
  intro D
  induction j generalizing f g with
  | zero => exact he
  | succ j ih =>
    have hReg : ContDiffOn ℝ j (partialV T g) T :=
      Calc.contDiffOn_partialV hT hg
    have hgD := hg.differentiableOn (by exact_mod_cast Nat.succ_ne_zero j)
    have hFirst : EqOn (fun p : ℝ × ℝ => partialV T g (p.1,χ p.2)) (D f) S := by
      intro p hp
      have hd := ((hχ _ (hI hp)).hasFDerivWithinAt.comp p
        hasFDerivWithinAt_snd hI)
      have hFder := hasFDerivWithinAt_fst.prodMk hd
      have hComp := ((hgD _ (hF hp)).hasFDerivWithinAt.comp p hFder hF)
      have hPartial : partialV S (fun p : ℝ × ℝ => g (p.1,χ p.2)) p =
          Real.exp (H p.2) * partialV T g (p.1,χ p.2) := by
        have hLinear := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
          (hComp.fderivWithin (hS p hp))
        have hLinear' : partialV S (fun p : ℝ × ℝ => g (p.1,χ p.2)) p =
            fderivWithin ℝ g T (p.1,χ p.2) (0,Real.exp (H p.2)) := by
          simpa [partialV,Function.comp_def] using hLinear
        rw [hLinear']
        unfold partialV
        rw [show ((0 : ℝ),Real.exp (H p.2)) = Real.exp (H p.2) • ((0 : ℝ),(1 : ℝ)) by simp,
          ContinuousLinearMap.map_smul, smul_eq_mul]
      change _ = Real.exp (-H p.2) * partialV S f p
      rw [← partialV_congr he hp,hPartial,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    simpa only [Function.iterate_succ_apply] using ih hReg hFirst

/-- Away from the cutoff label the frozen anomaly is ordinarily smooth,
even at the outer edge of the first strip. On its active branch it reads
the background along an open interval of negative paper labels. -/
theorem mainNoncollapsing_anomaly_contDiffAt
    {c Λ a ε W : ℝ} {r : ℝ × ℝ → ℝ}
    (hW : W < 0) (ha : a ≤ uEpsVal ε)
    (hCover : CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = B0.b0D a)
    (hD : UniqueDiffOn ℝ (B0.b0D a)) (hr : ContDiffOn ℝ 4 r (B0.b0D a))
    (hSlope : ∀ p ∈ B0.b0D a, 0 < partialV (B0.b0D a) r p) :
    let m := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
    let v := fun w : ℝ => -|w| ^ (2 * m)
    uEpsVal ε ≠ v W → ContDiffAt ℝ 3 (hHatFn c Λ a ε r) W := by
  intro m v hSide
  let t := uEpsVal ε
  let J := Ioo t 0
  have hv : ContDiffAt ℝ 3 v W :=
    ((Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hW.ne).ne').comp W
      (contDiffAt_id.abs hW.ne)).neg
  have hvNeg : v W < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hW.ne) _)
  rcases lt_or_gt_of_ne hSide with hRight | hLeft
  · have hMap : MapsTo (fun w : ℝ => (t,w)) J (B0.b0D a) :=
      fun _ hw => ⟨ha,hw.1.le,hw.2⟩
    let slope := fun w : ℝ => 2 * partialV (B0.b0D a) r (t,w)
    have hReg : ContDiffOn ℝ 3 slope J :=
      contDiffOn_const.mul ((Calc.contDiffOn_partialV hD hr).comp (by fun_prop) hMap)
    have hLog : ContDiffOn ℝ 3 (fun w => Real.log (slope w)) J :=
      hReg.log (fun w hw => (mul_pos (by norm_num) (hSlope _ (hMap hw))).ne')
    have hAt := ((hLog (v W) ⟨hRight,hvNeg⟩).contDiffAt
      (isOpen_Ioo.mem_nhds (show v W ∈ J from ⟨hRight,hvNeg⟩))).comp W hv
    apply (contDiffAt_const.mul hAt).congr_of_eventuallyEq
    filter_upwards [hv.continuousAt.eventually (Ioi_mem_nhds hRight)] with w hw
    change (if t < v w then ε * (2-ε) * Real.log
        (2 * partialV (CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a) r (t,v w))
      else 0) = ε * (2-ε) * Real.log (slope (v w))
    rw [ite_eq_left hw,hCover]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hv.continuousAt.eventually (Iio_mem_nhds hLeft)] with w hw
    change (if t < v w then _ else 0) = 0
    exact ite_eq_right (not_lt_of_ge hw.le)

/-- Each high first-strip weight in the corrected coordinate is bounded
by its frozen power-coordinate counterpart with one uniform factor. -/
theorem mainNoncollapsing_firstStripHighWeights
    {a m N u V W uc : ℝ} (hm : 3 ≤ m) (hmN : m ≤ N) (hu : 0 ≤ u)
    (hWl : (1/2 : ℝ) * |V| ≤ |W|) (hWh : |W| ≤ 2 * |V|) :
    let K := (2 : ℝ) ^ (2*N)
    (u ^ (3*a+4) + u ^ (a+2) * |W| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) + |W| ^ (2*m-3) ≤
      K * (u ^ (3*a+4) + u ^ (a+2) * |V| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) + |V| ^ (2*m-3))) ∧
    (u ^ (3*a+3) + |W| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) + |W| ^ (m-3) * u ^ (-(1/2) : ℝ) ≤
      K * (u ^ (3*a+3) + |V| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) + |V| ^ (m-3) * u ^ (-(1/2) : ℝ))) ∧
    (u ^ (4*a+5) + u ^ (a+2) * |W| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) + |W| ^ (m-3) ≤
      K * (u ^ (4*a+5) + u ^ (a+2) * |V| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) + |V| ^ (m-3))) := by
  intro K
  have hn : 0 ≤ 2 * N := by linarith
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) hn
  have hPower {k : ℝ} (hk : 0 ≤ k) (hkN : k ≤ 2 * N) : |W| ^ k ≤ K * |V| ^ k :=
    (RrChainD.rr64b1_correctedWeight hk hkN hWl hWh).2
  have h₂ := hPower (k := m-2) (by linarith) (by linarith)
  have h₃ := hPower (k := m-3) (by linarith) (by linarith)
  have h₂m := hPower (k := 2*m-3) (by linarith) (by linarith)
  have hMix : u ^ (a+2) * |W| ^ (m-2) * |uc| ^ (-(1/2) : ℝ) ≤
      K * (u ^ (a+2) * |V| ^ (m-2) * |uc| ^ (-(1/2) : ℝ)) := by
    calc
      _ ≤ u ^ (a+2) * (K * |V| ^ (m-2)) * |uc| ^ (-(1/2) : ℝ) := by gcongr
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · rw [mul_add,mul_add]
    exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hK) hMix) h₂m
  · rw [mul_add,mul_add]
    refine add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hK) ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (by positivity)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  · rw [mul_add,mul_add]
    exact add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hK) hMix) h₃

/-- The audited epsilon cap keeps all high first-strip exponents
nonnegative and uniformly bounded by the background index. -/
theorem mainNoncollapsing_firstStripIndexBounds {n : ℕ} (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1 / (200 * (n : ℝ)^2)) :
    let m : ℝ := 1 / (2 * (1 - ((1-ε) * Elem.b0c n)^2))
    3 ≤ m ∧ m ≤ (n : ℝ) := by
  intro m
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hε1 : ε ≤ 1/100 := by
    have h : (1 : ℝ) / (200 * (n : ℝ)^2) ≤ 1 / 100 :=
      (div_le_div_iff₀ (show 0 < 200 * (n : ℝ)^2 by positivity)
        (by norm_num : (0 : ℝ) < 100)).mpr (by nlinarith [sq_nonneg ((n : ℝ)-1)])
    exact he.trans h
  have hBase := (Elem.b0Par_c_sq_mem n hn).1
  have hSq : (99/100 : ℝ)^2 ≤ (1-ε)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hSqUpper : (1-ε)^2 ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have hUpper : ((1-ε) * Elem.b0c n)^2 ≤ Elem.b0c n ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hSqUpper
  have hLower : (5/6 : ℝ) ≤ ((1-ε) * Elem.b0c n)^2 := by
    rw [mul_pow]
    calc
      _ ≤ (99/100 : ℝ)^2 * (7/8) := by norm_num
      _ ≤ _ := mul_le_mul hSq hBase.1 (by norm_num) (sq_nonneg _)
  have hDen : 0 < 2 * (1 - ((1-ε) * Elem.b0c n)^2) :=
    mul_pos (by norm_num) (sub_pos.mpr (hUpper.trans_lt hBase.2))
  constructor
  · exact (le_div_iff₀ hDen).mpr (by linarith)
  · apply (div_le_iff₀ hDen).mpr
    have hScale : 2 * (1 - Elem.b0c n ^ 2) * (n : ℝ) = 1 := by
      rw [Elem.b0Par_c_sq n hn]
      field_simp [hn0.ne'] <;> ring
    calc
      _ = 2 * (1 - Elem.b0c n ^ 2) * (n : ℝ) := hScale.symm
      _ ≤ (2 * (1 - ((1-ε) * Elem.b0c n)^2)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hUpper]) hn0.le
      _ = _ := mul_comm _ _

end CriticalCollapse.Cond
