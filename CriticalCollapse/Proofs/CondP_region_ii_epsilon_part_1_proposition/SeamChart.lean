module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.DoubleNull.Reparam
import CriticalCollapse.Proofs.DoubleNull.Calculus
import CriticalCollapse.Proofs.CextO.Locality
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull RrChainB FirstStripCorrected
open scoped Topology

set_option autoImplicit false

/-- Within-domain first derivatives under the integral outgoing chart. The
formula also applies to iterated readings since the partials are totalized. -/
theorem firstStrip_correctedChartPartials {a b : ℝ} {H : ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T) (hJ : MapsTo Prod.snd T (Icc a b)) :
    let χ := renormalizedV H b
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let w := fun y : ℝ × ℝ => (y.1, Function.invFunOn χ (Icc a b) y.2)
    let That := F '' T
    (∀ q ∈ T, w (F q) = q) ∧
    ∀ {f fHat : ℝ × ℝ → ℝ}, EqOn (fHat ∘ F) f T → ∀ q ∈ T,
      partialU That fHat (F q) = partialU T f q ∧
      partialV That fHat (F q) = Real.exp (-H q.2) * partialV T f q := by
  intro χ F w That
  let inv := Function.invFunOn χ (Icc a b)
  let K := Icc (χ a) b
  have hχ : IsIncrDiffeoOn 2 χ inv (Icc a b) K := rrF1ChDef_diffeomorphism hab 1 hH
  let chart : IsNullReparam 2 id id χ inv univ univ (Icc a b) K T That :=
    { hf :=
        { ordConnected := ordConnected_univ
          ordConnected' := ordConnected_univ
          nontrivial := nontrivial_univ
          mapsTo := fun _ _ => mem_univ _
          mapsTo_inv := fun _ _ => mem_univ _
          leftInvOn := fun _ _ => rfl
          rightInvOn := fun _ _ => rfl
          contDiffOn := contDiffOn_id
          contDiffOn_inv := contDiffOn_id
          strictMonoOn := strictMono_id.strictMonoOn _ }
      hg := hχ
      sub := fun q hq => ⟨mem_univ _, hJ hq⟩
      image := rfl }
  have hback : ∀ q ∈ T, w (F q) = q := fun q hq => (chart.mem_image hq).2
  refine ⟨hback, ?_⟩
  intro f fHat heq q hq
  have hqHat : F q ∈ That := mem_image_of_mem F hq
  have hThat : UniqueDiffOn ℝ That := chart.uniqueDiffOn_image (by norm_num) hT
  have hPull : EqOn fHat (f ∘ w) That := by
    rintro _ ⟨p, hp, rfl⟩
    exact (heq hp).trans (congrArg f (hback p hp)).symm
  rw [partialU_congr hPull hqHat, partialV_congr hPull hqHat]
  by_cases hf : DifferentiableWithinAt ℝ f T q
  · have hw := hback q hq
    have hInv : derivWithin inv K (χ q.2) = Real.exp (-H q.2) := by
      rw [rrF1ChDef_inverseDerivative hab hH.continuousOn (hχ.mapsTo (hJ hq))]
      change Real.exp (-H (inv (χ q.2))) = _
      rw [hχ.leftInvOn (hJ hq)]
    have hPartial := (partials_of_reparam chart (k := 1) (by norm_num) hThat hqHat).1
      (h := f) (show DifferentiableWithinAt ℝ f T (w (F q)) by rwa [hw])
    have hRead := hPartial.2
    change partialU That (f ∘ w) (F q) =
        derivWithin id univ q.1 * partialU T f (w (F q)) ∧
      partialV That (f ∘ w) (F q) =
        derivWithin inv K (χ q.2) * partialV T f (w (F q)) at hRead
    simpa only [hw, derivWithin_univ, deriv_id, one_mul, hInv] using hRead
  · have hfHat : ¬DifferentiableWithinAt ℝ (f ∘ w) That (F q) := by
      intro hDiff
      apply hf
      have hComp := (partials_of_reparam chart.symm (k := 1) (by norm_num) hT hq).1
        (h := f ∘ w) hDiff
      exact hComp.1.congr (fun p hp => congrArg f (hback p hp).symm)
        (congrArg f (hback q hq).symm)
    simp [partialU, partialV, fderivWithin_zero_of_not_differentiableWithinAt, hf, hfHat]

/-- The full-strip log-lapse identity, including at an incoming crossing
where the closed left side of the seam consists of a single point. -/
theorem firstStrip_fullChartLogLapse {a b : ℝ} {H : ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T) (hJ : MapsTo Prod.snd T (Icc a b))
    {L : ℝ × ℝ → ℝ} (hL : DifferentiableOn ℝ L T) (hPos : ∀ q ∈ T, 0 < L q) :
    let χ := renormalizedV H b
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let inv := Function.invFunOn χ (Icc a b)
    let LHat := fun y : ℝ × ℝ => L (y.1, inv y.2) * Real.exp (-H (inv y.2))
    ∀ q ∈ T, partialV T (fun p => Real.log (L p)) q =
      Real.exp (H q.2) * partialV (F '' T) (fun p => Real.log (LHat p)) (F q) +
        derivWithin H (Icc a b) q.2 := by
  intro χ F inv LHat q hq
  obtain ⟨hBack, hPartials⟩ := firstStrip_correctedChartPartials hab hH hT hJ
  let ell := fun p => Real.log (L p)
  let clean := fun p : ℝ × ℝ => ell p - H p.2
  have hData : EqOn ((fun p => Real.log (LHat p)) ∘ F) clean T := by
    intro p hp
    have hInv : inv (χ p.2) = p.2 := congrArg Prod.snd (hBack p hp)
    change Real.log (L (p.1, inv (χ p.2)) * Real.exp (-H (inv (χ p.2)))) = clean p
    rw [hInv]
    exact (rrF1ChDef_lapse (P := (1 : ℝ)) (H := H p.2) (hPos p hp)).1
  have hEll : DifferentiableWithinAt ℝ ell T q := (hL q hq).log (hPos q hq).ne'
  have hHd := hH.differentiableOn (by norm_num) q.2 (hJ hq)
  have hDeriv : HasFDerivWithinAt (fun p : ℝ × ℝ => H p.2)
      (derivWithin H (Icc a b) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) T q :=
    hHd.hasDerivWithinAt.comp_hasFDerivWithinAt q hasFDerivWithinAt_snd hJ
  have hCoeff : partialV T (fun p : ℝ × ℝ => H p.2) q = derivWithin H (Icc a b) q.2 := by
    rw [partialV, hDeriv.fderivWithin (hT q hq)]
    simp
  have hClean : partialV T clean q = partialV T ell q - derivWithin H (Icc a b) q.2 := by
    rw [show clean = fun p : ℝ × ℝ => ell p - H p.2 from rfl,
      partialV_sub (hT q hq) hEll hDeriv.differentiableWithinAt, hCoeff]
  rw [(hPartials hData q hq).2, hClean, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]
  ring

/-- The two clean lapse readings in `RIIE1_E` give the first renormalized
lapse bound in the frozen operators with a factor of at most two. -/
theorem firstStrip_frozenFirstLapseBound {a b B W : ℝ} {H H₀ : ℝ → ℝ}
    {T : Set (ℝ × ℝ)} (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T) (hJ : MapsTo Prod.snd T (Icc a b))
    (hH₀ : EqOn H₀ H (Icc a b)) (hSmall : ∀ x ∈ Icc a b, |H x| ≤ Real.log 2)
    {L : ℝ × ℝ → ℝ} (hL : DifferentiableOn ℝ L T) (hPos : ∀ q ∈ T, 0 < L q)
    {q qc : ℝ × ℝ} (hq : q ∈ T) (hqc : qc ∈ T)
    (hClean : |partialV T (fun p => Real.log (L p)) q - derivWithin H (Icc a b) q.2| +
      |partialV T (fun p => Real.log (L p)) qc - derivWithin H (Icc a b) qc.2| ≤ B * W) :
    let ell := fun p : ℝ × ℝ => Real.log (L p) - H₀ p.2
    |dVh1 T H₀ ell q| + |dVh1 T H₀ ell qc| ≤ (2 * B) * W := by
  intro ell
  let χ := renormalizedV H b
  let F := fun p : ℝ × ℝ => (p.1, χ p.2)
  let inv := Function.invFunOn χ (Icc a b)
  let ellHat := fun p : ℝ × ℝ => Real.log (L (p.1, inv p.2) * Real.exp (-H (inv p.2)))
  obtain ⟨hBack, hRead⟩ := firstStrip_correctedChartPartials hab hH hT hJ
  have hEq : EqOn (ellHat ∘ F) ell T := by
    intro p hp
    have hi : inv (χ p.2) = p.2 := congrArg Prod.snd (hBack p hp)
    change Real.log (L (p.1, inv (χ p.2)) * Real.exp (-H (inv (χ p.2)))) = _
    rw [hi, (rrF1ChDef_lapse (P := (1 : ℝ)) (H := H p.2) (hPos p hp)).1]
    exact congrArg (Real.log (L p) - ·) (hH₀ (hJ hp)).symm
  have hConversion (p : ℝ × ℝ) (hp : p ∈ T) :
      dVh1 T H₀ ell p = Real.exp (-H p.2) *
        (partialV T (fun y => Real.log (L y)) p - derivWithin H (Icc a b) p.2) := by
    have hIdent := firstStrip_fullChartLogLapse hab hH hT hJ hL hPos p hp
    change _ = Real.exp (H p.2) * partialV (F '' T) ellHat (F p) + _ at hIdent
    unfold dVh1
    rw [hH₀ (hJ hp), ← (hRead hEq p hp).2, hIdent, add_sub_cancel_right, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hWeight (p : ℝ × ℝ) (hp : p ∈ T) (x : ℝ) : |Real.exp (-H p.2) * x| ≤ 2 * |x| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (rrF1ChDef_jacobianBounds (by simpa only [abs_neg] using hSmall p.2 (hJ hp))).2 (abs_nonneg _)
  rw [hConversion q hq, hConversion qc hqc]
  calc
    _ ≤ _ := add_le_add (hWeight q hq _) (hWeight qc hqc _)
    _ ≤ (2 * B) * W := by linarith only [mul_le_mul_of_nonneg_left hClean (by norm_num : (0 : ℝ) ≤ 2)]

/-- Each iterate of the weighted partial on the original strip pulls back the
corresponding outgoing derivative in the corrected chart. -/
theorem firstStrip_correctedChartOutgoingIterates {a b : ℝ} {H H₀ : ℝ → ℝ}
    {T : Set (ℝ × ℝ)} (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T) (hJ : MapsTo Prod.snd T (Icc a b))
    (hH₀ : EqOn H₀ H (Icc a b)) {f fHat : ℝ × ℝ → ℝ} :
    let F := fun q : ℝ × ℝ => (q.1, renormalizedV H b q.2)
    EqOn (fHat ∘ F) f T → ∀ j : ℕ, ∀ q ∈ T,
      ((partialV (F '' T))^[j]) fHat (F q) =
        ((FirstStripCorrected.dVh1 T H₀)^[j]) f q := by
  intro F hData j
  obtain ⟨_, hRead⟩ := firstStrip_correctedChartPartials hab hH hT hJ
  induction j with
  | zero => exact fun q hq => hData hq
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [(hRead (f := ((FirstStripCorrected.dVh1 T H₀)^[j]) f)
      (fHat := ((partialV (F '' T))^[j]) fHat) (fun p hp => ih p hp) q hq).2]
    simp only [FirstStripCorrected.dVh1, hH₀ (hJ hq)]

private theorem partialV_coefficient {T : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    {A : ℝ → ℝ} {a : ℝ} (hq : UniqueDiffWithinAt ℝ T q) (hd : HasDerivAt A a q.2) :
    partialV T (fun p : ℝ × ℝ => A p.2) q = a := by
  have h : HasFDerivWithinAt (fun p : ℝ × ℝ => A p.2)
      (a • ContinuousLinearMap.snd ℝ ℝ ℝ) T q :=
    hd.hasDerivWithinAt (s := univ) |>.comp_hasFDerivWithinAt q
      hasFDerivWithinAt_snd (fun _ _ => mem_univ _)
  rw [partialV_eq_of_hasFDerivWithinAt h hq]
  simp

private theorem firstStrip_frozenSecond_iterate {T : Set (ℝ × ℝ)} {H : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hT : UniqueDiffOn ℝ T) (hq : q ∈ T)
    (hH : DifferentiableAt ℝ H q.2) (hf : ContDiffOn ℝ 2 f T) :
    dVh1 T H (dVh1 T H f) q = dVh2 T H f q := by
  let G := fun x => Real.exp (-H x)
  have hG : HasDerivAt G (-deriv H q.2 * G q.2) q.2 := by
    simpa only [G, Pi.neg_apply, mul_comm] using hH.hasDerivAt.neg.exp
  have hG₂ : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => G p.2) T q :=
    (hG.differentiableAt.comp q differentiableAt_snd).differentiableWithinAt
  have hf₁ := (contDiffOn_partialV (n := 1) hf hT).differentiableOn (by norm_num) q hq
  have hGv := partialV_coefficient (hT q hq) hG
  have hExp : Real.exp (-2 * H q.2) = G q.2 * G q.2 := by
    rw [← Real.exp_add]
    congr 1
    ring
  change G q.2 * partialV T (fun p => G p.2 * partialV T f p) q = _
  rw [partialV_mul (hT q hq) hG₂ hf₁, hGv, dVh2, hExp]
  ring

/-- The explicit frozen second through fourth derivatives agree off the seam
with the iterated weighted partial, including at a boundary of `T`. -/
theorem firstStrip_frozenOutgoingIterates {T : Set (ℝ × ℝ)} {O : Set ℝ} {H : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} (hT : UniqueDiffOn ℝ T) (hO : IsOpen O)
    (hH : ContDiffOn ℝ 3 H O) (hf : ContDiffOn ℝ 3 f T) {q : ℝ × ℝ}
    (hq : q ∈ T) (hqO : q.2 ∈ O) :
    dVh2 T H f q = ((dVh1 T H)^[2]) f q ∧
    dVh3 T H f q = ((dVh1 T H)^[3]) f q ∧
    dVh4 T H f q = ((dVh1 T H)^[4]) f q := by
  let A := fun x => Real.exp (-2 * H x)
  let B := deriv H
  let f₁ := partialV T f
  let f₂ := partialV T f₁
  have hf₁reg : ContDiffOn ℝ 2 f₁ T := contDiffOn_partialV (n := 2) hf hT
  have hf₂reg : ContDiffOn ℝ 1 f₂ T := contDiffOn_partialV (n := 1) hf₁reg hT
  have hB : ContDiffOn ℝ 2 B O := hH.deriv_of_isOpen hO (by norm_num)
  have second (p : ℝ × ℝ) (hp : p ∈ T) (hpO : p.2 ∈ O) :
      dVh1 T H (dVh1 T H f) p = dVh2 T H f p :=
    firstStrip_frozenSecond_iterate hT hp
      ((hH.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by norm_num)) (hf.of_le (by norm_num))
  have third (p : ℝ × ℝ) (hp : p ∈ T) (hpO : p.2 ∈ O) :
      dVh1 T H (dVh1 T H (dVh1 T H f)) p = dVh3 T H f p := by
    have hNear : ∀ᶠ z in 𝓝[T] p, z.2 ∈ O :=
      nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO))
    have hSecond : dVh1 T H (dVh1 T H f) =ᶠ[𝓝[T] p] dVh2 T H f := by
      filter_upwards [self_mem_nhdsWithin, hNear] with z hz hzO using second z hz hzO
    have hPartial := (CextO.partialV_germ_eventuallyEq Filter.EventuallyEq.rfl hSecond).self_of_nhdsWithin hp
    have hdH := (hH.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by norm_num)
    have hdA : HasDerivAt A ((-2 * B p.2) * A p.2) p.2 := by
      simpa only [A, B, mul_comm (Real.exp _)] using (hdH.hasDerivAt.const_mul (-2)).exp
    have hdB := ((hB.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by norm_num)).hasDerivAt
    have dA : DifferentiableWithinAt ℝ (fun z : ℝ × ℝ => A z.2) T p :=
      (hdA.differentiableAt.comp p differentiableAt_snd).differentiableWithinAt
    have dB : DifferentiableWithinAt ℝ (fun z : ℝ × ℝ => B z.2) T p :=
      (hdB.differentiableAt.comp p differentiableAt_snd).differentiableWithinAt
    have d₁ := hf₁reg.differentiableOn (by norm_num) p hp
    have d₂ := hf₂reg.differentiableOn (by norm_num) p hp
    have hExp : Real.exp (-3 * H p.2) = Real.exp (-H p.2) * A p.2 := by
      rw [← Real.exp_add]
      congr 1
      ring
    change Real.exp (-H p.2) * partialV T (dVh1 T H (dVh1 T H f)) p = _
    rw [hPartial]
    change Real.exp (-H p.2) * partialV T (fun z => A z.2 * (f₂ z - B z.2 * f₁ z)) p = _
    have dCore : DifferentiableWithinAt ℝ (fun z => f₂ z - B z.2 * f₁ z) T p :=
      d₂.fun_sub (dB.fun_mul d₁)
    rw [partialV_mul (hT p hp) dA dCore,
      partialV_sub (hT p hp) d₂ (dB.fun_mul d₁), partialV_mul (hT p hp) dB d₁,
      partialV_coefficient (hT p hp) hdA, partialV_coefficient (hT p hp) hdB,
      dVh3, hExp]
    dsimp only [B, f₁, f₂]
    ring
  have hNear : ∀ᶠ z in 𝓝[T] q, z.2 ∈ O :=
    nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hqO))
  have hThird : dVh1 T H (dVh1 T H (dVh1 T H f)) =ᶠ[𝓝[T] q] dVh3 T H f := by
    filter_upwards [self_mem_nhdsWithin, hNear] with p hp hpO using third p hp hpO
  have hFourth := (CextO.partialV_germ_eventuallyEq Filter.EventuallyEq.rfl hThird).self_of_nhdsWithin hq
  refine ⟨(second q hq hqO).symm, (third q hq hqO).symm, ?_⟩
  change Real.exp (-H q.2) * partialV T (dVh3 T H f) q =
    Real.exp (-H q.2) * partialV T (dVh1 T H (dVh1 T H (dVh1 T H f))) q
  rw [hFourth]

/-- Localize the frozen conversion to a single smooth side. This also applies
to the corrected log-lapse, which can have a jump in its second derivative
across the seam. -/
theorem firstStrip_frozenOutgoingIterates_on_side {T : Set (ℝ × ℝ)} {O : Set ℝ}
    {H : ℝ → ℝ} {f : ℝ × ℝ → ℝ} (hT : UniqueDiffOn ℝ T) (hO : IsOpen O)
    (hH : ContDiffOn ℝ 3 H O) (hf : ContDiffOn ℝ 3 f (T ∩ Prod.snd ⁻¹' O))
    {q : ℝ × ℝ} (hq : q ∈ T) (hqO : q.2 ∈ O) :
    dVh2 T H f q = ((dVh1 T H)^[2]) f q ∧
    dVh3 T H f q = ((dVh1 T H)^[3]) f q ∧
    dVh4 T H f q = ((dVh1 T H)^[4]) f q := by
  let S := T ∩ Prod.snd ⁻¹' O
  have hSO := hO.preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  have hmem : q ∈ S := ⟨hq, hqO⟩
  have hNear : T =ᶠ[𝓝 q] S := by
    filter_upwards [hSO.mem_nhds hqO] with z hz
    exact propext ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  have hGerm {f₁ f₂ : ℝ × ℝ → ℝ} (hfg : f₁ =ᶠ[𝓝[T] q] f₂) :
      partialV T f₁ =ᶠ[𝓝[T] q] partialV S f₂ := CextO.partialV_germ_eventuallyEq hNear hfg
  have hV₁ := hGerm (Filter.EventuallyEq.rfl : f =ᶠ[𝓝[T] q] f)
  have hV₂ := hGerm hV₁
  have hV₃ := hGerm hV₂
  have h2 : dVh2 T H f =ᶠ[𝓝[T] q] dVh2 S H f := by
    filter_upwards [hV₁,hV₂] with z h₁ h₂
    simp only [dVh2, h₁,h₂]
  have h3 : dVh3 T H f =ᶠ[𝓝[T] q] dVh3 S H f := by
    filter_upwards [hV₁,hV₂,hV₃] with z h₁ h₂ h₃
    simp only [dVh3,h₁,h₂,h₃]
  have h4 : dVh4 T H f =ᶠ[𝓝[T] q] dVh4 S H f := by
    filter_upwards [hGerm h3] with z hz
    simp only [dVh4,hz]
  have hIter (j : ℕ) : ((dVh1 T H)^[j]) f =ᶠ[𝓝[T] q] ((dVh1 S H)^[j]) f := by
    induction j with
    | zero => exact Filter.EventuallyEq.rfl
    | succ j ih =>
      filter_upwards [hGerm ih] with z hz
      simp only [Function.iterate_succ_apply',dVh1,hz]
  rw [h2.self_of_nhdsWithin hq, h3.self_of_nhdsWithin hq, h4.self_of_nhdsWithin hq,
    (hIter 2).self_of_nhdsWithin hq, (hIter 3).self_of_nhdsWithin hq, (hIter 4).self_of_nhdsWithin hq]
  exact firstStrip_frozenOutgoingIterates (hT.inter hSO) hO hH hf hmem hqO

/-- A nonnegative outgoing exponent bounded by `N` costs at most `2 ^ N`
when a corrected-chart weight is read in the frozen power label. -/
theorem firstStrip_correctedChartWeight {a b V s N : ℝ} {H : ℝ → ℝ}
    (hb : b ≤ 0) (hV : V ∈ Icc a b) (hH : ContinuousOn H (Icc a b))
    (hSmall : ∀ x ∈ Icc a b, |H x| ≤ Real.log 2) (hs : 0 ≤ s) (hsN : s ≤ N) :
    |renormalizedV H b V| ^ s ≤ (2 : ℝ) ^ N * |V| ^ s := by
  calc
    _ ≤ (2 * |V|) ^ s := Real.rpow_le_rpow (abs_nonneg _) (rrF1ChDef_comparability hb hV hH hSmall).2 hs
    _ = (2 : ℝ) ^ s * |V| ^ s := Real.mul_rpow (by norm_num) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsN) (Real.rpow_nonneg (abs_nonneg _) _)

end CriticalCollapse.Cond
