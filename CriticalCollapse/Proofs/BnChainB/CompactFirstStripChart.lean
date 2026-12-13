module

public import CriticalCollapse.Proofs.BnChainB.FirstStripSourceChart
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function NCData Elem RrChainB RrChainC Rrx294 DoubleNull

private theorem compact_moving_interval {E : Set ℝ} {a b : ℝ → ℝ}
    (hE : IsCompact E) (ha : ContinuousOn a E) (hb : ContinuousOn b E)
    (hab : ∀ ε ∈ E, a ε < b ε) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 ∈ Icc (a p.1) (b p.1)} := by
  let K := E ×ˢ Icc (0 : ℝ) 1
  let L := fun p : ℝ × ℝ => (p.1, (1-p.2)*a p.1+p.2*b p.1)
  have hf : ContinuousOn L K := by
    have ha' := ha.comp (continuousOn_fst (s := K)) (fun _ hp => hp.1)
    have hb' := hb.comp (continuousOn_fst (s := K)) (fun _ hp => hp.1)
    exact continuousOn_fst.prodMk
      (((continuousOn_const.sub continuousOn_snd).mul ha').add (continuousOn_snd.mul hb'))
  have hEq : L '' K = {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 ∈ Icc (a p.1) (b p.1)} := by
    ext ⟨ε,t⟩
    constructor
    · rintro ⟨⟨e,x⟩,hx,he⟩
      rw [← he]
      change e ∈ E ∧ (1-x)*a e+x*b e ∈ Icc (a e) (b e)
      refine ⟨hx.1, ?_⟩
      have h0 : 0 ≤ x := hx.2.1
      have h1 : x ≤ 1 := hx.2.2
      have hspan := hab e hx.1
      constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr hspan.le),
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hspan.le)]
    · rintro ⟨hε,ht⟩
      let x := (t-a ε)/(b ε-a ε)
      have hden := sub_pos.mpr (hab ε hε)
      have hx : x ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hden.le,
          (div_le_one hden).mpr (by linarith [ht.2])⟩
      refine ⟨(ε,x),⟨hε,hx⟩,Prod.ext rfl ?_⟩
      change (1-x)*a ε+x*b ε = t
      dsimp [x]
      field_simp [hden.ne']
      ring
  rw [← hEq]
  exact (hE.prod isCompact_Icc).image_of_continuousOn hf

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), compact first-strip chart.
On a compact admissible parameter set the physical matching trace and
its outgoing power image provide the compact sets for the source
chart estimates. The chart and its inverse are those of the normalized
first-strip coordinate, including the constant extension across the seam. -/
theorem bncdCH_compact_first_strip {n : ℕ} {c Λ : ℝ}
    {D : Set (ℝ × ℝ)} {E : Set ℝ} {r : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (hE : IsCompact E) (hε : E ⊆ Ioc 0 (1/16 : ℝ))
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hPos : ∀ p ∈ D, 0 < partialV D r p)
    (hSpan : ∀ ε ∈ E, uEps ε < epsilonSeam c Λ ε)
    (hTrace : ∀ ε ∈ E, ∀ v ∈ Icc (uEps ε) (epsilonSeam c Λ ε), (uEps ε,v) ∈ D)
    (hLeft : ∀ ε ∈ E, a ε < firstStripPowerV c ε (uEps ε)) :
    let l := fun ε => firstStripPowerV c ε (uEps ε)
    let b := fun ε => firstStripPowerV c ε (epsilonSeam c Λ ε)
    let Hhat := fun ε V => ε*(2-ε)*Real.log
      (2*partialV D r (uEps ε,outgoingPowerInverse (firstStripIndex c ε) V))
    let H := fun ε V => if l ε < V then Hhat ε V else Hhat ε (l ε)
    let F := fun ε => renormalizedV (H ε) (b ε)
    ∃ B > 0, ∃ K ≥ 1, ∀ ε ∈ E, ∀ L U : ℝ,
      (L = a ε ∧ U = l ε) ∨ (L = l ε ∧ U = b ε) →
      let I := Icc L U
      let J := Icc (F ε L) (F ε U)
      let G := invFunOn (F ε) I
      IsIncrDiffeoOn 4 (F ε) G I J ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ V ∈ I, |iteratedDerivWithin j (F ε) I V| ≤ K) ∧
        (∀ W ∈ J, |iteratedDerivWithin j G J W| ≤ K)) ∧
      (∀ V ∈ I, K⁻¹ ≤ derivWithin (F ε) I V) ∧
      (∀ W ∈ J, K⁻¹ ≤ derivWithin G J W) ∧
      ContDiffOn ℝ 3 (fun V => Real.log (derivWithin (F ε) I V)) I ∧
      (∀ j : ℕ, j ≤ 3 → ∀ V ∈ I,
        |iteratedDerivWithin j (fun V' => Real.log (derivWithin (F ε) I V')) I V| ≤ B) := by
  intro l b Hhat H F
  let v := epsilonSeam c Λ
  let m := firstStripIndex c
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce ε (he : ε ∈ E) : cEps c ε ≠ 0 := by
    have h := (rrP_parameterShifts hc0 hc1 (hε he).1.le (hε he).2).2.2.2.1
    intro heq
    rw [heq] at h
    norm_num at h
  have huNeg ε (he : ε ∈ E) : uEps ε < 0 := uEps_neg (hε he).1
  have hvNeg ε (he : ε ∈ E) : v ε < 0 :=
    vCurveEps_neg c Λ ε _ hΛ (hce ε he) (huNeg ε he)
  have hm ε (he : ε ∈ E) : 0 < m ε := by
    have h := (rrP_parameterShifts hc0 hc1 (hε he).1.le (hε he).2).2.2.2.2.1.trans_lt hc1
    exact one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr h))
  have huc : ContinuousOn uEps E := bn01_continuousOn.mono (fun _ he => (hε he).1)
  have hsq : Continuous (fun ε => (cEps c ε)^2) := by unfold cEps; fun_prop
  have hmc : ContinuousOn m E :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub hsq.continuousOn))
      (fun ε he => ne_of_gt (by
        have h := (rrP_parameterShifts hc0 hc1 (hε he).1.le (hε he).2).2.2.2.2.1.trans_lt hc1
        linarith))
  have hvc : ContinuousOn v E := by
    have hsqNe ε (he : ε ∈ E) := pow_ne_zero 2 (hce ε he)
    have hq : ContinuousOn (fun ε => 1/(cEps c ε)^2) E :=
      continuousOn_const.div hsq.continuousOn hsqNe
    have hz : ContinuousOn (fun ε => zEps c ε) E :=
      continuousOn_const.sub (continuousOn_const.div
        (continuousOn_const.mul hsq.continuousOn)
        (fun ε he => mul_ne_zero (by norm_num) (hsqNe ε he)))
    have hcoeff : ContinuousOn (curveCoeffEps c Λ) E :=
      (continuousOn_const.rpow hz (fun _ _ => Or.inl (by norm_num))).mul
        (continuousOn_const.rpow hq (fun _ _ => Or.inl (abs_ne_zero.mpr hΛ.ne)))
    have hvpow := huc.abs.rpow (hsq.continuousOn.add (continuousOn_const (c := (2:ℝ))))
      (fun ε he => Or.inl (abs_ne_zero.mpr (huNeg ε he).ne))
    exact (hcoeff.mul hvpow).neg.congr
      (fun ε he => RrChainA.rrP_curveFormula (Λ := Λ) (hce ε he) (uEps ε))
  have hExp : ContinuousOn (fun ε => 1/(2*m ε)) E :=
    continuousOn_const.div (continuousOn_const.mul hmc)
      (fun ε he => mul_ne_zero (by norm_num) (hm ε he).ne')
  have hlc : ContinuousOn l E :=
    (huc.abs.rpow hExp (fun ε he => Or.inl (abs_ne_zero.mpr (huNeg ε he).ne))).neg
  have hbc : ContinuousOn b E :=
    (hvc.abs.rpow hExp (fun ε he => Or.inl (abs_ne_zero.mpr (hvNeg ε he).ne))).neg
  have hwidth ε (he : ε ∈ E) : l ε < b ε := by
    change -|uEps ε|^(1/(2*m ε)) < -|v ε|^(1/(2*m ε))
    apply neg_lt_neg
    apply Real.rpow_lt_rpow (abs_nonneg _)
    · rw [abs_of_neg (huNeg ε he), abs_of_neg (hvNeg ε he)]
      exact neg_lt_neg (hSpan ε he)
    · positivity [hm ε he]
  let T₀ := {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 ∈ Icc (l p.1) (b p.1)}
  let T := Prod.snd '' T₀
  have hT : IsCompact T :=
    (compact_moving_interval hE hlc hbc hwidth).image continuous_snd
  have hTNeg : T ⊆ Iio (0:ℝ) := by
    rintro _ ⟨⟨ε,V⟩,hV,rfl⟩
    have he : ε ∈ E := hV.1
    have hbn : b ε < 0 :=
      neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hvNeg ε he).ne) _)
    exact hV.2.2.trans_lt hbn
  let Q := {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 ∈ Icc (uEps p.1) (v p.1)}
  let τ := fun p : ℝ × ℝ => (uEps p.1,p.2)
  let S := τ '' Q
  have hS : IsCompact S :=
    (compact_moving_interval hE huc hvc hSpan).image_of_continuousOn
      ((huc.comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd)
  have hSD : S ⊆ D := by
    rintro _ ⟨⟨ε,w⟩,hw,rfl⟩
    exact hTrace ε hw.1 w hw.2
  exact bncdCH_first_strip_source_chart (a := a) (l := l) (b := b) (vEnd := v)
    (M := m '' E) (T := T) hD hS hSD hr hPos
    (fun ε he => ⟨(hε he).1,(hε he).2.trans (by norm_num)⟩)
    (hE.image_of_continuousOn hmc) hT hTNeg
    (fun ε he => ⟨mem_image_of_mem _ he,hm ε he⟩)
    (fun ε he => ⟨hLeft ε he,hwidth ε he,hSpan ε he⟩)
    (fun ε he V hV => ⟨(ε,V),⟨he,hV⟩,rfl⟩)
    (fun ε he w hw => ⟨(ε,w),⟨he,hw⟩,rfl⟩)
    (fun ε he => ⟨hvNeg ε he,rfl,rfl⟩)

end CriticalCollapse.BnChainB
