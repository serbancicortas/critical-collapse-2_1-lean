module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities

@[expose] public section

namespace CriticalCollapse.Prio12

open Set MeasureTheory

/-- RR64B-CLOSE §3.1: both iterated integrals of a continuous density
over the same closed characteristic integration region agree. The
endpoints are allowed to coincide, as they do at the matching curve. -/
theorem strip2B_firstStripFubini {u t v V : ℝ} {left top : ℝ → ℝ}
    (hut : u ≤ t) (hvV : v ≤ V)
    (hc : Continuous left)
    (hl : ∀ s ∈ Icc u t, v ≤ left s ∧ left s ≤ V)
    (ht : ∀ w ∈ Icc v V, u ≤ top w ∧ top w ≤ t)
    (hi : ∀ s ∈ Icc u t, ∀ w ∈ Icc v V, left s ≤ w ↔ s ≤ top w)
    {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {p : ℝ × ℝ | p.1 ∈ Icc u t ∧ left p.1 ≤ p.2 ∧ p.2 ≤ V}) :
    IntervalIntegrable (fun s => ∫ w in left s..V, f (s,w)) volume u t ∧
    IntervalIntegrable (fun w => ∫ s in u..top w, f (s,w)) volume v V ∧
    (∫ s in u..t, ∫ w in left s..V, f (s,w)) =
      (∫ w in v..V, ∫ s in u..top w, f (s,w)) ∧
    (∫ s in u..t, ∫ w in left s..V, f (s,w)) =
      (∫ p in {p : ℝ × ℝ | p.1 ∈ Icc u t ∧ left p.1 ≤ p.2 ∧ p.2 ≤ V}, f p) ∧
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc u t ∧ left p.1 ≤ p.2 ∧ p.2 ≤ V} := by
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ Icc u t ∧ left p.1 ≤ p.2 ∧ p.2 ≤ V}
  let F := D.indicator f
  let Q := Icc u t ×ˢ Icc v V
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hD : IsCompact D := by
    have hsub : D ⊆ Q := fun p hp =>
      ⟨hp.1,(hl p.1 hp.1).1.trans hp.2.1,hp.2.2⟩
    have heq : D = Q ∩ {p | left p.1 ≤ p.2} := by
      ext p
      exact ⟨fun hp => ⟨hsub hp,hp.2.1⟩,fun hp => ⟨hp.1.1,hp.2,hp.1.2.2⟩⟩
    rw [heq]
    exact hQ.inter_right (isClosed_le (hc.comp continuous_fst) continuous_snd)
  have hF : Integrable F (volume.prod volume) :=
    (integrable_indicator_iff hD.measurableSet).2 (hf.integrableOn_compact hD)
  have hrow : (fun s => ∫ w, F (s,w)) =
      (Icc u t).indicator (fun s => ∫ w in left s..V, f (s,w)) := by
    funext s
    by_cases hs : s ∈ Icc u t
    · rw [indicator_of_mem hs, intervalIntegral.integral_of_le (hl s hs).2,
        ← integral_Icc_eq_integral_Ioc]
      have heq : (fun w => F (s,w)) = (Icc (left s) V).indicator (fun w => f (s,w)) := by
        funext w
        have hmem : (s,w) ∈ D ↔ w ∈ Icc (left s) V := by
          change (s ∈ Icc u t ∧ (left s ≤ w ∧ w ≤ V)) ↔ _
          rw [and_iff_right hs]
          rfl
        simp only [F,indicator_apply,hmem]
      rw [heq,integral_indicator measurableSet_Icc]
    · rw [indicator_of_notMem hs]
      have heq : (fun w => F (s,w)) = 0 := by
        funext w
        exact indicator_of_notMem (fun hw : (s,w) ∈ D => hs hw.1) f
      simp [heq]
  have hcol : (fun w => ∫ s, F (s,w)) =
      (Icc v V).indicator (fun w => ∫ s in u..top w, f (s,w)) := by
    funext w
    by_cases hw : w ∈ Icc v V
    · rw [indicator_of_mem hw,intervalIntegral.integral_of_le (ht w hw).1,
        ← integral_Icc_eq_integral_Ioc]
      have heq : (fun s => F (s,w)) = (Icc u (top w)).indicator (fun s => f (s,w)) := by
        funext s
        have hmem : (s,w) ∈ D ↔ s ∈ Icc u (top w) := by
          constructor
          · intro h
            exact ⟨h.1.1,(hi s h.1 w hw).mp h.2.1⟩
          · intro h
            have hs : s ∈ Icc u t := ⟨h.1,h.2.trans (ht w hw).2⟩
            exact ⟨hs,(hi s hs w hw).mpr h.2,hw.2⟩
        simp [F,indicator_apply,hmem]
      rw [heq,integral_indicator measurableSet_Icc]
    · rw [indicator_of_notMem hw]
      have heq : (fun s => F (s,w)) = 0 := by
        funext s
        apply indicator_of_notMem
        intro h
        exact hw ⟨(hl s h.1).1.trans h.2.1,h.2.2⟩
      simp [heq]
  have hr := hF.integral_prod_left
  have hcl := hF.swap.integral_prod_left
  rw [hrow] at hr
  change Integrable (fun w => ∫ s, F (s,w)) at hcl
  rw [hcol] at hcl
  refine ⟨intervalIntegrable_iff_integrableOn_Icc_of_le hut |>.2
      ((integrable_indicator_iff measurableSet_Icc).1 hr),
    intervalIntegrable_iff_integrableOn_Icc_of_le hvV |>.2
      ((integrable_indicator_iff measurableSet_Icc).1 hcl),?_,?_,hD⟩
  · have hswap := integral_integral_swap (f := fun s w => F (s,w)) hF
    rw [hrow,hcol,integral_indicator measurableSet_Icc,integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc] at hswap
    rw [intervalIntegral.integral_of_le hut,intervalIntegral.integral_of_le hvV]
    exact hswap
  · have hprod := integral_integral (f := fun s w => F (s,w)) hF
    rw [hrow,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc] at hprod
    rw [intervalIntegral.integral_of_le hut]
    change _ = ∫ p in D, f p
    rw [hprod]
    change (∫ p, D.indicator f p ∂(volume.prod volume)) = _
    rw [integral_indicator hD.measurableSet]
    rfl

/-- RR64B-CLOSE §3.1 (T1–T3): Fubini on the actual real-power past
subdomain of the first strip, in the two orders used by A1 and A2. -/
theorem strip2B_realFirstStripFubini {uIn uE K β : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    {p : ℝ × ℝ}
    (hp : p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)})
    {f : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    ContinuousOn f {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧
      VC q.1 ≤ q.2 ∧ q.2 ≤ p.2} →
    IntervalIntegrable (fun s => ∫ w in VC s..p.2, f (s,w)) volume p.1 (uC p.2) ∧
    IntervalIntegrable (fun w => ∫ s in p.1..uC w, f (s,w)) volume (VC p.1) p.2 ∧
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, f (s,w)) =
      (∫ w in VC p.1..p.2, ∫ s in p.1..uC w, f (s,w)) ∧
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, f (s,w)) =
      (∫ q in {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}, f q) ∧
    IsCompact {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2} := by
  intro VC uC hf
  have hspec (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      uC w ∈ Icc p.1 uE ∧ VC (uC w) = w := by
    have hw' : (p.1,w) ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)} :=
      ⟨hp.1,hp.2.1,hw.1,hw.2.trans hp.2.2.2⟩
    obtain ⟨s,⟨hs,he⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ hw'
    have heq : uC w = s := strip2B_realFirstStripMatchingTime hK hβ
      (hs.2.trans_lt huE) he
    rw [heq]
    exact ⟨hs,he⟩
  have hmono : StrictMonoOn VC (Iio (0 : ℝ)) := by
    intro x hx y hy hxy
    have ha : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
    exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg y) ha hβ) hK)
  have hpend : p.2 ∈ Icc (VC p.1) p.2 := ⟨hp.2.2.1,le_rfl⟩
  have htop := hspec p.2 hpend
  have hp0 : p.1 ∈ Iio (0 : ℝ) := hp.2.1.trans_lt huE
  have ht0 : uC p.2 ∈ Iio (0 : ℝ) := htop.1.2.trans_lt huE
  refine strip2B_firstStripFubini htop.1.1 hpend.1
    ((continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr hβ.le))).neg) ?_ ?_ ?_ hf
  · intro s hs
    have hs0 : s ∈ Iio (0 : ℝ) := hs.2.trans_lt ht0
    exact ⟨hmono.monotoneOn hp0 hs0 hs.1, htop.2 ▸ hmono.monotoneOn hs0 ht0 hs.2⟩
  · intro w hw
    have hwC := hspec w hw
    refine ⟨hwC.1.1,?_⟩
    have hw0 : uC w ∈ Iio (0 : ℝ) := hwC.1.2.trans_lt huE
    apply (hmono.le_iff_le hw0 ht0).mp
    rw [hwC.2,htop.2]
    exact hw.2
  · intro s hs w hw
    have hs0 : s ∈ Iio (0 : ℝ) := hs.2.trans_lt ht0
    have hwC := hspec w hw
    have hw0 : uC w ∈ Iio (0 : ℝ) := hwC.1.2.trans_lt huE
    change VC s ≤ w ↔ s ≤ uC w
    calc
      VC s ≤ w ↔ VC s ≤ VC (uC w) := by rw [hwC.2]
      _ ↔ s ≤ uC w := hmono.le_iff_le hs0 hw0

/-- RR64B-CLOSE §§3.2–3.3 (rows 1, 2 and 11): convert an incoming
weighted slice square into a bulk square on the real-power first strip.
The curve contributes the full real power in both the weight and the width. -/
theorem strip2B_realFirstStripIncomingSquare {uIn uE K β q a b δ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) (hb : 0 ≤ b) (ha : q ≤ a+β*b)
    {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {f : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn f D →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^q*(f (s,w))^2) ≤ |p.1|^δ) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*(f (s,w))^2) ≤
      K^(b+1)*|p.1|^(δ+a+β*b-q+β) := by
  intro VC uC D hf hEnergy
  have hVW : VC p.1 ≤ p.2 := hp.2.2.1
  have hp2 : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hu (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) : uC w ∈ Icc p.1 uE ∧ VC (uC w) = w := by
    obtain ⟨s,⟨hs,he⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ
      (p := (p.1,w)) ⟨hp.1,hp.2.1,hw.1,hw.2.trans hp.2.2.2⟩
    have heq : uC w = s := strip2B_realFirstStripMatchingTime hK hβ
      (hs.2.trans_lt huE) he
    rw [heq]
    exact ⟨hs,he⟩
  have htop := hu p.2 ⟨hVW,le_rfl⟩
  have hm : StrictMonoOn VC (Iio (0 : ℝ)) := by
    intro x hx y hy hxy
    have hxy' : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
    exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg y) hxy' hβ) hK)
  have hseg (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) (s : ℝ) (hs : s ∈ Icc p.1 (uC w)) :
      (s,w) ∈ D := by
    have hwC := hu w hw
    have hs0 : s ∈ Iio (0 : ℝ) := hs.2.trans_lt (hwC.1.2.trans_lt huE)
    have hw0 : uC w ∈ Iio (0 : ℝ) := hwC.1.2.trans_lt huE
    have ht0 : uC p.2 ∈ Iio (0 : ℝ) := htop.1.2.trans_lt huE
    have hle := (hm.le_iff_le hw0 ht0).1 (by rw [hwC.2,htop.2]; exact hw.2)
    exact ⟨⟨hs.1,hs.2.trans hle⟩,hwC.2 ▸ hm.monotoneOn hs0 hw0 hs.2,hw.2⟩
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^a*|z.2|^b*(f z)^2
  let L := K^b*|p.1|^(a+β*b-q)
  let G : ℝ × ℝ → ℝ := fun z => L*(|z.1|^q*(f z)^2)
  have hfU (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^e) D :=
    continuousOn_fst.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr ((hz.1.2.trans htop.1.2).trans_lt huE).ne).ne')
  have hfV (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.2|^e) D :=
    continuousOn_snd.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.2.2.trans_lt hp2).ne).ne')
  have hF : ContinuousOn F D := ((hfU a).mul (hfV b)).mul (hf.pow 2)
  have hG : ContinuousOn G D := continuousOn_const.mul ((hfU q).mul (hf.pow 2))
  have hbound (z : ℝ × ℝ) (hz : z ∈ D) : F z ≤ G z := by
    have hz₁ : z.1 < 0 := (hz.1.2.trans htop.1.2).trans_lt huE
    have hz₂ : z.2 < 0 := hz.2.2.trans_lt hp2
    have hU : 0 < |z.1| := abs_pos.mpr hz₁.ne
    have hW : |z.2| ≤ K*|z.1|^β := by
      rw [abs_of_neg hz₂]
      exact neg_le.mp hz.2.1
    have hUs : |z.1| ≤ |p.1| := by
      rw [abs_of_neg hz₁,abs_of_neg (hp.2.1.trans_lt huE)]
      exact neg_le_neg hz.1.1
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hW hb
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le β),← Real.rpow_mul hU.le] at hpow
    have hrel : |z.1|^a*(K^b*|z.1|^(β*b)) = K^b*(|z.1|^(a+β*b-q)*|z.1|^q) := by
      rw [← Real.rpow_add hU,sub_add_cancel,Real.rpow_add hU]
      ring
    have hpowU := Real.rpow_le_rpow hU.le hUs (sub_nonneg.mpr ha)
    calc
      F z ≤ |z.1|^a*(K^b*|z.1|^(β*b))*(f z)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _)
      _ = (K^b*|z.1|^(a+β*b-q))*(|z.1|^q*(f z)^2) := by rw [hrel]; ring
      _ ≤ G z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowU (by positivity)) (by positivity)
  have HF := strip2B_realFirstStripFubini huE hK hβ hp hF
  have H (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      (∫ s in p.1..uC w, F (s,w)) ≤ L*|p.1|^δ := by
    have hmap : MapsTo (fun s : ℝ => (s,w)) (Icc p.1 (uC w)) D :=
      fun s hs => hseg w hw s hs
    have hcf := hF.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have hcg := hG.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have hs := (hu w hw).1.1
    calc
      _ ≤ ∫ s in p.1..uC w, G (s,w) := intervalIntegral.integral_mono_on hs
        (hcf.intervalIntegrable_of_Icc hs) (hcg.intervalIntegrable_of_Icc hs)
        (fun s hs' => hbound _ (hseg w hw s hs'))
      _ ≤ _ := by
        simp only [G,intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hEnergy w hw) (by positivity)
  change (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, F (s,w)) ≤ _
  calc
    _ = ∫ w in VC p.1..p.2, ∫ s in p.1..uC w, F (s,w) := HF.2.2.1
    _ ≤ ∫ _ in VC p.1..p.2, L*|p.1|^δ := intervalIntegral.integral_mono_on hVW HF.2.1
      (intervalIntegrable_const) H
    _ = (p.2-VC p.1)*(L*|p.1|^δ) := by
      simp only [intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ (K*|p.1|^β)*(L*|p.1|^δ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change p.2 - (-(K*|p.1|^β)) ≤ K*|p.1|^β
      linarith only [hp2]
    _ = _ := by
      have hu0 : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
      dsimp [L]
      rw [show δ+a+β*b-q+β = β+((a+β*b-q)+δ) by ring,
        Real.rpow_add hu0,Real.rpow_add hu0,Real.rpow_add hK,Real.rpow_one]
      ring

/-- RR64B-CLOSE §§3.2–3.3: Cauchy–Schwarz on the actual characteristic
past subdomain of the real-index strip, with both factors integrated on
the same domain. The functions can include any continuous weights there. -/
theorem strip2B_realFirstStripCauchy {uIn uE K β A B : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {f g : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn f D → ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, f (s,w)^2) ≤ A →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, g (s,w)^2) ≤ B →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |f (s,w)*g (s,w)|) ≤
      Real.sqrt A*Real.sqrt B := by
  intro VC uC D hf hg hA hB
  have hf2 := strip2B_realFirstStripFubini huE hK hβ hp (hf.pow 2)
  have hg2 := strip2B_realFirstStripFubini huE hK hβ hp (hg.pow 2)
  have hfg := strip2B_realFirstStripFubini huE hK hβ hp (hf.mul hg).abs
  have hD : IsCompact D := hf2.2.2.2.2
  have hLp {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F D) :
      MemLp F 2 (volume.restrict D) :=
    (memLp_two_iff_integrable_sq (hF.aestronglyMeasurable hD.measurableSet)).2
      ((hF.pow 2).integrableOn_compact hD)
  have hC := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hLp hf) (by simpa using hLp hg)
  have hbound :
      (∫ z in D, |f z*g z|) ≤
        Real.sqrt (∫ z in D, f z^2)*Real.sqrt (∫ z in D, g z^2) := by
    simpa only [Real.norm_eq_abs,← abs_mul,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hC
  have hfEq : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, f (s,w)^2) =
      ∫ z in D, f z^2 := hf2.2.2.2.1
  have hgEq : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, g (s,w)^2) =
      ∫ z in D, g z^2 := hg2.2.2.2.1
  have hfgEq : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |f (s,w)*g (s,w)|) =
      ∫ z in D, |f z*g z| := hfg.2.2.2.1
  rw [hfEq] at hA
  rw [hgEq] at hB
  rw [hfgEq]
  exact hbound.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- RR64B-CLOSE §§3.2–3.3 (rows 1, 2 and 11): the real-index
geometric mixed bulk bound from exactly one outgoing bulk energy and
the incoming weighted slice energies. -/
theorem strip2B_realFirstStripMixedBulk {uIn uE K β q a b δ₁ δ₂ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    (hb : 0 ≤ b) (ha : q ≤ 2*a+1+β*(2*b)) {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {f g : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn f D → ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ₁ →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^q*(f (s,w))^2) ≤ |p.1|^δ₂) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|f (s,w)*g (s,w)|) ≤
      K^((2*b+1)/2)*|p.1|^((δ₁+δ₂+2*a+1+β*(2*b)-q+β)/2) := by
  intro VC uC D hf hg hA hB
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^(a+1/2)*|z.2|^b*f z
  let G : ℝ × ℝ → ℝ := fun z => |z.1|^(-(1/2 : ℝ))*g z
  obtain ⟨t,⟨hT,hCurve⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ hp
  have ht : t < 0 := hT.2.trans_lt huE
  have hT' : uC p.2 = t := strip2B_realFirstStripMatchingTime hK hβ ht hCurve
  have hp₂ : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hU (z : ℝ × ℝ) (hz : z ∈ D) : 0 < |z.1| :=
    abs_pos.mpr ((hz.1.2.trans_eq hT').trans_lt ht).ne
  have hcU (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^e) D :=
    continuousOn_fst.abs.rpow_const (fun z hz => Or.inl (hU z hz).ne')
  have hcV (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.2|^e) D :=
    continuousOn_snd.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.2.2.trans_lt hp₂).ne).ne')
  have hF : ContinuousOn F D := ((hcU _).mul (hcV _)).mul hf
  have hG : ContinuousOn G D := (hcU _).mul hg
  have hf2 := strip2B_realFirstStripIncomingSquare huE hK hβ
    (b := 2*b) (a := 2*a+1) (by linarith) ha hp hf hB
  have hFP (s w : ℝ) : (F (s,w))^2 = |s|^(2*a+1)*|w|^(2*b)*(f (s,w))^2 := by
    dsimp [F]
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (abs_nonneg s),
      ← Real.rpow_mul_natCast (abs_nonneg w)]
    norm_num
    rw [show (a+1/2)*2 = 2*a+1 by ring, mul_comm b]
    exact Or.inl rfl
  have hGP (s w : ℝ) : (G (s,w))^2 = |s|⁻¹*(g (s,w))^2 := by
    dsimp [G]
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg s)]
    norm_num [Real.rpow_neg_one]
  have hFA : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, F (s,w)^2) ≤
      K^(2*b+1)*|p.1|^(δ₂+(2*a+1)+β*(2*b)-q+β) := by
    simpa only [hFP] using hf2
  have hGA : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, G (s,w)^2) ≤ |p.1|^δ₁ := by
    simpa only [hGP] using hA
  have hCS := strip2B_realFirstStripCauchy huE hK hβ hp hF hG hFA hGA
  have hProduct : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |F (s,w)*G (s,w)|) =
      ∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|f (s,w)*g (s,w)| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (hT.1.trans_eq hT'.symm)] at hs
    have hs0 : 0 < |s| := abs_pos.mpr ((hs.2.trans_eq hT').trans_lt ht).ne
    apply intervalIntegral.integral_congr
    intro w _
    have hEq : F (s,w)*G (s,w) = (|s|^a*|w|^b)*(f (s,w)*g (s,w)) := by
      dsimp [F,G]
      rw [show |s|^a = |s|^(a+1/2)*|s|^(-(1/2 : ℝ)) by
        rw [← Real.rpow_add hs0,add_neg_cancel_right]]
      ring
    change |F (s,w)*G (s,w)| = |s|^a*|w|^b*|f (s,w)*g (s,w)|
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |s|^a*|w|^b)]
  rw [hProduct] at hCS
  have hBase : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  calc
    _ ≤ _ := hCS
    _ = _ := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hK.le _)]
      simp only [Real.sqrt_eq_rpow,← Real.rpow_mul hK.le,← Real.rpow_mul hBase.le]
      rw [mul_assoc,← Real.rpow_add hBase]
      congr 2 <;> ring

end CriticalCollapse.Prio12
