module

public import CriticalCollapse.Proofs.AxcLip.WeightedPrimitive
public import CriticalCollapse.Proofs.AxcK3.OneDimensional
public import CriticalCollapse.Proofs.Defs146.Axc2bFlat

@[expose] public section

namespace CriticalCollapse.Defs146

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806), analysis
step: a continuous punctured integrand, zero at the corner, has a measurable
zero extension from the quadrant. No bound at the corner is required. -/
theorem gtCtAxc2b_indicator_measurable {η : ℝ} {F : ℝ × ℝ → ℝ}
    (hc : ContinuousOn F (quadrant η \ {(0,0)})) (h0 : F (0,0)=0) :
    Measurable ((quadrant η).indicator F) := by
  classical
  let D := quadrant η \ {(0,0)}
  have hmD : MeasurableSet D :=
    (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_singleton _)
  have hm : Measurable (D.indicator F) := by
    convert hc.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0:ℝ)) Dᶜ) hmD using 1
    funext z
    change D.indicator F z = D.piecewise F (fun _ => 0) z
    by_cases hz : z ∈ D <;> simp [Set.indicator,Set.piecewise,hz]
  have heq : (quadrant η).indicator F = D.indicator F := by
    funext z
    by_cases hz : z ∈ quadrant η
    · by_cases hz0 : z=(0,0)
      · subst z
        simp [D,h0]
      · simp [D,indicator_of_mem hz,indicator_of_mem (show z ∈ D from ⟨hz,hz0⟩)]
    · have hn : z ∉ D := fun h => hz h.1
      simp [indicator_of_notMem hz,indicator_of_notMem hn]
  rw [heq]
  exact hm

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806), analysis
step: the horizontal half-power transport of a bounded continuous punctured
field is continuous, including both axes. The lower radius bound supplies
one integrable t^(-1/2) majorant. -/
theorem gtCtAxc2b_half_transportX_continuous {η m M S : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hM : 0 ≤ M) (hS : 0 ≤ S)
    {R C f : ℝ × ℝ → ℝ}
    (hR : ContinuousOn R (quadrant η)) (hR0 : R (0,0)=0)
    (hRlow : ∀ z ∈ quadrant η, m*(z.1+z.2) ≤ R z)
    (hC : ContinuousOn C (quadrant η)) (hf : ContinuousOn f (quadrant η \ {(0,0)}))
    (hCb : ∀ z ∈ quadrant η, |C z| ≤ M) (hfb : ∀ z ∈ quadrant η, |f z| ≤ S) :
    ContinuousOn (fun z =>
      (∫ t in (0:ℝ)..z.1, C (t,z.2)*f (t,z.2)/(2*Real.sqrt (R (t,z.2)))) /
        Real.sqrt (R z)) (quadrant η \ {(0,0)}) := by
  classical
  let F : ℝ × ℝ → ℝ := fun z => C z*f z/(2*Real.sqrt (R z))
  let K := (quadrant η).indicator F
  have hpos : ∀ z ∈ quadrant η \ {(0,0)}, 0 < R z := by
    intro z hz
    have hs : 0 < z.1+z.2 := by
      by_contra hn
      have hx : z.1=0 := by linarith [hz.1.1.1,hz.1.2.1]
      have hy : z.2=0 := by linarith [hz.1.1.1,hz.1.2.1]
      exact hz.2 (Prod.ext hx hy)
    exact (mul_pos hm hs).trans_le (hRlow z hz.1)
  have hFc : ContinuousOn F (quadrant η \ {(0,0)}) :=
    ((hC.mono sdiff_subset).mul hf).div
      (continuousOn_const.mul (hR.mono sdiff_subset).sqrt)
      (fun z hz => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos z hz)).ne')
  have hF0 : F (0,0)=0 := by simp [F,hR0]
  have hKm : Measurable K := gtCtAxc2b_indicator_measurable hFc hF0
  have hKeq : ∀ z ∈ quadrant η, K z=F z := fun z hz => indicator_of_mem hz _
  have hKc : ContinuousOn K (quadrant η \ {(0,0)}) :=
    hFc.congr (fun z hz => hKeq z hz.1)
  have hbase : IntervalIntegrable (fun t : ℝ => 1/(2*Real.sqrt t)) volume 0 η :=
    (gtAxc_sqrt_weight_integral hη.le continuousOn_id
      (fun t _ => hasDerivAt_id t) (fun _ ht => ht.1) (fun _ _ => by norm_num)).1
  let B := M*S/Real.sqrt m
  have hKb : ∀ t ∈ Ioc 0 η, ∀ y ∈ Icc 0 η,
      |K (t,y)| ≤ B*(1/(2*Real.sqrt t)) := by
    intro t ht y hy
    have hw : (t,y) ∈ quadrant η := ⟨⟨ht.1.le,ht.2⟩,hy⟩
    have hr : 0 < R (t,y) := (mul_pos hm ht.1).trans_le
      (by nlinarith [hRlow (t,y) hw,mul_nonneg hm.le hy.1])
    have hl : m*t ≤ R (t,y) := by
      nlinarith [hRlow (t,y) hw,mul_nonneg hm.le hy.1]
    have hroot : Real.sqrt m*Real.sqrt t ≤ Real.sqrt (R (t,y)) := by
      rw [← Real.sqrt_mul hm.le]
      exact Real.sqrt_le_sqrt hl
    have hd : 0 < 2*(Real.sqrt m*Real.sqrt t) :=
      mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hm) (Real.sqrt_pos.mpr ht.1))
    rw [hKeq _ hw]
    change |C (t,y)*f (t,y)/(2*Real.sqrt (R (t,y)))| ≤ _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<2*Real.sqrt (R (t,y)))]
    calc
      _ ≤ (M*S)/(2*(Real.sqrt m*Real.sqrt t)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (hCb _ hw) (hfb _ hw) (abs_nonneg _) hM) hd
          (mul_le_mul_of_nonneg_left hroot (by norm_num))
      _ = _ := by dsimp [B]; ring
  have hi := AxcLip.weighted_primitiveX_continuousOn hη.le hKm hKc
    (fun t => B*(1/(2*Real.sqrt t))) (hbase.const_mul B) hKb
  have hraw : ContinuousOn (fun z => AxcLip.primitiveX K z/Real.sqrt (R z))
      (quadrant η \ {(0,0)}) :=
    (hi.mono sdiff_subset).div (hR.mono sdiff_subset).sqrt
      (fun z hz => (Real.sqrt_pos.mpr (hpos z hz)).ne')
  apply hraw.congr
  intro z hz
  apply congrArg (fun a => a/Real.sqrt (R z))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1.1.1] at ht
  exact (hKeq (t,z.2) ⟨⟨ht.1,ht.2.trans hz.1.1.2⟩,hz.1.2⟩).symm

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806), analysis
step: the vertical half-power transport is continuous, by coordinate swap. -/
theorem gtCtAxc2b_half_transportY_continuous {η m M S : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hM : 0 ≤ M) (hS : 0 ≤ S)
    {R C f : ℝ × ℝ → ℝ}
    (hR : ContinuousOn R (quadrant η)) (hR0 : R (0,0)=0)
    (hRlow : ∀ z ∈ quadrant η, m*(z.1+z.2) ≤ R z)
    (hC : ContinuousOn C (quadrant η)) (hf : ContinuousOn f (quadrant η \ {(0,0)}))
    (hCb : ∀ z ∈ quadrant η, |C z| ≤ M) (hfb : ∀ z ∈ quadrant η, |f z| ≤ S) :
    ContinuousOn (fun z =>
      (∫ t in (0:ℝ)..z.2, C (z.1,t)*f (z.1,t)/(2*Real.sqrt (R (z.1,t)))) /
        Real.sqrt (R z)) (quadrant η \ {(0,0)}) := by
  have hmap : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (quadrant η) (quadrant η) :=
    fun z hz => ⟨hz.2,hz.1⟩
  have hpun : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (quadrant η \ {(0,0)}) (quadrant η \ {(0,0)}) := by
    intro z hz
    refine ⟨hmap hz.1,?_⟩
    intro he
    apply hz.2
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hi := gtCtAxc2b_half_transportX_continuous hη hm hM hS
    (hR.comp continuous_swap.continuousOn hmap) hR0
    (by intro z hz; simpa [add_comm] using hRlow z.swap (hmap hz))
    (hC.comp continuous_swap.continuousOn hmap) (hf.comp continuous_swap.continuousOn hpun)
    (fun z hz => hCb z.swap (hmap hz)) (fun z hz => hfb z.swap (hmap hz))
  exact hi.comp continuous_swap.continuousOn hpun

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.795–806), analysis
step: continuity of the three-halves M row follows from the half-power row
applied to R*f, divided by R on the punctured domain. -/
theorem gtCtAxc2b_threeHalves_transportY_continuous {η m M S B : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hM : 0 ≤ M) (hS : 0 ≤ S) (hB : 0 ≤ B)
    {R C f : ℝ × ℝ → ℝ}
    (hR : ContinuousOn R (quadrant η)) (hR0 : R (0,0)=0)
    (hRlow : ∀ z ∈ quadrant η, m*(z.1+z.2) ≤ R z)
    (hRup : ∀ z ∈ quadrant η, R z ≤ B)
    (hC : ContinuousOn C (quadrant η)) (hf : ContinuousOn f (quadrant η \ {(0,0)}))
    (hCb : ∀ z ∈ quadrant η, |C z| ≤ M) (hfb : ∀ z ∈ quadrant η, |f z| ≤ S) :
    ContinuousOn (fun z =>
      (∫ t in (0:ℝ)..z.2, C (z.1,t)*Real.sqrt (R (z.1,t))*f (z.1,t)/2) /
        (R z)^(3/2:ℝ)) (quadrant η \ {(0,0)}) := by
  have hpos : ∀ z ∈ quadrant η \ {(0,0)}, 0 < R z := by
    intro z hz
    have hs : 0 < z.1+z.2 := by
      by_contra hn
      have hx : z.1=0 := by linarith [hz.1.1.1,hz.1.2.1]
      have hy : z.2=0 := by linarith [hz.1.1.1,hz.1.2.1]
      exact hz.2 (Prod.ext hx hy)
    exact (mul_pos hm hs).trans_le (hRlow z hz.1)
  have hRf : ∀ z ∈ quadrant η, |R z*f z| ≤ B*S := by
    intro z hz
    have hn : 0 ≤ R z := (mul_nonneg hm.le (by linarith [hz.1.1,hz.2.1])).trans (hRlow z hz)
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul (hRup z hz) (hfb z hz) (abs_nonneg _) hB
  have hY := gtCtAxc2b_half_transportY_continuous hη hm hM (mul_nonneg hB hS)
    hR hR0 hRlow hC ((hR.mono sdiff_subset).mul hf) hCb hRf
  have hdiv := hY.div (hR.mono sdiff_subset) (fun z hz => (hpos z hz).ne')
  apply hdiv.congr
  intro z hz
  have hi : (∫ t in (0:ℝ)..z.2, C (z.1,t)*(R (z.1,t)*f (z.1,t))/(2*Real.sqrt (R (z.1,t)))) =
      (∫ t in (0:ℝ)..z.2, C (z.1,t)*Real.sqrt (R (z.1,t))*f (z.1,t)/2) := by
    congr 1
    funext t
    calc
      _ = (C (z.1,t)*f (z.1,t)/2)*(R (z.1,t)/Real.sqrt (R (z.1,t))) := by ring
      _ = _ := by rw [Real.div_sqrt]; ring
  simp only [Pi.div_apply,Pi.mul_apply]
  rw [hi,(Bnc04d.bnc0904_half_powers (hpos z hz).le).2.1]
  ring

end CriticalCollapse.Defs146
