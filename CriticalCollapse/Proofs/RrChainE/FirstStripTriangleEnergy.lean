module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkMeasure
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

private theorem triangleSliceIntegrable {u b A B : ℝ} {s t : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} (hu : u ≤ b) (hV : A ≤ B)
    (hs : ∀ y ∈ Icc A B, s y ∈ Icc u b)
    (ht : ∀ x ∈ Icc u b, t x ∈ Icc A B)
    (hInv : ∀ x ∈ Icc u b, ∀ y ∈ Icc A B, t x ≤ y ↔ x ≤ s y)
    (htc : Continuous t)
    (hf : ContinuousOn f ((Icc u b ×ˢ Icc A B) ∩ {p | t p.1 ≤ p.2})) :
    IntervalIntegrable (fun x => ∫ y in t x..B, f (x,y)) volume u b ∧
    IntervalIntegrable (fun y => ∫ x in u..s y, f (x,y)) volume A B := by
  let D := (Icc u b ×ˢ Icc A B) ∩ {p : ℝ × ℝ | t p.1 ≤ p.2}
  let I := D.indicator f
  have hD : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (htc.comp continuous_fst) continuous_snd)
  have hI : Integrable I := (integrable_indicator_iff hD.measurableSet).2
    (hf.integrableOn_compact hD)
  have hProd : Integrable I
      ((volume.restrict (Icc u b)).prod (volume.restrict (Icc A B))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hI.integrableOn
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu]
    refine (integrableOn_congr_fun ?_ measurableSet_Icc).2 hProd.integral_prod_left
    intro x hx
    dsimp only
    rw [intervalIntegral.integral_of_le (ht x hx).2, ← integral_Icc_eq_integral_Ioc]
    have heq : EqOn (fun y => I (x,y))
        ((Icc (t x) B).indicator (fun y => f (x,y))) (Icc A B) := by
      intro y hy
      have hm : (x,y) ∈ D ↔ y ∈ Icc (t x) B :=
        ⟨fun h => ⟨h.2,hy.2⟩, fun h => ⟨⟨hx,hy⟩,h.1⟩⟩
      simp only [I, Set.indicator, hm]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_left (ht x hx).1)]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hV]
    refine (integrableOn_congr_fun ?_ measurableSet_Icc).2 hProd.integral_prod_right
    intro y hy
    dsimp only
    rw [intervalIntegral.integral_of_le (hs y hy).1, ← integral_Icc_eq_integral_Ioc]
    have heq : EqOn (fun x => I (x,y))
        ((Icc u (s y)).indicator (fun x => f (x,y))) (Icc u b) := by
      intro x hx
      have hm : (x,y) ∈ D ↔ x ∈ Icc u (s y) :=
        ⟨fun h => ⟨hx.1,(hInv x hx y hy).1 h.2⟩,
          fun h => ⟨⟨hx,hy⟩,(hInv x hx y hy).2 h.2⟩⟩
      simp only [I, Set.indicator, hm]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right (hs y hy).2)]

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, E1 and E2).
The closed matching triangle carries both integrated energy inequalities.
The boundary terms evaluate the fields on the matching curve itself. -/
theorem rr64c1_triangleEnergy {u b A B a : ℝ} {s t : ℝ → ℝ}
    {P P₁ Q Q₁ au bv bu G H : ℝ × ℝ → ℝ}
    (hu : u ≤ b) (hb : b < 0) (hV : A ≤ B)
    (hs : ∀ y ∈ Icc A B, s y ∈ Icc u b)
    (ht : ∀ x ∈ Icc u b, t x ∈ Icc A B)
    (hInv : ∀ x ∈ Icc u b, ∀ y ∈ Icc A B, t x ≤ y ↔ x ≤ s y)
    (hsc : ContinuousOn s (Icc A B)) (htc : Continuous t) :
    let D := (Icc u b ×ˢ Icc A B) ∩ {p : ℝ × ℝ | t p.1 ≤ p.2}
    ContinuousOn P D → ContinuousOn Q D → ContinuousOn au D →
    ContinuousOn bv D → ContinuousOn bu D → ContinuousOn G D → ContinuousOn H D →
    (∀ y ∈ Icc A B, ∀ x ∈ Icc u (s y),
      HasDerivWithinAt (fun z => P (z,y)) (P₁ (x,y)) (Icc u (s y)) x ∧
      2*P₁ (x,y)+au (x,y)*P (x,y) = -bv (x,y)*Q (x,y)+G (x,y)) →
    (∀ x ∈ Icc u b, ∀ y ∈ Icc (t x) B,
      HasDerivWithinAt (fun z => Q (x,z)) (Q₁ (x,y)) (Icc (t x) B) y ∧
      2*Q₁ (x,y)+bu (x,y)*Q (x,y) = H (x,y) ∧ 0 ≤ bu (x,y)) →
    (∫ y in A..B, (P (u,y))^2)+(∫ p in D, (P p)^2/|p.1|) ≤
      (∫ y in A..B, (P (s y,y))^2)+(∫ p in D,
        |-au p-1/(|p.1|)| *(P p)^2+|bv p| *|P p| *|Q p|+|G p| *|P p|) ∧
    (∫ x in u..b, |x|^a*(Q (x,B))^2) ≤
      (∫ x in u..b, |x|^a*(Q (x,t x))^2)+(∫ p in D, |p.1|^a*|Q p| *|H p|) := by
  intro D hP hQ hau hbv hbu hG hH hTP hTQ
  have hRows (y : ℝ) (hy : y ∈ Icc A B) :
      MapsTo (fun x => (x,y)) (Icc u (s y)) D := by
    intro x hx
    have hxb : x ∈ Icc u b := ⟨hx.1,hx.2.trans (hs y hy).2⟩
    exact ⟨⟨hxb,hy⟩,(hInv x hxb y hy).2 hx.2⟩
  have hCols (x : ℝ) (hx : x ∈ Icc u b) :
      MapsTo (fun y => (x,y)) (Icc (t x) B) D :=
    fun y hy => ⟨⟨hx,⟨(ht x hx).1.trans hy.1,hy.2⟩⟩,hy.1⟩
  have hRowC (y : ℝ) : Continuous (fun x : ℝ => (x,y)) :=
    continuous_id.prodMk continuous_const
  have hColC (x : ℝ) : Continuous (fun y : ℝ => (x,y)) :=
    continuous_const.prodMk continuous_id
  have hLeft : MapsTo (fun y => (u,y)) (Icc A B) D :=
    fun y hy => hRows y hy ⟨le_rfl,(hs y hy).1⟩
  have hTop : MapsTo (fun x => (x,B)) (Icc u b) D :=
    fun x hx => hCols x hx ⟨(ht x hx).2,le_rfl⟩
  have hCurve₁ : MapsTo (fun y => (s y,y)) (Icc A B) D :=
    fun y hy => hRows y hy ⟨(hs y hy).1,le_rfl⟩
  have hCurve₂ : MapsTo (fun x => (x,t x)) (Icc u b) D :=
    fun x hx => hCols x hx ⟨le_rfl,(ht x hx).2⟩
  have hAbs : ∀ p ∈ D, |p.1| ≠ 0 :=
    fun p hp => (abs_pos.mpr (hp.1.1.2.trans_lt hb).ne).ne'
  have hAbsC : ContinuousOn (fun p : ℝ × ℝ => |p.1|) D :=
    continuous_fst.abs.continuousOn
  have hWeight : ContinuousOn (fun x : ℝ => |x|^a) (Icc u b) :=
    continuous_abs.continuousOn.rpow_const (fun _ hx =>
      Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  let L := fun p : ℝ × ℝ => (P p)^2/|p.1|
  let M := fun p : ℝ × ℝ => |-au p-1/(|p.1|)| *(P p)^2+|bv p| *|P p| *|Q p|+|G p| *|P p|
  let N := fun p : ℝ × ℝ => |p.1|^a*|Q p| *|H p|
  have hL : ContinuousOn L D := (hP.pow 2).div hAbsC hAbs
  have hRho : ContinuousOn (fun p : ℝ × ℝ => 1/|p.1|) D :=
    continuousOn_const.div hAbsC hAbs
  have hM : ContinuousOn M D := by dsimp [M]; fun_prop
  have hN : ContinuousOn N D := ((hAbsC.rpow_const (fun p hp => Or.inl (hAbs p hp))).mul
    hQ.abs).mul hH.abs
  have hLI := (triangleSliceIntegrable hu hV hs ht hInv htc hL).2
  have hMI := (triangleSliceIntegrable hu hV hs ht hInv htc hM).2
  have hNI := (triangleSliceIntegrable hu hV hs ht hInv htc hN).1
  have hPLeft := ((hP.comp (hColC u).continuousOn hLeft).pow 2).intervalIntegrable_of_Icc
    (μ := volume) hV
  have hPMatch := ((hP.comp (hsc.prodMk continuousOn_id) hCurve₁).pow 2).intervalIntegrable_of_Icc
    (μ := volume) hV
  have hQTop := (hWeight.mul ((hQ.comp (hRowC B).continuousOn hTop).pow 2)).intervalIntegrable_of_Icc
    (μ := volume) hu
  have hQMatch := (hWeight.mul ((hQ.comp (continuousOn_id.prodMk htc.continuousOn)
    hCurve₂).pow 2)).intervalIntegrable_of_Icc (μ := volume) hu
  have hE₁ := intervalIntegral.integral_mono_on hV (hPLeft.add hLI) (hPMatch.add hMI)
    (fun y hy => rr64c1_incomingEnergy (hs y hy).1 ((hs y hy).2.trans_lt hb)
      (fun x hx => (hTP y hy x hx).1) (hQ.comp (hRowC y).continuousOn (hRows y hy))
      (hau.comp (hRowC y).continuousOn (hRows y hy))
      (hbv.comp (hRowC y).continuousOn (hRows y hy))
      (hG.comp (hRowC y).continuousOn (hRows y hy)) (fun x hx => (hTP y hy x hx).2))
  have hE₂ := intervalIntegral.integral_mono_on hu hQTop (hQMatch.add hNI)
    (fun x hx => rr64c1_outgoingEnergy (ht x hx).2 (Real.rpow_nonneg (abs_nonneg x) a)
      (fun y hy => (hTQ x hx y hy).1)
      (hbu.comp (hColC x).continuousOn (hCols x hx))
      (hH.comp (hColC x).continuousOn (hCols x hx))
      (fun y hy => (hTQ x hx y hy).2.2) (fun y hy => (hTQ x hx y hy).2.1))
  rw [intervalIntegral.integral_add hPLeft hLI, intervalIntegral.integral_add hPMatch hMI,
    ← (rr64c1_matchingTriangleMeasure hu hV hs ht hInv htc hL).2,
    ← (rr64c1_matchingTriangleMeasure hu hV hs ht hInv htc hM).2] at hE₁
  rw [intervalIntegral.integral_add hQMatch hNI,
    ← (rr64c1_matchingTriangleMeasure hu hV hs ht hInv htc hN).1] at hE₂
  exact ⟨by simpa only [Pi.pow_apply, Function.comp_apply, id_eq, D, L, M] using hE₁,
    by simpa only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, id_eq, D, N] using hE₂⟩

end CriticalCollapse.RrChainE
