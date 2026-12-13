module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkGains
public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkMeasure
public import CriticalCollapse.Proofs.RrChainE.FirstStripMixedWeights

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8).
A continuous density on the closed matching triangle has an
integrable incoming slice integral, also after taking its square root. -/
theorem rr64c1_triangleIncomingIntegrable {u b A B : ℝ} {s t : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} (hV : A ≤ B) (ht : Continuous t)
    (hs : ∀ y ∈ Icc A B, s y ∈ Icc u b)
    (hInv : ∀ x ∈ Icc u b, ∀ y ∈ Icc A B, t x ≤ y ↔ x ≤ s y)
    (hf : ContinuousOn f ((Icc u b ×ˢ Icc A B) ∩ {q | t q.1 ≤ q.2})) :
    IntervalIntegrable (fun y => ∫ x in u..s y, f (x,y)) volume A B ∧
    IntervalIntegrable (fun y => Real.sqrt (∫ x in u..s y, f (x,y))) volume A B := by
  let T := (Icc u b ×ˢ Icc A B) ∩ {q : ℝ × ℝ | t q.1 ≤ q.2}
  let F := T.indicator f
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (ht.comp continuous_fst) continuous_snd)
  have hF : Integrable F :=
    (integrable_indicator_iff hT.measurableSet).2 (hf.integrableOn_compact hT)
  have hProd : Integrable F
      ((volume.restrict (Icc u b)).prod (volume.restrict (Icc A B))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hF.integrableOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hV,
    intervalIntegrable_iff_integrableOn_Icc_of_le hV]
  have hI : IntegrableOn (fun y => ∫ x in u..s y, f (x,y)) (Icc A B) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Icc).2 hProd.integral_prod_right
    intro y hy
    dsimp only
    rw [intervalIntegral.integral_of_le (hs y hy).1, ← integral_Icc_eq_integral_Ioc]
    have heq : EqOn (fun x => F (x,y))
        ((Icc u (s y)).indicator (fun x => f (x,y))) (Icc u b) := by
      intro x hx
      have hm : (x,y) ∈ T ↔ x ∈ Icc u (s y) :=
        ⟨fun h => ⟨hx.1,(hInv x hx y hy).1 h.2⟩,
          fun h => ⟨⟨hx,hy⟩,(hInv x hx y hy).2 h.2⟩⟩
      simp only [F, Set.indicator, hm]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right (hs y hy).2)]
  refine ⟨hI,?_⟩
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc A B) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine (hOne.add hI.abs).mono'
    (Real.continuous_sqrt.measurable.comp_aemeasurable hI.aemeasurable).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (∫ x in u..s y, f (x,y)) ≤ 1+|∫ x in u..s y, f (x,y)|
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by

    nlinarith only [le_abs_self (∫ x in u..s y, f (x,y)),
      sq_nonneg |∫ x in u..s y, f (x,y)|, abs_nonneg (∫ x in u..s y, f (x,y))]⟩

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b2) and (q1)).
The two couplings on the matching triangle are bounded using the
same dissipative bulk in P and incoming slice bootstrap in Q.
Both powers are gained before the small-cone absorption. -/
theorem rr64c1_triangleMixedBulk {n : ℕ} (hn : 4 ≤ n)
    {a K k : ℝ} (ha : a = 1-1/(2*(n : ℝ))) (hK : 0 < K) (hk : 0 < k) :
    let beta := (a+2)*(1-a)
    ∃ C > 0, ∀ {u b A B E₁ E₂ L : ℝ} {s t : ℝ → ℝ} {P Q v : ℝ × ℝ → ℝ},
      u ≤ b → b < 0 → A ≤ B → B < 0 → |u| ≤ 1 → 0 ≤ E₂ → 0 ≤ L →
      |A| ≤ K*|u|^beta →
      ContinuousOn s (Icc A B) → Continuous t →
      (∀ y ∈ Icc A B, s y ∈ Icc u b ∧ k*|y|^(1/beta) ≤ |s y|) →
      (∀ x ∈ Icc u b, t x ∈ Icc A B) →
      (∀ x ∈ Icc u b, ∀ y ∈ Icc A B, t x ≤ y ↔ x ≤ s y) →
      let T := (Icc u b ×ˢ Icc A B) ∩ {q | t q.1 ≤ q.2}
      ContinuousOn P T → ContinuousOn Q T → ContinuousOn v T →
      (∀ q ∈ T, |v q| ≤ L*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))/|q.1|) →
      (∫ q in T, (P q)^2/|q.1|) ≤ E₁ →
      (∀ y ∈ Icc A B, (∫ x in u..s y, |x|^a*(Q (x,y))^2) ≤ E₂) →
      (∫ q in T, |v q| * |P q| * |Q q|) ≤
        (Real.sqrt E₁)*(Real.sqrt (2*C*L^2*E₂*|u|^((a+1)^2))) ∧
      (∫ q in T, |q.1|^(a-1)*|P q| *|Q q|) ≤
        (Real.sqrt E₁)*(Real.sqrt (C*E₂*|u|^(1-a^2))) := by
  intro beta
  obtain ⟨C,hC,hMixed⟩ := rr64c1_mixedWeightsOnTriangle hn ha hK hk
  refine ⟨C,hC,?_⟩
  intro u b A B E₁ E₂ L s t P Q v hu hb hV hB hU hE₂ hL hWidth hsc htc hs ht hInv
    T hP hQ hv hCoef hDiss hEnergy
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (htc.comp continuous_fst) continuous_snd)
  have hNeg (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 := hq.1.1.2.trans_lt hb
  have hPow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) T :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (abs_pos.mpr (hNeg q hq).ne).ne')
  let Wb : ℝ × ℝ → ℝ := fun q =>
    (|q.2|^(4*(n : ℝ)-2)*|q.1|^(-1 : ℝ)+|q.1|^(2*a+3))*(Q q)^2
  let Wq : ℝ × ℝ → ℝ := fun q => |q.1|^(2*a-1)*(Q q)^2
  have hWb : ContinuousOn Wb T :=
    ((((continuous_snd.abs.continuousOn.rpow_const (fun q hq =>
      Or.inl (abs_pos.mpr (hq.1.2.2.trans_lt hB).ne).ne')).mul (hPow _)).add (hPow _)).mul
        (hQ.pow 2))
  have hWq : ContinuousOn Wq T := (hPow _).mul (hQ.pow 2)
  have hFubini {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) :=
    (rr64c1_matchingTriangleMeasure hu hV (fun y hy => (hs y hy).1) ht hInv htc hf).2
  have hInt {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) :=
    (rr64c1_triangleIncomingIntegrable hV htc (fun y hy => (hs y hy).1) hInv hf).1
  have hSlice (y : ℝ) (hy : y ∈ Icc A B) :
      MapsTo (fun x => (x,y)) (Icc u (s y)) T := by
    intro x hx
    have hx' : x ∈ Icc u b := ⟨hx.1,hx.2.trans (hs y hy).1.2⟩
    exact ⟨⟨hx',hy⟩,(hInv x hx' y hy).2 hx.2⟩
  obtain ⟨hWbBound,hWqBound⟩ := hMixed hV hB (abs_pos.mpr (hu.trans_lt hb).ne) hU hE₂ hWidth
    hsc (fun y hy => ⟨(hs y hy).1.1,(hs y hy).1.2.trans_lt hb,(hs y hy).2⟩)
    (fun y hy => hQ.comp (continuous_id.prodMk continuous_const).continuousOn (hSlice y hy))
    hEnergy (hInt hWb) (hInt hWq)
  rw [← hFubini hWb] at hWbBound
  rw [← hFubini hWq] at hWqBound
  have hVBound : (∫ q in T, |q.1| *(v q*Q q)^2) ≤ 2*C*L^2*E₂*|u|^((a+1)^2) := by
    have hCmp : (∫ q in T, |q.1| *(v q*Q q)^2) ≤ ∫ q in T, (2*L^2)*Wb q := by
      have hAbs : ContinuousOn (fun q : ℝ × ℝ => |q.1|) T := continuous_fst.abs.continuousOn
      apply setIntegral_mono_on ((hAbs.mul ((hv.mul hQ).pow 2)).integrableOn_compact hT)
        ((hWb.const_mul _).integrableOn_compact hT) hT.measurableSet
      intro q hq
      let x := |q.1|
      let f := |q.2|^(2*(n : ℝ)-1)
      let g := x^(a+2)
      have hx : 0 < x := abs_pos.mpr (hNeg q hq).ne
      have hv₂ := pow_le_pow_left₀ (abs_nonneg _) (hCoef q hq) 2
      rw [sq_abs, div_pow, mul_pow] at hv₂
      have hsum : (f+g)^2 ≤ 2*(f^2+g^2) := by nlinarith only [sq_nonneg (f-g)]
      have hf₂ : f^2 = |q.2|^(4*(n : ℝ)-2) := by
        dsimp only [f]
        rw [← Real.rpow_mul_natCast (abs_nonneg q.2),
          show (2*(n : ℝ)-1)*(2:ℕ) = 4*(n : ℝ)-2 by push_cast; ring]
      have hg₂ : g^2 = x^(2*a+4) := by
        dsimp only [g]
        rw [← Real.rpow_mul_natCast hx.le, show (a+2)*(2:ℕ) = 2*a+4 by push_cast; ring]
      have hWeight : x⁻¹*g^2 = x^(2*a+3) := by
        rw [hg₂, ← Real.rpow_neg_one, ← Real.rpow_add hx]
        congr 1
        ring
      change x*(v q*Q q)^2 ≤ (2*L^2)*Wb q
      calc
        _ = x*(v q)^2*(Q q)^2 := by ring
        _ ≤ x*(L^2*(f+g)^2/x^2)*(Q q)^2 := by gcongr
        _ ≤ x*(L^2*(2*(f^2+g^2))/x^2)*(Q q)^2 := by gcongr
        _ = (2*L^2)*(f^2*x⁻¹+x⁻¹*g^2)*(Q q)^2 := by field_simp
        _ = _ := by rw [hf₂,hWeight,← Real.rpow_neg_one]; dsimp [Wb,x]; ring
    rw [integral_const_mul] at hCmp
    exact hCmp.trans ((mul_le_mul_of_nonneg_left hWbBound (by positivity)).trans_eq (by ring))
  have hQBound : (∫ q in T, |q.1| *(|q.1|^(a-1)*Q q)^2) ≤ C*E₂*|u|^(1-a^2) := by
    refine le_trans (le_of_eq (setIntegral_congr_fun hT.measurableSet ?_)) hWqBound
    intro q hq
    dsimp only [Wq]
    have hPos := abs_pos.mpr (hNeg q hq).ne
    have hWeight : |q.1| *(|q.1|^(a-1))^2 = |q.1|^(2*a-1) := by
      nth_rw 1 [← Real.rpow_one |q.1|]
      rw [← Real.rpow_mul_natCast hPos.le, ← Real.rpow_add hPos]
      congr 1
      push_cast
      ring
    rw [mul_pow, ← mul_assoc, hWeight]
  have hCS {F : ℝ × ℝ → ℝ} {E : ℝ} (hF : ContinuousOn F T)
      (hBound : (∫ q in T, |q.1| *(F q)^2) ≤ E) :=
    (rr64c1_dissipativeBulkCauchy hT hNeg hP hF).trans
      (mul_le_mul (Real.sqrt_le_sqrt hDiss) (Real.sqrt_le_sqrt hBound)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  constructor
  · simpa only [Pi.mul_apply, abs_mul, mul_left_comm, mul_comm, mul_assoc] using hCS (hv.mul hQ) hVBound
  · have hEq (q : ℝ × ℝ) : abs (|q.1|^(a-1)) = |q.1|^(a-1) :=
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    simpa only [Pi.mul_apply, abs_mul, hEq, mul_left_comm, mul_comm, mul_assoc] using
      hCS ((hPow (a-1)).mul hQ) hQBound

end CriticalCollapse.RrChainE
