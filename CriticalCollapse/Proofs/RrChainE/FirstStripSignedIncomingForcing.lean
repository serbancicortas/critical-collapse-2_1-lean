module

public import CriticalCollapse.Proofs.RrChainE.FirstStripForcingIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.8, (q2) and (q3)).
The incoming forcing norm bounds in the signed strip coordinates.
Reflection preserves the full range of each moving slice. -/
theorem rr64c1_signedIncomingForcingIntegrals {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    ∃ Cstar > 0, ∀ {u A B C : ℝ} {s : ℝ → ℝ} {F₂ F₃ : ℝ × ℝ → ℝ},
      -u ∈ Ioc 0 1 → A ≤ B → B < 0 → |A| ≤ K*|u|^beta → 0 ≤ C →
      ContinuousOn s (Icc A B) →
      (∀ y ∈ Icc A B, u ≤ s y ∧ k*|y|^(1/beta) ≤ -s y) →
      (∀ y ∈ Icc A B, ContinuousOn (fun x => F₂ (x,y)) (Icc u (s y)) ∧
        ContinuousOn (fun x => F₃ (x,y)) (Icc u (s y))) →
      (∀ y ∈ Icc A B, ∀ x ∈ Icc u (s y),
        |F₂ (x,y)| ≤ C*|y|^(-2*(n : ℝ)*theta)*
          (|y|^(2*(n : ℝ)-1)*|x|^(-2-theta)+|x|^(a-theta)) ∧
        |F₃ (x,y)| ≤ C*|y|^(-2*(n : ℝ)*theta)*
          (|y|^((n : ℝ)-1)*|x|^(-3/2-theta)+|x|^(a-theta))) →
      IntervalIntegrable (fun y => Real.sqrt (∫ x in u..s y, |x|^a*(F₂ (x,y))^2)) volume A B →
      IntervalIntegrable (fun y => Real.sqrt (∫ x in u..s y, |x|^a*(F₃ (x,y))^2)) volume A B →
      (∫ y in A..B, Real.sqrt (∫ x in u..s y, |x|^a*(F₂ (x,y))^2)) ≤
        Cstar*C*|u|^((3*a+1)/2-(a+3)*theta) ∧
      (∫ y in A..B, Real.sqrt (∫ x in u..s y, |x|^a*(F₃ (x,y))^2)) ≤
        Cstar*C*|u|^(a-(a+3)*theta) := by
  intro theta beta
  obtain ⟨Cstar,hCstar,H⟩ := rr64c1_incomingForcingIntegrals hn ha hEta hEta1 hK hk
  refine ⟨Cstar,hCstar,?_⟩
  intro u A B C s F₂ F₃ hu hAB hB hWidth hC hs hSlice hCont hEnv hF₂ hF₃
  let s' : ℝ → ℝ := fun y => -s (-y)
  have hAB' := neg_le_neg hAB
  have hY (y : ℝ) (hy : y ∈ Icc (-B) (-A)) : -y ∈ Icc A B :=
    ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hYpos (y : ℝ) (hy : y ∈ Icc (-B) (-A)) : 0 < y :=
    (neg_pos.mpr hB).trans_le hy.1
  have hSlice' (y : ℝ) (hy : y ∈ Icc (-B) (-A)) : k*y^(1/beta) ≤ s' y ∧ s' y ≤ -u := by
    obtain ⟨hlo,hhi⟩ := hSlice (-y) (hY y hy)
    rw [abs_neg, abs_of_pos (hYpos y hy)] at hhi
    exact ⟨hhi,neg_le_neg hlo⟩
  have hX (y x : ℝ) (hx : x ∈ Icc (s' y) (-u)) : -x ∈ Icc u (s (-y)) := by
    dsimp only [s'] at hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hXpos (y x : ℝ) (hy : y ∈ Icc (-B) (-A)) (hx : x ∈ Icc (s' y) (-u)) :
      0 < x := (mul_pos hk (Real.rpow_pos_of_pos (hYpos y hy) _)).trans_le
        ((hSlice' y hy).1.trans hx.1)
  have hs' : ContinuousOn s' (Icc (-B) (-A)) :=
    (hs.comp continuous_neg.continuousOn hY).neg
  let norm (F : ℝ × ℝ → ℝ) (y : ℝ) := Real.sqrt (∫ x in u..s y, |x|^a*(F (x,y))^2)
  let norm' (F : ℝ × ℝ → ℝ) (y : ℝ) := Real.sqrt (∫ x in s' y..-u, x^a*(F (-x,-y))^2)
  have hSame (F : ℝ × ℝ → ℝ) : EqOn (norm' F) (fun y => norm F (-y)) (Icc (-B) (-A)) := by
    intro y hy
    apply congrArg Real.sqrt
    calc
      (∫ x in s' y..-u, x^a*(F (-x,-y))^2) =
          ∫ x in s' y..-u, |x|^a*(F (-x,-y))^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (hSlice' y hy).2] at hx
        simp only [abs_of_pos (hXpos y x hy hx)]
      _ = _ := by
        simpa only [s',abs_neg,neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -s (-y)) (b := -u)
            (fun x => |x|^a*(F (x,-y))^2))
  have hNormInt (F : ℝ × ℝ → ℝ) (hI : IntervalIntegrable (norm F) volume A B) :
      IntervalIntegrable (norm' F) volume (-B) (-A) := by
    have h := (IntervalIntegrable.iff_comp_neg (f := norm F)).mp hI.symm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB'] at h ⊢
    exact (integrableOn_congr_fun (hSame F) measurableSet_Icc).2 h
  have hIntegral (F : ℝ × ℝ → ℝ) :
      (∫ y in -B..-A, norm' F y) = ∫ y in A..B, norm F y := by
    calc
      _ = ∫ y in -B..-A, norm F (-y) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hAB']
        exact hSame F
      _ = _ := by simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (a := -B) (b := -A) (norm F))
  have huN : u < 0 := neg_pos.mp hu.1
  have hBound := H (s := s') (F₂ := fun y x => F₂ (-x,-y)) (F₃ := fun y x => F₃ (-x,-y))
    hu (neg_pos.mpr hB) hAB'
    (by simpa only [abs_of_neg huN,abs_of_neg (hAB.trans_lt hB)] using hWidth) hC hs' hSlice'
    (fun y hy => ⟨(hCont (-y) (hY y hy)).1.comp continuous_neg.continuousOn (hX y),
      (hCont (-y) (hY y hy)).2.comp continuous_neg.continuousOn (hX y)⟩)
    (fun y hy x hx => by
      simpa only [abs_neg,abs_of_pos (hXpos y x hy hx),abs_of_pos (hYpos y hy)] using
        hEnv (-y) (hY y hy) (-x) (hX y x hx))
    (hNormInt F₂ hF₂) (hNormInt F₃ hF₃)
  change (∫ y in -B..-A, norm' F₂ y) ≤ _ ∧ (∫ y in -B..-A, norm' F₃ y) ≤ _ at hBound
  rw [hIntegral F₂,hIntegral F₃] at hBound
  simpa only [norm,abs_of_neg huN] using hBound

end CriticalCollapse.RrChainE
