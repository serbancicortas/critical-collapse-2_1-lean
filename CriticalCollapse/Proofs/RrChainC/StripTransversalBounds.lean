module

public import CriticalCollapse.Proofs.RrChainC.StripMixedEnergy

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.6–2.7): the two
incoming weights in the mixed-product estimate can be chosen
independently; every integral follows from closed-rectangle continuity. -/
theorem strip2B_powerCauchySchwarz {u uEnd VEnd V p q : ℝ}
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hV : VEnd ≤ V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (hg : ContinuousOn g (Icc u uEnd ×ˢ Icc VEnd V)) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(p+q)*|f (s,t)| * |g (s,t)|) ≤
      Real.sqrt (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(2*p)*f (s,t)^2) *
      Real.sqrt (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(2*q)*g (s,t)^2) := by
  let R := Icc u uEnd ×ˢ Icc VEnd V
  have hpos : ∀ z ∈ R, 0 < |z.1| :=
    fun z hz => abs_pos.mpr (hz.1.2.trans_lt huEnd).ne
  have hc (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^e) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun z hz => Or.inl (hpos z hz).ne')
  have hh := strip2B_rectangleCauchySchwarz hu hV ((hc p).mul hf) ((hc q).mul hg)
  simp only [Pi.mul_apply] at hh
  have hmul : ∀ z ∈ R,
      |(|z.1|^p*f z)| * |(|z.1|^q*g z)| = |z.1|^(p+q)*|f z| * |g z| := by
    intro z hz
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z.1) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z.1) _),Real.rpow_add (hpos z hz)]
    ring
  have hsquare (e : ℝ) (F : ℝ × ℝ → ℝ) : ∀ z ∈ R,
      (|z.1|^e*F z)^2 = |z.1|^(2*e)*F z^2 := by
    intro z _
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg z.1)]
    congr 2
    ring
  have hcongr {F G : ℝ × ℝ → ℝ} (h : ∀ z ∈ R, F z = G z) :
      (∫ s in u..uEnd, ∫ t in VEnd..V, F (s,t)) =
        ∫ s in u..uEnd, ∫ t in VEnd..V, G (s,t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at hs
    rw [uIcc_of_le hV] at ht
    exact h (s,t) ⟨hs,ht⟩
  rw [hcongr hmul,hcongr (hsquare p f),hcongr (hsquare q g)] at hh
  exact hh

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.6): a nonpositive
extra weight is extracted at the terminal cone T, retaining the factor
T^(a-1) required in the A2 argument. The opposite endpoint would not
bound this singular weight. -/
theorem strip2B_terminalWeightedIntegralComparison {u uEnd VEnd V p beta : ℝ}
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hV : VEnd ≤ V) (hbeta : beta ≤ 0)
    {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V)) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(p+beta)*f (s,t)^2) ≤
      |uEnd|^beta*(∫ s in u..uEnd, ∫ t in VEnd..V, |s|^p*f (s,t)^2) := by
  let R := Icc u uEnd ×ˢ Icc VEnd V
  have hpos : ∀ z ∈ R, 0 < |z.1| :=
    fun z hz => abs_pos.mpr (hz.1.2.trans_lt huEnd).ne
  have hc (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^e) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun z hz => Or.inl (hpos z hz).ne')
  have hleft := (hc (p+beta)).mul (hf.pow 2)
  have hright := ((hc p).mul (hf.pow 2)).const_mul (|uEnd|^beta)
  have hpoint : ∀ z ∈ R,
      |z.1|^(p+beta)*f z^2 ≤ |uEnd|^beta*(|z.1|^p*f z^2) := by
    intro z hz
    have hT : |uEnd| ≤ |z.1| := by
      rw [abs_of_neg huEnd,abs_of_neg (hz.1.2.trans_lt huEnd)]
      exact neg_le_neg hz.1.2
    have hp := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr huEnd.ne) hT hbeta
    rw [Real.rpow_add (hpos z hz)]
    have hh := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ |z.1|^p*f z^2 by positivity)
    nlinarith only [hh]
  have hLi := (strip2B_outerIntervalIntegrable hu hV hleft).1
  have hRi := (strip2B_outerIntervalIntegrable hu hV hright).1
  have hi := intervalIntegral.integral_mono_on (μ := volume) hu hLi hRi
    (fun s hs => by
      have hmap : ∀ t ∈ Icc VEnd V, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      exact intervalIntegral.integral_mono_on hV
        ((hleft.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
        ((hright.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
        (fun t ht => hpoint (s,t) (hmap t ht)))
  simpa only [Pi.mul_apply,Pi.pow_apply,intervalIntegral.integral_const_mul] using hi

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.6, first term):
the full weighted A2 mixed product is bounded by the incoming A2
slices and the H1 dissipation. The terminal factor is retained until
the strip-width relation is applied, exactly as in the corrected proof. -/
theorem strip2B_A2MixedTerm {u uEnd VEnd V a A D : ℝ}
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hV : VEnd ≤ V) (ha : a ≤ 1)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (hg : ContinuousOn g (Icc u uEnd ×ˢ Icc VEnd V))
    (hA : ∀ t ∈ Icc VEnd V, (∫ s in u..uEnd, |s|^a*f (s,t)^2) ≤ A)
    (hD : (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ D) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(a-1)*|f (s,t)| * |g (s,t)|) ≤
      Real.sqrt ((V-VEnd)*A) * Real.sqrt (|uEnd|^(a-1)*D) := by
  have hfirst := strip2B_integratedSliceEnergy hu huEnd hV hf hA
  have hsecond : (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(a-2)*g (s,t)^2) ≤
      |uEnd|^(a-1)*D := by
    have hh := strip2B_terminalWeightedIntegralComparison (p := (-1 : ℝ))
      hu huEnd hV (show a-1 ≤ 0 by linarith) hg
    have he : (-1 : ℝ)+(a-1) = a-2 := by ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hD (by positivity))
  have hCS := strip2B_powerCauchySchwarz (p := a/2) (q := (a-2)/2) hu huEnd hV hf hg
  have hp : a/2+(a-2)/2 = a-1 := by ring
  have hpa : 2*(a/2) = a := by ring
  have hqa : 2*((a-2)/2) = a-2 := by ring
  rw [hp,hpa,hqa] at hCS
  exact hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end CriticalCollapse.RrChainC
