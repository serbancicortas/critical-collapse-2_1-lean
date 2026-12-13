module

public import CriticalCollapse.Proofs.CtxHol.Transport
public import CriticalCollapse.Proofs.Ext154.Wrappers

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set MeasureTheory intervalIntegral

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.740), using
EXT:gronwall in its effective form: a continuous top jet with a
Volterra identity and linearly bounded forcing has the uniform edge bound. -/
theorem gt22_volterra_linear_bound {a b M A : ℝ} {f H : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (hM : 0 ≤ M) (hA : |f a| ≤ A)
    (hb : ∀ t ∈ Icc a b, |H t| ≤ M*(1+|f t|))
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, H s) :
    ∀ t ∈ Icc a b, |f t| ≤ (A+(b-a)*M)*Real.exp (M*(t-a)) := by
  apply CtxHol.ctxHol_transport_bound hf.abs hM hM
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  calc |f t| = |f a + ∫ s in a..t, H s| := by rw [heq t ht]
    _ ≤ |f a|+|∫ s in a..t, H s| := abs_add_le _ _
    _ ≤ A+∫ s in a..t, |H s| :=
      add_le_add hA (abs_integral_le_integral_abs ht.1)
    _ ≤ A+∫ s in a..t, (M*|f s|+M) := by
      apply add_le_add le_rfl
      apply integral_mono_on ht.1
      · exact (hH.mono hsub).abs.intervalIntegrable_of_Icc ht.1
      · exact ((continuousOn_const.mul (hf.mono hsub).abs).add
          continuousOn_const).intervalIntegrable_of_Icc ht.1
      · intro s hs
        nlinarith only [hb s (hsub hs)]

end CriticalCollapse.Gt22Fp166
