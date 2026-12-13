module

public import CriticalCollapse.Proofs.Cxt273.FourthTraceBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass Cxt273
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative restart-gauge gluing
(619–622): numerical piece Holder and fourth-radius
sup caps give the full gauge Holder cap with the source overlap
coefficient. No compact high cap is introduced into the coefficients. -/
theorem c3Upg_restartGauge_holder_le {u τ t eta β H1 H2 B : ℝ} {G : ℝ → ℝ}
    (hη : 0 < eta) (hβ : 0 ≤ β) (hu : u ≤ τ-eta/2) (hτt : τ < t)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hB : 0 ≤ B)
    (hG : ContDiffOn ℝ 4 G (Icc u t))
    (hOld : holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ)) ≤ ENNReal.ofReal H1)
    (hFar : holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t)) ≤ ENNReal.ofReal H2)
    (hSup : ∀ x ∈ Icc u t, |iteratedDerivWithin 4 G (Icc u t) x/2| ≤ B) :
    holderSemi1 β (Icc u t) (iteratedDerivWithin 4 G (Icc u t)) ≤
      ENNReal.ofReal (2*max H1 H2+4*(2/eta)^β*B) := by
  have h1 : (holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ))).toReal ≤ H1 := by
    simpa only [ENNReal.toReal_ofReal hH1] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hOld
  have h2 : (holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t))).toReal ≤ H2 := by
    simpa only [ENNReal.toReal_ofReal hH2] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hFar
  have hsup : sSup ((fun x => |iteratedDerivWithin 4 G (Icc u t) x/2|) '' Icc u t) ≤ B :=
    Real.sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact hSup x hx) hB
  apply (fourth_holder_glue_le hη hβ hu hτt hG
    (hOld.trans_lt ENNReal.ofReal_lt_top) (hFar.trans_lt ENNReal.ofReal_lt_top)).trans
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add (mul_le_mul_of_nonneg_left (max_le_max h1 h2) (by norm_num))
    (mul_le_mul_of_nonneg_left hsup (by positivity))

end CriticalCollapse.Upg277
