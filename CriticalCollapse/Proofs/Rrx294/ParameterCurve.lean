module

public import CriticalCollapse.Proofs.Ria279.ClippedParametersEight
public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem NCData Riabc272

/-- Source main-2026-12-04.tex L.2636-L.2646: the original outgoing
coordinate of the epsilon separating-curve endpoint. -/
noncomputable def epsilonSeam (c Λ eps : ℝ) : ℝ := vCurveEps c Λ eps (uEps eps)

/-- Source main-2026-12-04.tex L.2636-L.2646: the background V-coordinate
of the epsilon separating-curve endpoint. -/
noncomputable def epsilonVSeam (n : ℕ) (c Λ eps : ℝ) : ℝ :=
  -|epsilonSeam c Λ eps| ^ (1 / (2 * (n : ℝ)))

/-- Graph nodes RR-P, P4/P5 / P:region-ii-epsilon-part-2-proposition#parameter-comparabilities
: the epsilon curve coefficient has positive
uniform bounds on the landed compact parameter box, before c and epsilon. -/
theorem rrP_uniformCurveCoefficient {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ Klo > 0, ∃ Khi > 0, ∀ c eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 ≤ eps → eps ≤ 1/16 →
      Klo ≤ curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps ≤ Khi := by
  obtain ⟨hcompact,hsub⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htop : (3/4 : ℝ) ≤ 1-1/(2*(n : ℝ)) := by
    have hh : 1/(2*(n : ℝ)) ≤ 1/8 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have hne : (campaignParameters n Λ).Nonempty := by
    refine ⟨(3/4, (4 : ℝ)^(-2 : ℝ)*|Λ|^(1/(3/4 : ℝ))), ?_⟩
    exact ⟨(3/4,-2), ⟨⟨le_rfl,htop⟩,⟨by norm_num,le_rfl⟩⟩,rfl⟩
  obtain ⟨p0,hp0,hmin⟩ := hcompact.exists_isMinOn hne continuousOn_snd
  obtain ⟨p1,hp1,hmax⟩ := hcompact.exists_isMaxOn hne continuousOn_snd
  refine ⟨p0.2,(hsub hp0).2.2,p1.2,(hsub hp1).2.2,?_⟩
  intro c eps hc he0 he1
  have hp := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he0 he1
  exact ⟨hmin hp,hmax hp⟩

/-- Graph node RR-P, P5(i) / P:region-ii-epsilon-part-2-proposition#parameter-comparabilities
(arXiv v1 L.2703-2705): the exact source V-epsilon formula, with the actual
curve coefficient rather than an independent positive parameter. -/
theorem rrP_epsilonVSeam_formula {n : ℕ} {c Λ eps : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) :
    |epsilonVSeam n c Λ eps| =
      (curveCoeffEps c Λ eps) ^ (1/(2*(n : ℝ))) *
        |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < curveCoeffEps c Λ eps := mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
  have hratio : alphaEps c eps / (cEps c eps)^2 = (cEps c eps)^2+1 := by
    unfold alphaEps
    field_simp
  have hcurve : epsilonSeam c Λ eps =
      -(curveCoeffEps c Λ eps * |uEps eps| ^ ((cEps c eps)^2+2)) := by
    unfold epsilonSeam vCurveEps curveCoeffEps
    rw [hratio]
    ring
  have hnn : 0 ≤ curveCoeffEps c Λ eps * |uEps eps| ^ ((cEps c eps)^2+2) := by positivity
  unfold epsilonVSeam
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hcurve,
    abs_neg,abs_of_nonneg hnn,Real.mul_rpow hK.le (by positivity),
    ← Real.rpow_mul (abs_nonneg _)]
  congr 2
  ring

end CriticalCollapse.Rrx294
