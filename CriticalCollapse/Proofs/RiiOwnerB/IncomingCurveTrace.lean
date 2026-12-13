module

public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiPowers
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Riia291.Exponents

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(d)): the full actual curve
datum implies the incoming leading trace, for either canonical sign.
The coefficient uses only the standing datum and the source curve constant. -/
theorem incoming_curve_trace_bound {n : ℕ} (hn : 4 ≤ n) {c Λ uIn A : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hA : 0 ≤ A)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ)
    {u : ℝ} (hu : u ∈ Ico uIn 0) :
    |partialU (regionI c Λ uIn) φ (u,vCurve c Λ u) - c/(|u|)| ≤
      (A + Real.sqrt (Riid288.curveK c Λ)) * |u| ^ (1-alphaC c) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < |u| := abs_pos.mpr hu.2.ne
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu.2]; linarith [huIn.1,hu.1]
  have hc0 : 0 < c ^ 2 := by rw [hc]; exact div_pos (by linarith) (by positivity)
  have hc1 : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hα : 0 ≤ alphaC c := by dsimp [alphaC]; positivity
  have hβhalf : 2-alphaC c ≤ 1/2 := by
    have H := (b8_interpolation_exponents (n : ℝ) hnR).2.1
    rw [← (Riia291.choiceDelta_parameters hn hc).1] at H
    exact H
  have hpowErr : |u| ^ (1-alphaC c+alphaC c/(2*c^2)) ≤ |u| ^ (1-alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by
      have H : 0 ≤ alphaC c/(2*c^2) := div_nonneg hα (by positivity)
      linarith)
  have hpowLead : |u| ^ ((c^2-1)/2) ≤ |u| ^ (1-alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by nlinarith [sq_nonneg c])
  have hratio : vCurve c Λ u/u = Riid288.curveK c Λ * |u| ^ (c^2+1) := by
    calc
      _ = -(Riid288.curveK c Λ * |u| ^ (c^2+2))/(-|u|) := by
        rw [Riid288.vCurve_eq hc0,abs_of_neg hu.2,neg_neg]
      _ = (Riid288.curveK c Λ * |u| ^ (c^2+2))/|u| := neg_div_neg_eq _ _
      _ = _ := by
        rw [div_eq_mul_inv,← Real.rpow_neg_one]
        calc
          _ = Riid288.curveK c Λ * (|u| ^ (c^2+2)*|u| ^ (-1:ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hx]; congr 2; ring
  have hroot : Real.sqrt (vCurve c Λ u/u) = Real.sqrt (Riid288.curveK c Λ) *
      |u| ^ ((c^2+1)/2) := by
    rw [hratio,Real.sqrt_mul (Riid288.curveK_pos c hΛ).le]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hx.le]
    congr 2
    ring
  have hcX : |c/(|u|)| ≤ |u| ^ (-1:ℝ) := by
    rw [abs_div,abs_of_pos hx,Real.rpow_neg_one]
    exact (div_le_div_of_nonneg_right hcn hx.le).trans_eq (one_div _)
  have hleading : |(c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)) - c/(|u|)| ≤
      Real.sqrt (Riid288.curveK c Λ) * |u| ^ (1-alphaC c) := by
    have he : (c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)) - c/(|u|) =
        -((c/(|u|))*Real.sqrt (vCurve c Λ u/u)) := by ring
    rw [he,abs_neg,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),hroot]
    apply (mul_le_mul_of_nonneg_right hcX (by positivity)).trans
    calc
      _ = Real.sqrt (Riid288.curveK c Λ) * (|u| ^ (-1:ℝ)*|u| ^ ((c^2+1)/2)) := by ring
      _ = Real.sqrt (Riid288.curveK c Λ) * |u| ^ ((c^2-1)/2) := by
        rw [← Real.rpow_add hx]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpowLead (Real.sqrt_nonneg _)
  have hd := (hdata (u,vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩)).2.1
  have hsign : -c/u = c/(|u|) := by rw [abs_of_neg hu.2]; ring
  rw [hsign] at hd
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hpowErr hA)
  calc
    _ ≤ |partialU (regionI c Λ uIn) φ (u,vCurve c Λ u) -
        (c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u))| +
        |(c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)) - c/(|u|)| := by
      have H := abs_add_le (partialU (regionI c Λ uIn) φ (u,vCurve c Λ u) -
        (c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)))
        ((c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)) - c/(|u|))
      simpa only [sub_add_sub_cancel] using H
    _ ≤ A*|u| ^ (1-alphaC c) + Real.sqrt (Riid288.curveK c Λ)*|u| ^ (1-alphaC c) :=
      add_le_add hd' hleading
    _ = _ := by ring

end CriticalCollapse.RiiOwnerB
