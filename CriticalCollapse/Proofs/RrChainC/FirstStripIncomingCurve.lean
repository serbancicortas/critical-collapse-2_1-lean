module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.RrChainC

open Set NCData Rrx294

/-- RR-64-B1 (RR64B-CLOSE §4.1, source L.1308): the standing
curve-C scalar datum implies the first-strip incoming trace for a
real perturbed index. The coefficient depends on the matching-curve
coefficient and the standing A. -/
theorem rr64b1_realIncomingCurveTrace {c Λ uIn A : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hA : 0 ≤ A)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn D A Ω r φ)
    {u : ℝ} (hu : u ∈ Ico uIn 0) :
    abs (partialU D φ (u,vCurve c Λ u) - c / |u|) ≤
      (A + Real.sqrt (Riid288.curveK c Λ)) * |u| ^ (1-alphaC c) := by
  have hx : 0 < |u| := abs_pos.mpr hu.2.ne
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu.2]; linarith [huIn.1,hu.1]
  have hc0 : 0 < c ^ 2 := by linarith only [hc]
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hα : 0 ≤ alphaC c := by dsimp [alphaC]; positivity
  have hpowErr : |u| ^ (1-alphaC c+alphaC c/(2*c^2)) ≤ |u| ^ (1-alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by
      have H : 0 ≤ alphaC c/(2*c^2) := div_nonneg hα (by positivity)
      linarith)
  have hpowLead : |u| ^ ((c^2-1)/2) ≤ |u| ^ (1-alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by
      dsimp [alphaC]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c^2+5/4 by positivity)])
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
    _ ≤ |partialU D φ (u,vCurve c Λ u) -
        (c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u))| +
        |(c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)) - c/(|u|)| := by
      have H := abs_add_le (partialU D φ (u,vCurve c Λ u) -
        (c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)))
        ((c/(|u|))*(1-Real.sqrt (vCurve c Λ u/u)) - c/(|u|))
      simpa only [sub_add_sub_cancel] using H
    _ ≤ A*|u| ^ (1-alphaC c) + Real.sqrt (Riid288.curveK c Λ)*|u| ^ (1-alphaC c) :=
      add_le_add hd' hleading
    _ = _ := by ring


/-- RR-64-B1 (RR64B-CLOSE §4.1, source L.1308 and L.1705):
one constant bounds the incoming scalar trace and a second bounds
the negative power-chart width for every admissible perturbed index. -/
theorem rr64b1_incomingCurveUniform {n : ℕ} (hn : 4 ≤ n) {Λ A : ℝ}
    (hΛ : Λ < 0) (hA : 0 ≤ A) :
    ∃ K ≥ 1, ∃ T > 0, ∀ c eps : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      eps ∈ Ioc (0 : ℝ) (1/16) → ∀ uIn ∈ Ico (-1 : ℝ) 0,
      let d := cEps c eps
      3/4 ≤ d^2 →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      HasCurveCData d Λ uIn D A Ω r φ →
      ∀ u ∈ Ico uIn 0,
        abs (partialU D φ (u,vCurve d Λ u) - d / |u|) ≤ T*|u|^(1-alphaC d) ∧
        |firstStripPowerV c eps (vCurve d Λ u)| ≤ K*|u|^(2-alphaC d) ∧
        firstStripIndex c eps ≤ n := by
  obtain ⟨_,_,Khi,hKhi,hK⟩ := rrP_uniformCurveCoefficient hn hΛ
  refine ⟨1+Khi,by linarith only [hKhi],A+Real.sqrt Khi,by positivity,?_⟩
  intro c eps hc he uIn huIn d hd D Ω r φ hData u hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcEq : c^2 = 1 - 1 / (2 * (n:ℝ)) := by rw [hc]; field_simp
  have hc1 : c^2 < 1 := by rw [hcEq]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have hdc : d^2 ≤ c^2 := by
    have h := (sq_le_sq₀ (abs_nonneg d) (abs_nonneg c)).2
      (show |d| ≤ |c| by
        change |(1-eps)*c| ≤ |c|
        rw [abs_mul,abs_of_nonneg (by linarith only [he.2] : 0 ≤ 1-eps)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he.1]))
    simpa only [sq_abs] using h
  have hd1 := hdc.trans_lt hc1
  have hd0 : 0 < d^2 := by linarith only [hd]
  have hKd : Riid288.curveK d Λ ≤ Khi := (hK c eps hc he.1.le he.2).2
  refine ⟨(rr64b1_realIncomingCurveTrace hd hd1 hΛ huIn hA hData hu).trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (add_le_add_right (Real.sqrt_le_sqrt hKd) A) (by positivity)
  · have hKe : Riid288.curveK d Λ ^ (1-d^2) ≤ 1+Khi := by
      by_cases hs : Riid288.curveK d Λ ≤ 1
      · exact (Real.rpow_le_one (Riid288.curveK_pos d hΛ).le hs (sub_nonneg.mpr hd1.le)).trans
          (by linarith only [hKhi])
      · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs)
          (show 1-d^2 ≤ 1 by linarith only [hd0])
        rw [Real.rpow_one] at hh
        exact hh.trans (by linarith only [hKd])
    have hexp : 1 / (2 * firstStripIndex c eps) = 1-d^2 := by
      change 1 / (2 * (1 / (2 * (1-d^2)))) = 1-d^2
      field_simp [sub_ne_zero.mpr hd1.ne']
    unfold firstStripPowerV
    rw [hexp,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Riid288.vCurve_eq hd0,abs_neg,abs_of_nonneg (mul_nonneg (Riid288.curveK_pos d hΛ).le (Real.rpow_nonneg (abs_nonneg u) _)),
      Real.mul_rpow (Riid288.curveK_pos d hΛ).le (by positivity),← Real.rpow_mul (abs_nonneg u),
      show (d^2+2)*(1-d^2) = 2-alphaC d by dsimp [alphaC]; ring]
    exact mul_le_mul_of_nonneg_right hKe (by positivity)
  · change 1 / (2 * (1-d^2)) ≤ (n:ℝ)
    apply (div_le_iff₀ (by positivity : 0 < 2*(1-d^2))).2
    have hbase : (n:ℝ) * (2 * (1-c^2)) = 1 := by rw [hcEq]; field_simp; ring
    calc
      1 = (n:ℝ) * (2 * (1-c^2)) := hbase.symm
      _ ≤ (n:ℝ) * (2 * (1-d^2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hdc]) hn0.le


/-- RR-64-B1 (RR64B-CLOSE §4, WM): the matching-curve power raised
to the real index is at most the square root of the curve coefficient
times the incoming radius scale. -/
theorem rr64b1_matchingCurvePower {c Λ eps u : ℝ} (hΛ : Λ < 0)
    (hd0 : 0 < (cEps c eps)^2) (hd1 : (cEps c eps)^2 < 1) (hu : |u| ≤ 1) :
    |firstStripPowerV c eps (vCurve (cEps c eps) Λ u)|^(firstStripIndex c eps) ≤
      Real.sqrt (Riid288.curveK (cEps c eps) Λ) * |u| := by
  let d := cEps c eps
  let m := firstStripIndex c eps
  have hm : 0 < m := by
    change 0 < 1/(2*(1-d^2))
    exact div_pos one_pos (mul_pos (by norm_num) (sub_pos.mpr hd1))
  have hpow : (1/(2*m))*m = 1/2 := by field_simp [hm.ne']
  change |- |vCurve d Λ u|^(1/(2*m))|^m ≤ _
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), hpow, Riid288.vCurve_eq hd0, abs_neg,
    abs_of_nonneg (mul_nonneg (Riid288.curveK_pos d hΛ).le (Real.rpow_nonneg (abs_nonneg u) _)),
    Real.mul_rpow (Riid288.curveK_pos d hΛ).le (Real.rpow_nonneg (abs_nonneg u) _),
    ← Real.rpow_mul (abs_nonneg u), ← Real.sqrt_eq_rpow]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le (abs_nonneg u) with hz | hpos
  · rw [← hz,Real.zero_rpow (by linarith only [hd0] : (d^2+2)*(1/2) ≠ 0)]
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hu
      (by linarith only [hd0] : 1 ≤ (d^2+2)*(1/2))

end CriticalCollapse.RrChainC
