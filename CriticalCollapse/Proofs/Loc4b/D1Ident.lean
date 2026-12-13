module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.D1Sol

/-!
# GT-CT-D1: `D[H] = W` on `Δ_J`

`D[H](ρ,t) = ½∫₀^ρ ∫_{t−(ρ−σ)}^{t+(ρ−σ)} H(σ,τ) dτ dσ` (landed `Abel.sideD`) equals
`W(ρ,t) = ½∫₀^ρ (P₊ + P₋)(r,t) dr`: split the inner integral at `τ = t`, substitute
`τ = t ± (r − σ)`, and swap the order of integration over the triangle `0 ≤ σ ≤ r ≤ ρ`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Filter Topology Loc4 Abel intervalIntegral

/-- `ρ ∫₀¹ f(sρ) ds = ∫₀^ρ f`. -/
theorem scale_int (f : ℝ → ℝ) (ρ : ℝ) : ρ * ∫ s in (0 : ℝ)..1, f (s * ρ) = ∫ r in (0 : ℝ)..ρ, f r := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · have e : ∫ s in (0 : ℝ)..1, f (s * ρ) = ∫ s in (0 : ℝ)..1, f (ρ * s) :=
      integral_congr fun s _ => by simp only [mul_comm s ρ]
    rw [e, intervalIntegral.integral_comp_mul_left f hρ]
    simp [smul_eq_mul, hρ]

/-- Swapping the order of integration over the triangle `0 ≤ σ ≤ r ≤ ρ`. -/
theorem triangle_swap {ρ : ℝ} (hρ : 0 ≤ ρ) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ρ}) :
    ∫ σ in (0 : ℝ)..ρ, ∫ r in σ..ρ, K σ r = ∫ r in (0 : ℝ)..ρ, ∫ σ in (0 : ℝ)..r, K σ r := by
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ρ} with hT
  have hcl : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hTc : IsCompact T :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := ρ)).prod (isCompact_Icc (a := (0 : ℝ)) (b := ρ))).of_isClosed_subset
      hcl (fun q hq => ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, ⟨hq.1.trans hq.2.1, hq.2.2⟩⟩)
  set F2 : ℝ → ℝ → ℝ := fun σ r => if σ ≤ r then K σ r else 0 with hF2
  have hint : MeasureTheory.IntegrableOn (Function.uncurry F2) (uIoc 0 ρ ×ˢ uIoc 0 ρ) := by
    have h1 : MeasureTheory.Integrable (T.indicator (Function.uncurry K)) :=
      (hK.integrableOn_compact hTc).integrable_indicator hcl.measurableSet
    refine h1.integrableOn.congr_fun ?_ (measurableSet_uIoc.prod measurableSet_uIoc)
    rintro ⟨a, b⟩ hq
    rw [uIoc_of_le hρ] at hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
    by_cases h : a ≤ b
    · have hqT : ((a, b) : ℝ × ℝ) ∈ T := ⟨h1.le, h, h4⟩
      rw [Set.indicator_of_mem hqT]
      simp [F2, h]
    · have hqT : ((a, b) : ℝ × ℝ) ∉ T := fun hq' => h hq'.2.1
      rw [Set.indicator_of_notMem hqT]
      simp [F2, h]
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hint
  have hc : ∀ σ ∈ uIcc 0 ρ, ∫ r in (0 : ℝ)..ρ, F2 σ r = ∫ r in σ..ρ, K σ r := by
    intro σ hσ
    rw [uIcc_of_le hρ] at hσ
    have hKσ : ContinuousOn (fun r => K σ r) (Icc σ ρ) :=
      hK.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
        (fun r hr => ⟨hσ.1, hr.1, hr.2⟩)
    have e1 : EqOn (fun _ => (0 : ℝ)) (F2 σ) (uIoo 0 σ) := by
      intro r hr
      rw [uIoo_of_le hσ.1] at hr
      simp [F2, not_le.2 hr.2]
    have e2 : EqOn (fun r => K σ r) (F2 σ) (uIoo σ ρ) := by
      intro r hr
      rw [uIoo_of_le hσ.2] at hr
      simp [F2, hr.1.le]
    have I1 : IntervalIntegrable (F2 σ) MeasureTheory.volume 0 σ :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo e1
    have I2 : IntervalIntegrable (F2 σ) MeasureTheory.volume σ ρ :=
      (hKσ.intervalIntegrable_of_Icc hσ.2).congr_uIoo e2
    rw [← integral_add_adjacent_intervals I1 I2,
      integral_congr_Ioo_of_le hσ.1 (fun r hr => (e1 (by rwa [uIoo_of_le hσ.1])).symm),
      integral_congr_Ioo_of_le hσ.2 (fun r hr => (e2 (by rwa [uIoo_of_le hσ.2])).symm)]
    simp
  have hd : ∀ r ∈ uIcc 0 ρ, ∫ σ in (0 : ℝ)..ρ, F2 σ r = ∫ σ in (0 : ℝ)..r, K σ r := by
    intro r hr
    rw [uIcc_of_le hρ] at hr
    have hKr : ContinuousOn (fun σ => K σ r) (Icc 0 r) :=
      hK.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
        (fun σ hσ => ⟨hσ.1, hσ.2, hr.2⟩)
    have e1 : EqOn (fun σ => K σ r) (fun σ => F2 σ r) (uIoo 0 r) := by
      intro σ hσ
      rw [uIoo_of_le hr.1] at hσ
      simp [F2, hσ.2.le]
    have e2 : EqOn (fun _ => (0 : ℝ)) (fun σ => F2 σ r) (uIoo r ρ) := by
      intro σ hσ
      rw [uIoo_of_le hr.2] at hσ
      simp [F2, not_le.2 hσ.1]
    have I1 : IntervalIntegrable (fun σ => F2 σ r) MeasureTheory.volume 0 r :=
      (hKr.intervalIntegrable_of_Icc hr.1).congr_uIoo e1
    have I2 : IntervalIntegrable (fun σ => F2 σ r) MeasureTheory.volume r ρ :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo e2
    rw [← integral_add_adjacent_intervals I1 I2,
      integral_congr_Ioo_of_le hr.1 (fun σ hσ => (e1 (by rwa [uIoo_of_le hr.1])).symm),
      integral_congr_Ioo_of_le hr.2 (fun σ hσ => (e2 (by rwa [uIoo_of_le hr.2])).symm)]
    simp
  calc ∫ σ in (0 : ℝ)..ρ, ∫ r in σ..ρ, K σ r = ∫ σ in (0 : ℝ)..ρ, ∫ r in (0 : ℝ)..ρ, F2 σ r :=
        integral_congr fun σ hσ => (hc σ hσ).symm
    _ = ∫ r in (0 : ℝ)..ρ, ∫ σ in (0 : ℝ)..ρ, F2 σ r := hswap
    _ = _ := integral_congr fun r hr => hd r hr

theorem mem_side_plus {t₀ δ ρ t σ r : ℝ} (hp : (ρ, t) ∈ sideTriangle t₀ δ) (h0 : 0 ≤ σ)
    (h1 : σ ≤ r) (h2 : r ≤ ρ) : (σ, t + (r - σ)) ∈ sideTriangle t₀ δ := by
  have := sideTriangle_cone hp ⟨h0, h1.trans h2⟩ (s := -(r - σ))
    (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
  convert this using 2
  ring

theorem mem_side_minus {t₀ δ ρ t σ r : ℝ} (hp : (ρ, t) ∈ sideTriangle t₀ δ) (h0 : 0 ≤ σ)
    (h1 : σ ≤ r) (h2 : r ≤ ρ) : (σ, t - (r - σ)) ∈ sideTriangle t₀ δ :=
  sideTriangle_cone hp ⟨h0, h1.trans h2⟩ (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- `P_c(r,t) = ∫₀^r H(σ, t + c(r−σ)) dσ`. -/
theorem charP_eq_integral (c : ℝ) (H : ℝ × ℝ → ℝ) (r t : ℝ) :
    charP c H (r, t) = ∫ σ in (0 : ℝ)..r, H (σ, t + c * (r - σ)) := by
  rw [charP, chI, ← scale_int (fun σ => H (σ, t + c * (r - σ))) r]
  congr 1
  refine integral_congr fun s _ => ?_
  simp only [chW, charMap, pow_zero, mul_one]
  ring_nf

/-- `D[H] = W` on `Δ_J`, for `H ∈ C⁰(Δ_J)`. -/
theorem sideD_eq_solW {t₀ δ : ℝ} {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) : sideD H p = solW H p := by
  obtain ⟨ρ, t⟩ := p
  have hρ : 0 ≤ ρ := hp.1
  set K : ℝ → ℝ → ℝ := fun σ r => H (σ, t + (r - σ)) + H (σ, t - (r - σ)) with hKdef
  have hK : ContinuousOn (Function.uncurry K) {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ρ} := by
    refine ContinuousOn.add ?_ ?_
    · exact hH.comp (by fun_prop) (fun q hq => mem_side_plus hp hq.1 hq.2.1 hq.2.2)
    · exact hH.comp (by fun_prop) (fun q hq => mem_side_minus hp hq.1 hq.2.1 hq.2.2)
  -- inner integral of `D[H]`
  have hin : ∀ σ ∈ uIcc 0 ρ, ∫ τ in (t - (ρ - σ))..(t + (ρ - σ)), H (σ, τ) =
      ∫ r in σ..ρ, K σ r := by
    intro σ hσ
    rw [uIcc_of_le hρ] at hσ
    have hHσ : ContinuousOn (fun τ => H (σ, τ)) (Icc (t - (ρ - σ)) (t + (ρ - σ))) := by
      refine hH.comp (by fun_prop) (fun τ hτ => ?_)
      have := sideTriangle_cone hp hσ (s := t - τ) (abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      simpa using this
    have Ia : IntervalIntegrable (fun τ => H (σ, τ)) MeasureTheory.volume (t - (ρ - σ)) t :=
      (hHσ.mono (Icc_subset_Icc le_rfl (by linarith [hσ.2]))).intervalIntegrable_of_Icc
        (by linarith [hσ.2])
    have Ib : IntervalIntegrable (fun τ => H (σ, τ)) MeasureTheory.volume t (t + (ρ - σ)) :=
      (hHσ.mono (Icc_subset_Icc (by linarith [hσ.2]) le_rfl)).intervalIntegrable_of_Icc
        (by linarith [hσ.2])
    have hplus : ∫ r in σ..ρ, H (σ, t + (r - σ)) = ∫ τ in t..(t + (ρ - σ)), H (σ, τ) := by
      have := intervalIntegral.integral_comp_add_right (fun τ => H (σ, τ)) (t - σ) (a := σ) (b := ρ)
      rw [show σ + (t - σ) = t by ring, show ρ + (t - σ) = t + (ρ - σ) by ring] at this
      rw [← this]
      exact integral_congr fun r _ => by congr 2; ring
    have hminus : ∫ r in σ..ρ, H (σ, t - (r - σ)) = ∫ τ in (t - (ρ - σ))..t, H (σ, τ) := by
      have := intervalIntegral.integral_comp_sub_left (fun τ => H (σ, τ)) (t + σ) (a := σ) (b := ρ)
      rw [show t + σ - ρ = t - (ρ - σ) by ring, show t + σ - σ = t by ring] at this
      rw [← this]
      exact integral_congr fun r _ => by congr 2; ring
    have Ip : IntervalIntegrable (fun r => H (σ, t + (r - σ))) MeasureTheory.volume σ ρ :=
      (hH.comp (by fun_prop) (fun r hr => mem_side_plus hp hσ.1 hr.1 hr.2) :
        ContinuousOn (fun r => H (σ, t + (r - σ))) (Icc σ ρ)).intervalIntegrable_of_Icc hσ.2
    have Im : IntervalIntegrable (fun r => H (σ, t - (r - σ))) MeasureTheory.volume σ ρ :=
      (hH.comp (by fun_prop) (fun r hr => mem_side_minus hp hσ.1 hr.1 hr.2) :
        ContinuousOn (fun r => H (σ, t - (r - σ))) (Icc σ ρ)).intervalIntegrable_of_Icc hσ.2
    rw [← integral_add_adjacent_intervals Ia Ib, hKdef, integral_add Ip Im, hplus, hminus]
    ring
  -- inner integral of `W`
  have hout : ∀ r ∈ uIcc 0 ρ, ∫ σ in (0 : ℝ)..r, K σ r = charF H (r, t) := by
    intro r hr
    rw [uIcc_of_le hρ] at hr
    have Ip : IntervalIntegrable (fun σ => H (σ, t + (r - σ))) MeasureTheory.volume 0 r :=
      (hH.comp (by fun_prop) (fun σ hσ => mem_side_plus hp hσ.1 hσ.2 hr.2) :
        ContinuousOn (fun σ => H (σ, t + (r - σ))) (Icc 0 r)).intervalIntegrable_of_Icc hr.1
    have Im : IntervalIntegrable (fun σ => H (σ, t - (r - σ))) MeasureTheory.volume 0 r :=
      (hH.comp (by fun_prop) (fun σ hσ => mem_side_minus hp hσ.1 hσ.2 hr.2) :
        ContinuousOn (fun σ => H (σ, t - (r - σ))) (Icc 0 r)).intervalIntegrable_of_Icc hr.1
    rw [hKdef, integral_add Ip Im, charF, charP_eq_integral, charP_eq_integral]
    congr 1
    · exact integral_congr fun σ _ => by congr 2; ring
    · exact integral_congr fun σ _ => by congr 2; ring
  have hW : solW H (ρ, t) = (1 / 2) * ∫ r in (0 : ℝ)..ρ, charF H (r, t) := by
    rw [solW, ← scale_int (fun r => charF H (r, t)) ρ]
    congr 2
    refine integral_congr fun s _ => ?_
    simp [scaleRho]
  rw [hW, sideD, integral_congr hin, triangle_swap hρ hK, integral_congr hout]

end Loc4b
end CriticalCollapse
