module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundFields
public import CriticalCollapse.Section3.ZC

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211

/-- Graph node BG-CEPS-B1P: the exact relative background formula on the whole wider z-1
strip. The solution and centre data are the qualitative source hypotheses
of Prop. 3.1 at z-1; all estimates are proved from landed general-K
results. The unproved BG-STRIP input retains equality of all three
centre-gauge fields, including the lapse. Constants precede the cone,
the source solution, and the background. -/
theorem bgCepsB1p_of_inputs (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ)
    (hΛ : Λ < 0) (hc : c^2 = 1-1/(2*(n:ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn
      ∀ ΩI rI φI Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D ΩI rI φI →
      HasCenterData D (phiCenterLog c) ΩI rI φI →
      ∀ (hBGStrip : EqOn ΩI Ωbg D ∧ EqOn rI rbg D ∧ EqOn φI φbg D),
      ∀ p ∈ D, ∃ e : ℝ,
        partialV D (fun q => Real.log (renormLapse D Ωbg rbg q)) p =
          (c^2/|p.2|)*((1-Real.sqrt (|p.2|/|p.1|))/(1+Real.sqrt (|p.2|/|p.1|)))*(1+e) ∧
        |e| ≤ C*|p.1|^(2-c^2*(c^2+1)) := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hdiv : 1/(2*(n:ℝ)) ≤ (1/8:ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hc0 : 3/4 ≤ c^2 := by rw [hc]; linarith
  have hc1 : c^2 < 1 := by
    have : 0 < 1/(2*(n:ℝ)) := by positivity
    rw [hc]
    linarith
  have hK : 0 < (4:ℝ)^(zC c-1)*|Λ|^(1/c^2) := by
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    exact Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _
  obtain ⟨U,hU,C,hC,H⟩ := bgCepsB1p_solution c Λ _ hΛ hc0 hc1 hK
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn D ΩI rI φI Ωbg rbg φbg hs hdata hBGStrip p hp
  obtain ⟨e,he,hbound⟩ := H uIn huIn ΩI rI φI hs hdata p hp
  have hlog : EqOn
      (fun q => Real.log (renormLapse D ΩI rI q))
      (fun q => Real.log (renormLapse D Ωbg rbg q)) D := by
    intro q hq
    dsimp only [renormLapse]
    rw [hBGStrip.1 hq,partialV_congr hBGStrip.2.1 hq]
  exact ⟨e,(partialV_congr hlog hp).symm.trans he,hbound⟩

end CriticalCollapse.MiscBGA
