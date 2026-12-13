module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundB1P
public import CriticalCollapse.Proofs.Ria279.UniformRootSeven

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211 Riabc272

/-- Graph node BG-CEPS-B1P: the landed
uniform Region I theorem constructs the source solution on the actual
z-1 strip. No enlarged-domain solution, data, or error estimate is assumed.
Its entire three-field BG-STRIP identity with the background remains the
explicit predecessor input. Constants and the source witness are chosen
before the background and its identity proof. -/
theorem bgCepsB1p_background_of_inputs (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ)
    (hΛ : Λ < 0) (hc : c^2 = 1-1/(2*(n:ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn
      ∃ ΩI rI φI : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D ΩI rI φI) ∧
      HasCenterData D (phiCenterLog c) ΩI rI φI ∧
      ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      EqOn ΩI Ωbg D ∧ EqOn rI rbg D ∧ EqOn φI φbg D →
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
  have hcp : 0 < c^2 := by linarith
  have hz : zC c-1 ∈ Icc (-4:ℝ) (-2) := by
    have hi : 1/(2*c^2) ≤ (1:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hp : 0 ≤ 1/(2*c^2) := by positivity
    dsimp only [zC]
    constructor <;> linarith
  have hparam : (c^2,(4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) ∈ campaignParameters n Λ :=
    ⟨(c^2,zC c-1),⟨⟨hc0,hc.le⟩,hz⟩,rfl⟩
  obtain ⟨_,_,_,_,UR,hUR,_,HR⟩ := Ria279.rr63aU hn hΛ
  obtain ⟨UB,hUB,C,hC,HB⟩ := bgCepsB1p_of_inputs n hn c Λ hΛ hc
  let U := min UR UB
  refine ⟨U,lt_min hUR hUB,C,hC,?_⟩
  intro uIn huIn D
  have hR : |uIn| ≤ UR := by
    rw [abs_of_neg huIn.2]
    have := min_le_left UR UB
    linarith only [huIn.1,this]
  obtain ⟨ΩI,rI,φI,hsol,hdata,_⟩ := HR c _ uIn hparam huIn.2 hR
  refine ⟨ΩI,rI,φI,hsol,hdata,?_⟩
  intro Ωbg rbg φbg hBGStrip
  apply HB uIn ⟨?_,huIn.2⟩ ΩI rI φI Ωbg rbg φbg (hsol 2 le_rfl) hdata hBGStrip
  have := min_le_right UR UB
  linarith only [huIn.1,this]

end CriticalCollapse.MiscBGA
