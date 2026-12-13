module

public import CriticalCollapse.Proofs.Skel.RR_F1_RI

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem MiscBGB NCData RrChainA Rrx294

set_option autoImplicit false

/-- Numerical RR-P admissibility and the anomaly factor on the exact
cutoffs used by the Region I consumer contract. -/
theorem rrF1RI_inheritedRange {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    0 < U ∧ U ≤ 1 ∧ 0 < e ∧ e ≤ 1/16 ∧ e ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) ∧
    ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ e →
      eps*|uEps eps|^(2-c^2*(c^2+1)) ≤ eps ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps,
        eps*Real.log (|p.1|/|p.2|) ≤ 4*Real.log 2 := by
  intro L1 params cut U e
  have hU : 0 < U := lt_min params.choose_spec.1 L1.choose_spec.2.choose_spec.1
  have hU1 : U ≤ 1 := (min_le_left _ _).trans params.choose_spec.2.1
  have he0 : 0 < e := lt_min cut.choose_spec.1 L1.choose_spec.2.choose_spec.2.choose_spec.1
  have rows := cut.choose_spec.2 cut.choose cut.choose_spec.1
  simp only [min_self] at rows
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have heCap : e ≤ 1/16 := (min_le_left _ _).trans (rows.2.2.1.trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n : ℝ)^2)).2
      (by nlinarith only [hnR, sq_nonneg ((n : ℝ)-4)])))
  refine ⟨hU,hU1,he0,heCap,(min_le_left _ _).trans rows.2.2.2.1,?_⟩
  intro c eps hc he heCut
  have h := rows.2.2.2.2.2.2.2.1 c eps hc he (heCut.trans (min_le_left _ _))
  refine ⟨mul_le_of_le_one_right he.le (h.2.2.1.1.trans (heCut.trans (heCap.trans (by norm_num)))),?_⟩
  intro uIn hu p hp
  have hu' : uIn ∈ Ico (-params.choose) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  exact (h.2.2.2.2.2.2.2.2 uIn hu').2.2.2.1 p hp

/-- The landed lapse source fixes the cone radius to the canonical
background. Its nonzero radius away from the centre places the inherited
initial-time range inside the range of that background. -/
theorem rrF1RI_inheritedBackgroundCutoff {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    min 1 (rrF1L1_source hn hΛ).choose_spec.2.choose ≤ bgSourceCutoff hn hΛ := by
  let L1 := rrF1L1_source hn hΛ
  let U := min 1 L1.choose_spec.2.choose
  let B := bgSourceCutoff hn hΛ
  change U ≤ B
  by_contra hnot
  have hBU : B < U := lt_of_not_ge hnot
  have hB : 0 < B := bgSourceCutoff_pos hn hΛ
  let uIn := -(B+U)/2
  have hu₀ : uIn < 0 := by dsimp only [uIn]; linarith only [hB,hBU]
  have hu₁ : -1 < uIn := by
    have hU₁ : U ≤ 1 := min_le_left _ _
    dsimp only [uIn]
    linarith only [hB,hBU,hU₁]
  have hAbsU : |uIn| ≤ L1.choose_spec.2.choose := by
    rw [abs_of_neg hu₀]
    exact (show -uIn ≤ U by dsimp only [uIn]; linarith only [hBU]).trans (min_le_right _ _)
  have hOut : uIn ∉ Ico (-B) 0 := by
    intro hu
    have hlo := hu.1
    dsimp only [uIn] at hlo
    linarith only [hlo,hBU]
  let e := L1.choose_spec.2.choose_spec.2.choose
  have he : 0 < e := L1.choose_spec.2.choose_spec.2.choose_spec.1
  have heIn : 0 < eps1 uIn := by
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu₀]; linarith only [hu₁]
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu₀.ne)).2 (by simpa only [one_mul] using hAbs)))
  let eps := min e (eps1 uIn)/2
  have hmin := lt_min he heIn
  have hε : 0 < eps := div_pos hmin (by norm_num)
  have hεcut : eps < min e (eps1 uIn) := by dsimp only [eps]; linarith only [hmin]
  have hIn := ((bn01_between_iff hu₀ hu₁ hε).2 (hεcut.trans_le (min_le_right _ _))).1
  let c := b0c n
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  obtain ⟨D,_,hDG,_,hdG,hTrace,_⟩ := L1.choose_spec.2.choose_spec.2.choose_spec.2.2.1
    c hc uIn hu₀ hAbsU eps hε (hεcut.trans_le (min_le_left _ _)) hIn
  let a := uEps eps
  let z := epsilonSeam c Λ eps
  have hz : (a,z) ∈ regionIEps uIn a c Λ eps := hDG ▸ D.coneEps z ⟨D.hab.le,le_rfl⟩
  have hrad := (hTrace z hz).1
  rw [bgSourceRadius, bgSourceFields, dite_eq_right hOut] at hrad
  exact D.hab.ne ((hdG.1 (a,z) hz).2.mp hrad)

end CriticalCollapse.Cond
