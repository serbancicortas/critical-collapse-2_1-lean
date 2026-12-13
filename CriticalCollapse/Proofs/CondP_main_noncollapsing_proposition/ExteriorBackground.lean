module

public import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification
public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem

set_option autoImplicit false

/-- Outgoing radius positivity transfers to all of the corrected full
background chart, using the paper chart on negative labels. -/
theorem mainNoncollapsing_fullBackgroundSlope {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ Cbg : ℝ} (ha : a < 0) (hV₀ : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hPaper : ∀ p ∈ b0D a, 0 < partialV (b0D a) (r ∘ toUV n) p) :
    ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p := by
  intro p hp
  by_cases hNeg : p.2 < 0
  · have hImage : p ∈ toUV n '' b0D a := by
      rw [toUV_image_b0D (by omega : 1 ≤ n)]
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hNeg⟩
    obtain ⟨q, hq, rfl⟩ := hImage
    have h := (B0ChainB.paperChart_solutionAndPartialV hn ha hV₀ hSol).2 q hq
    have hPos : 0 < partialV (b0D a) (fun p => r (toUV n p)) q := hPaper q hq
    rw [h] at hPos
    exact (div_pos_iff_of_pos_right (CovRootA.centreChartJacobian hn hq.2.2).1).mp hPos
  · let P := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
    have hpE : p ∈ regionExt a V₀ := ⟨hp.1, hp.2.1, le_of_not_gt hNeg, hp.2.2.2⟩
    have hWE : regionExt a V₀ ⊆ b0P n a V₀ := fun q hq =>
      ⟨hq.1, hq.2.1, (b0Vchart_neg hq.2.1).le.trans hq.2.2.1, hq.2.2.2⟩
    have hDiff := CovRootA.uniqueDiffOn_regionExt (uIn := a) hV₀
    have h1 := Model2.partialV_subset hWE hDiff hpE (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp)
    have h2 := Model2.partialV_subset (subset_union_right : regionExt a V₀ ⊆ P) hDiff hpE
      (hBg.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) _ (Or.inr hpE))
    rw [← h1, h2]
    exact (hBg.2.2.2.2.2.2.1 p (Or.inr hpE)).2

/-- Transfer the frozen background estimates from the joined chart to
the closed exterior. For the highest mixed derivatives, the wave equations
provide the required outgoing regularity of the mixed derivative. -/
theorem mainNoncollapsing_exteriorBackground {n : ℕ} {Λ a V₀ Cbg : ℝ}
    (hV₀ : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ) :
    ∀ p ∈ regionExt a V₀,
      Cbg⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ Cbg * |Real.log (-p.1)| ∧
      Cbg⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt a V₀) φ p| ∧
      |partialU (regionExt a V₀) φ p| ≤ Cbg * |p.1|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((partialV (regionExt a V₀))^[j] φ) p| ≤
          Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((partialV (regionExt a V₀))^[j - 1]
          (partialU (regionExt a V₀) (partialV (regionExt a V₀) φ))) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
      |r p + p.1 / 2| ≤ Cbg * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
      |partialU (regionExt a V₀) r p + 1 / 2| ≤
        Cbg * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
      |partialV (regionExt a V₀) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
        Cbg * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
      (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt a V₀))^[i] r) p| ≤
        Cbg * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
      |partialU (regionExt a V₀) r p| ≤ Cbg ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        |((partialV (regionExt a V₀))^[i - 1]
          (partialU (regionExt a V₀) (partialV (regionExt a V₀) r))) p| ≤
            Cbg * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
      Cbg⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ Cbg * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
      |partialU (regionExt a V₀) Ω p| ≤ Cbg * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((partialV (regionExt a V₀))^[j] (fun p => Real.log (Ω p))) p| ≤
          Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((partialV (regionExt a V₀))^[j - 1]
          (partialU (regionExt a V₀) (partialV (regionExt a V₀) (fun p => Real.log (Ω p))))) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) := by
  let E := regionExt a V₀
  let P := regionIIV n (b0c n) Λ a ∪ E
  let lΩ := fun p => Real.log (Ω p)
  have hSub : E ⊆ P := subset_union_right
  have hP : IsDoubleNullSolution 3 Λ P Ω r φ := hBg.2.2.2.1
  have hUniqueE : UniqueDiffOn ℝ E := CovRootA.uniqueDiffOn_regionExt hV₀
  have hUniqueP := hP.2.1
  have hRadius : ContDiffOn ℝ 4 r P := hP.2.2.2.1
  have hScalar := hP.2.2.2.2.1
  have hLapse := hP.2.2.1
  have hLog : ContDiffOn ℝ 3 lΩ P := hLapse.log (fun p hp => (hP.2.2.2.2.2.1 p hp).ne')
  have regularU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P) :
      ContDiffOn ℝ 2 (partialU P f) P := Calc.contDiffOn_partialU hUniqueP hf
  have regularV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P) :
      ContDiffOn ℝ 2 (partialV P f) P := Calc.contDiffOn_partialV hUniqueP hf
  have restrictU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P) :
      EqOn (partialU E f) (partialU P f) E := fun p hp =>
    Model2.partialU_subset hSub hUniqueE hp (hf.differentiableOn (by norm_num) _ (hSub hp))
  have restrictV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P) :
      EqOn (partialV E f) (partialV P f) E := fun p hp =>
    Model2.partialV_subset hSub hUniqueE hp (hf.differentiableOn (by norm_num) _ (hSub hp))
  have restrictMixed {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P) :
      EqOn (partialU E (partialV E f)) (partialU P (partialV P f)) E := fun p hp =>
    (partialU_congr (restrictV hf) hp).trans
      (Model2.partialU_subset hSub hUniqueE hp
        ((regularV hf).differentiableOn (by norm_num) _ (hSub hp)))
  have hRadius₃ : ContDiffOn ℝ 3 r P := hRadius.of_le (by norm_num)
  have hΛConst : ContDiffOn ℝ 3 (fun _ : ℝ × ℝ => Λ) P := contDiffOn_const
  have hΛConst₂ : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => Λ) P := contDiffOn_const
  have hTwoConst : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (2 : ℝ)) P := contDiffOn_const
  have hNegTwoConst : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (-2 : ℝ)) P := contDiffOn_const
  have hMixedR : ContDiffOn ℝ 3 (partialU P (partialV P r)) P := by
    refine ((hΛConst.mul hLapse).mul hRadius₃ |>.div_const (2 : ℝ)).congr ?_
    intro p hp
    linarith only [(hP.2.2.2.2.2.2 p hp).2.1]
  have hMixedφ : ContDiffOn ℝ 2 (partialU P (partialV P φ)) P := by
    refine ((((regularU hRadius₃).mul (regularV hScalar)).neg.sub
      ((regularV hRadius₃).mul (regularU hScalar))).div
      (hTwoConst.mul (hRadius₃.of_le (by norm_num))) ?_).congr ?_
    · intro p hp
      exact mul_ne_zero two_ne_zero (hBg.2.2.2.2.2.2.1 p hp).1.ne'
    · intro p hp
      change partialU P (partialV P φ) p = (-(partialU P r p * partialV P φ p) -
        partialV P r p * partialU P φ p) / (2 * r p)
      apply (eq_div_iff (mul_ne_zero two_ne_zero (hBg.2.2.2.2.2.2.1 p hp).1.ne')).mpr
      rw [mul_comm (partialU P (partialV P φ) p)]
      exact (hP.2.2.2.2.2.2 p hp).1
  have hMixedLog : ContDiffOn ℝ 2 (partialU P (partialV P lΩ)) P := by
    refine (((hNegTwoConst.mul (regularU hScalar)).mul (regularV hScalar)).add
      (hΛConst₂.mul (hLapse.of_le (by norm_num)))
      |>.div_const (2 : ℝ)).congr ?_
    intro p hp
    linarith only [(hP.2.2.2.2.2.2 p hp).2.2.1]
  have restrictJets {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f P) :=
    P66ExtA.exterior_iterate_partialV_subset hSub hUniqueE hUniqueP hf
  have restrictMixedJets {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f P)
      (hfM : ContDiffOn ℝ m (partialU P (partialV P f)) P) (i : ℕ) (hi : i ≤ m) :=
    (P66ExtA.exterior_iterate_partialV_congr (restrictMixed hf) i).trans (restrictJets hfM i hi)
  intro p hp
  obtain ⟨hφl, hφu, hφUl, hφUu, hφ₁, hφ₂, hφ₃, hφU₁, hφU₂, hφU₃,
    hr₀, hrU, hrMain, hr₀', hr₁, hr₂, hr₃, hr₄, hrU', hrU₁, hrU₂, hrU₃, hrU₄,
    hΩl, hΩu, hΩU, hL₁, hL₂, hL₃, hLU₁, hLU₂, hLU₃⟩ := hBg.2.2.2.2.2.2.2 p hp
  change p ∈ E at hp
  refine ⟨hφl, hφu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΩl, hΩu, ?_, ?_, ?_⟩
  · rw [restrictU hScalar hp]; exact hφUl
  · rw [restrictU hScalar hp]; exact hφUu
  · intro j hj hJ
    rw [restrictJets hScalar j hJ hp]
    interval_cases j <;> first
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hφ₁
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hφ₂
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hφ₃
  · intro j hj hJ
    rw [restrictMixedJets (m := 2) hScalar hMixedφ (j - 1) (by omega) hp]
    interval_cases j <;> first
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hφU₁
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hφU₂
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hφU₃
  · simpa only [neg_div, sub_neg_eq_add] using hr₀
  · rw [restrictU hRadius₃ hp]; exact hrU
  · rw [restrictV hRadius₃ hp]
    exact hrMain
  · intro i hi
    rw [restrictJets hRadius i hi hp]
    interval_cases i
    · simpa [P, E, regionExt] using hr₀'
    · rw [show ((1 : ℕ) : ℝ) * (b0c n ^ 2 + 1) + 1 = b0c n ^ 2 + 2 by push_cast; ring]
      simpa [P, E, regionExt] using hr₁
    · simpa [P, E, regionExt, Function.iterate_succ_apply'] using hr₂
    · simpa [P, E, regionExt, Function.iterate_succ_apply'] using hr₃
    · simpa [P, E, regionExt, Function.iterate_succ_apply'] using hr₄
  · rw [restrictU hRadius₃ hp]; exact hrU'
  · intro i hi hI
    rw [restrictMixedJets (m := 3) hRadius₃ hMixedR (i - 1) (by omega) hp]
    interval_cases i <;> first
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hrU₁
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hrU₂
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hrU₃
    | simpa [P, E, regionExt, Function.iterate_succ_apply'] using hrU₄
  · rw [restrictU hLapse hp]; exact hΩU
  · intro j hj hJ
    change |((partialV E)^[j] lΩ) p| ≤ _
    rw [restrictJets hLog j hJ hp]
    interval_cases j <;> first
    | simpa [P, E, regionExt, Function.iterate_succ_apply', lΩ] using hL₁
    | simpa [P, E, regionExt, Function.iterate_succ_apply', lΩ] using hL₂
    | simpa [P, E, regionExt, Function.iterate_succ_apply', lΩ] using hL₃
  · intro j hj hJ
    change |((partialV E)^[j - 1] (partialU E (partialV E lΩ))) p| ≤ _
    rw [restrictMixedJets (m := 2) hLog hMixedLog (j - 1) (by omega) hp]
    interval_cases j <;> first
    | simpa [P, E, regionExt, Function.iterate_succ_apply', lΩ] using hLU₁
    | simpa [P, E, regionExt, Function.iterate_succ_apply', lΩ] using hLU₂
    | simpa [P, E, regionExt, Function.iterate_succ_apply', lΩ] using hLU₃

end CriticalCollapse.Cond
