module

public import CriticalCollapse.Proofs.Phia285.SourceTraces

@[expose] public section
namespace CriticalCollapse.Phia285

open Set

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1472–1476): the canonical parameter lies in the Region I range
and is nonzero, for either sign allowed by its squared value. -/
lemma canonicalParameter_bounds {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    3 / 4 ≤ c ^ 2 ∧ c ^ 2 < 1 ∧ c ≠ 0 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlow : 3 / 4 ≤ c ^ 2 := by
    rw [hcn, le_div_iff₀ (by positivity)]; linarith only [hnR]
  have hhigh : c ^ 2 < 1 := by
    rw [hcn]; exact (div_lt_one (by positivity)).2 (by linarith)
  exact ⟨hlow, hhigh, by intro hz; rw [hz] at hlow; norm_num at hlow⟩

/-- The source curve-data error constant `A(c, |Λ|)` in arXiv v1 L.1364–1374.
Choose it from the landed data-on-C predecessor, which chooses the constant
before the initial time and before every Region I solution. This is a scalar
source constant; the estimate conclusions below are stated directly. -/
noncomputable def sourceCurveDataConstant (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) : ℝ :=
  Classical.choose (Classical.choose_spec
    (Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c hc₁ hc₂)).2

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1364–1374), helper: the selected source curve-data constant is positive. -/
lemma sourceCurveDataConstant_pos (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    0 < sourceCurveDataConstant Λ hΛ c hc₁ hc₂ :=
  (Classical.choose_spec (Classical.choose_spec
    (Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c hc₁ hc₂)).2).1

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1364–1374), helper for consumers: every supplied Region I solution
with the source centre data satisfies the curve bounds with this same constant. -/
theorem sourceCurveDataConstant_bounds (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn)
        (sourceCurveDataConstant Λ hΛ c hc₁ hc₂) Ω2 r φ := by
  have H := Classical.choose_spec
    (Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c hc₁ hc₂)
  exact ⟨_, H.1, (Classical.choose_spec H.2).2⟩

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1367–1368, L.1429), consumer adapter: the frozen curve-data predicate
supplies exactly the trace premises of the corrected export, for any supplied
fields and their theta trace. All field derivatives stay within Region I. -/
theorem sourceTraces_of_curveData {c Λ uIn A : ℝ} (hc : c ≠ 0)
    (hΛ : Λ < 0) (huIn : uIn < 0) (Ω2 r φ : ℝ × ℝ → ℝ) (θC : ℝ → ℝ)
    (hdata : HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ)
    (hθ : EqOn θC (fun v => Real.sqrt (r (uCurve c Λ v, v)) *
      partialV (regionI c Λ uIn) φ (uCurve c Λ v, v) /
        partialV (regionI c Λ uIn) r (uCurve c Λ v, v)) (Ico (vCurve c Λ uIn) 0)) :
    ∀ q ∈ curveC c Λ uIn,
      θC q.2 = Real.sqrt (r (uCurve c Λ q.2, q.2)) *
        partialV (regionI c Λ uIn) φ (uCurve c Λ q.2, q.2) /
          partialV (regionI c Λ uIn) r (uCurve c Λ q.2, q.2) ∧
      |partialV (regionI c Λ uIn) φ (uCurve c Λ q.2, q.2) -
        c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤ A * |q.1| ^ (1 - alphaC c) ∧
      |r (uCurve c Λ q.2, q.2) - (q.2 - q.1) / 2| ≤ A * |q.1| ^ 3 ∧
      |partialV (regionI c Λ uIn) r (uCurve c Λ q.2, q.2) - 1 / 2| ≤
        A * |q.1| ^ (2 - alphaC c) := by
  intro q hq
  have hmem := (Riid288.mem_curveC_iff_uCurve (sq_pos_of_ne_zero hc) hΛ huIn).1 hq
  have hpoint : (uCurve c Λ q.2, q.2) = q := Prod.ext hmem.2.symm rfl
  obtain ⟨_, _, hf, _, hr, _, hvr, _⟩ := hdata q hq
  refine ⟨hθ hmem.1, ?_, ?_, ?_⟩ <;> rwa [hpoint]

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1518–1520), corrected supplied-trace export ( exact fix).
Choose U,C from n,|Λ| before c, the initial time, and all source traces.
For every supplied C¹ theta/scalar trace satisfying the source theta identity,
`dv phi on C`, `r on C`, and `dv r on C` with the predecessor's fixed error
constant, all three displayed asymptotics and the exact V-leading identity
hold for `phiA c Λ θC φC`. No solution fields are selected by this theorem. -/
theorem dvPhiALeadingAsymptotic_dvPhiAAsymptotic_sourceTraces
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      ∀ hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n),
      ∀ uIn ∈ Ico (-U) 0,
    ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
      ContDiffOn ℝ 1 φC (Ico uIn 0) →
      ∀ rC vrC fC : ℝ → ℝ,
      (∀ q ∈ curveC c Λ uIn,
        θC q.2 = Real.sqrt (rC q.2) * fC q.2 / vrC q.2 ∧
        |fC q.2 - c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤ (sourceCurveDataConstant Λ hΛ c (canonicalParameter_bounds hn hcn).1
          (canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ (1 - alphaC c) ∧
        |rC q.2 - (q.2 - q.1) / 2| ≤ (sourceCurveDataConstant Λ hΛ c (canonicalParameter_bounds hn hcn).1
          (canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ 3 ∧
        |vrC q.2 - 1 / 2| ≤ (sourceCurveDataConstant Λ hΛ c (canonicalParameter_bounds hn hcn).1
          (canonicalParameter_bounds hn hcn).2.1) * |q.1| ^ (2 - alphaC c)) →
      let R := regionII c Λ uIn
      ∀ p ∈ R, ∃ e₁ e₂ e₃ : ℝ,
        |e₁| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        |e₂| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        |e₃| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        partialV R (phiA c Λ θC φC) p = θC p.2 / (2 * Real.sqrt (-p.1 / 2)) * (1 + e₁) ∧
        partialV R (phiA c Λ θC φC) p =
          fC p.2 * Real.sqrt (uCurve c Λ p.2 / p.1) * (1 + e₂) ∧
        partialV R (phiA c Λ θC φC) p = c / Real.sqrt (p.1 * p.2) * (1 + e₃) ∧
        2 * (n : ℝ) * |coordV n p.2| ^ (2 * (n : ℝ) - 1) * partialV R (phiA c Λ θC φC) p =
          (2 * (n : ℝ) * c) * |p.1| ^ (-(1 / 2 : ℝ)) *
            |coordV n p.2| ^ ((n : ℝ) - 1) * (1 + e₃) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith only [hnR]) (by positivity)
  let c₀ := Real.sqrt q
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 hq
  have hcn₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq.le
  have hcnNeg : (-c₀) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    simpa only [neg_sq] using hcn₀
  obtain ⟨hP₁, hP₂, hP₀⟩ := canonicalParameter_bounds hn hcn₀
  obtain ⟨hN₁, hN₂, hN₀⟩ := canonicalParameter_bounds hn hcnNeg
  obtain ⟨UP, hUP, CP, hCP, HP⟩ := dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ c₀ hP₀ hcn₀
    (sourceCurveDataConstant Λ hΛ c₀ hP₁ hP₂)
    (sourceCurveDataConstant_pos Λ hΛ c₀ hP₁ hP₂)
  obtain ⟨UN, hUN, CN, hCN, HN⟩ := dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ (-c₀) hN₀ hcnNeg
    (sourceCurveDataConstant Λ hΛ (-c₀) hN₁ hN₂)
    (sourceCurveDataConstant_pos Λ hΛ (-c₀) hN₁ hN₂)
  refine ⟨min UP UN, lt_min hUP hUN, max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hcn uIn huIn θC φC hθ hφ rC vrC fC hdata R p hp
  have hsign : c = c₀ ∨ c = -c₀ := by
    rcases le_or_gt 0 c with hc | hc
    · left; nlinarith only [hcn, hcn₀, hc, hc₀]
    · right; nlinarith only [hcn, hcn₀, hc, hc₀]
  rcases hsign with rfl | rfl
  · have hu : uIn ∈ Ico (-UP) 0 := ⟨by linarith only [huIn.1, min_le_left UP UN], huIn.2⟩
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, ht, hr, hl, hV⟩ :=
      HP uIn hu θC φC hθ hφ rC vrC fC hdata p hp
    exact ⟨e₁, e₂, e₃,
      he₁.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      he₂.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      he₃.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)), ht, hr, hl, hV⟩
  · have hu : uIn ∈ Ico (-UN) 0 := ⟨by linarith only [huIn.1, min_le_right UP UN], huIn.2⟩
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, ht, hr, hl, hV⟩ :=
      HN uIn hu θC φC hθ hφ rC vrC fC hdata p hp
    exact ⟨e₁, e₂, e₃,
      he₁.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      he₂.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      he₃.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)), ht, hr, hl, hV⟩

end CriticalCollapse.Phia285
