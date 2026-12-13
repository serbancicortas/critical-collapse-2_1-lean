module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonBootstrapC1

@[expose] public section
namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Weighted double-null absolute bounds on the positive exterior carrier. -/
def ExteriorNativeWeightedRows (q CW : ℝ) (Q : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
    let x := |p.1|
    |r p+p.1/2| ≤ CW*x^(q+2) ∧ |partialU Q r p+1/2| ≤ CW*x^(q+1) ∧
    CW⁻¹*x^(q+2) ≤ partialV Q r p ∧ partialV Q r p ≤ CW*x^(q+2) ∧
    (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] r) p| ≤ CW*x^((i:ℝ)*(q+1)+1)) ∧
    CW⁻¹*x^q ≤ Ω p ∧ Ω p ≤ CW*x^q ∧
    (∀ j ∈ Icc (1:ℕ) 3, |((partialV Q)^[j] (fun z => Real.log (Ω z))) p| ≤ CW*x^((j:ℝ)*(q+1))) ∧
    (∀ j ∈ Icc (1:ℕ) 3, |((partialV Q)^[j] φ) p| ≤ CW*x^((j:ℝ)*(q+1))) ∧
    |partialU Q φ p| ≤ CW*x^(-1:ℝ)

/-- Use the attained weighted rows on the identified native fields. -/
theorem exteriorNative_weighted_congr {q CW : ℝ} {Q : Set (ℝ × ℝ)}
    {Ω r φ O R F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (eqO : EqOn Ω O Q) (eqR : EqOn r R Q) (eqφ : EqOn φ F Q) (hp : p ∈ Q)
    (hWeighted : ExteriorNativeWeightedRows q CW Q O R F p) :
    ExteriorNativeWeightedRows q CW Q Ω r φ p := by
  have eqL : EqOn (fun z => Real.log (Ω z)) (fun z => Real.log (O z)) Q :=
    fun z hz => congrArg Real.log (eqO hz)
  unfold ExteriorNativeWeightedRows
  dsimp only
  have h := hWeighted
  have uR := Calc.partialU_congr eqR hp
  have vR := Calc.partialV_congr eqR hp
  have uφ := Calc.partialU_congr eqφ hp
  obtain ⟨b₀,b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (eqR hp).symm ▸ b₀
  · exact (uR).symm ▸ b₁
  · exact (vR).symm ▸ b₂
  · exact (vR).symm ▸ b₃
  · exact fun i hi => (Calc.iterate_partialV_congr i eqR hp).symm ▸ b₄ i hi
  · exact (eqO hp).symm ▸ b₅
  · exact (eqO hp).symm ▸ b₆
  · exact fun j hj => (Calc.iterate_partialV_congr j eqL hp).symm ▸ b₇ j hj
  · exact fun j hj => (Calc.iterate_partialV_congr j eqφ hp).symm ▸ b₈ j hj
  · exact (uφ).symm ▸ b₉

/-- The weighted absolute rows give the comparison size hypotheses once
the incoming time is small enough. -/
theorem exteriorNative_comparisonSize {Λ q CW A : ℝ} {Q : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hCW : 0 < CW) (hCA : CW ≤ A) (hSol : IsDoubleNullSolution 3 Λ Q Ω r φ)
    (hp : p ∈ Q) (hp0 : p.1 < 0) (hsmall : A*|p.1|^(q+1) ≤ 1/4)
    (hWeighted : ExteriorNativeWeightedRows q CW Q Ω r φ p) :
    exteriorComparisonSizeRows q (max 4 (max A (|Λ| *A*(3/8)))) Q Ω r φ p := by
  have hA := hCW.trans_le hCA
  obtain ⟨hr₀,hu,lo,hi,hrv,ol,oh,hlog,hφv,hφu⟩ := hWeighted
  have up {v x : ℝ} (h : v ≤ CW*x) (hx : 0 ≤ x) :=
    h.trans (mul_le_mul_of_nonneg_right hCA hx)
  have down {v x : ℝ} (h : CW⁻¹*x ≤ v) (hx : 0 ≤ x) :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hCW hCA) hx).trans h
  apply exteriorComparison_sizeRows_of_weighted hA hSol hp hp0.ne hsmall
  · simpa only [abs_of_neg hp0,neg_div,sub_neg_eq_add] using up hr₀ (by positivity)
  · exact up hu (by positivity)
  · exact down lo (by positivity)
  · exact up hi (by positivity)
  · exact down ol (by positivity)
  · exact up oh (by positivity)
  · exact up hφu (by positivity)
  · exact fun j hj => ⟨up (hφv j ⟨hj.1,hj.2.trans (by decide)⟩) (by positivity),
      up (hlog j ⟨hj.1,hj.2.trans (by decide)⟩) (by positivity)⟩
  · exact fun j hj => up (hrv j (hj.2.trans (by decide))) (by positivity)

/-- The terminal comparison chart uses the original coefficient, including
the upper radius slope, before the absolute constants are enlarged. -/
theorem exteriorNative_chartRows {Λ q κ CE : ℝ} {D E : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSub : E ⊆ D) (hE : UniqueDiffOn ℝ E)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hp : p ∈ E) :
    let x := |p.1|
    let L := fun z => Real.log (Ω z)
    CE⁻¹*x^q ≤ Ω p → Ω p ≤ CE*x^q →
    κ/4*x^(q+2) ≤ partialV E r p →
    (∀ i : ℕ, i ≤ 4 → |((partialV E)^[i] r) p| ≤ CE*x^((i:ℝ)*(q+1)+1)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV E)^[j] L) p| ≤ CE*x^((j:ℝ)*(q+1))) →
    x^q/CE ≤ Ω p ∧ Ω p ≤ CE*x^q ∧
    κ/4*x^(q+2) ≤ partialV D r p ∧ partialV D r p ≤ CE*x^(q+2) ∧
    |((partialV D)^[2] r) p| ≤ CE*x^(2*(q+1)+1) ∧
    |((partialV D)^[3] r) p| ≤ CE*x^(3*(q+1)+1) ∧
    |partialV D L p| ≤ CE*x^(q+1) ∧ |((partialV D)^[2] L) p| ≤ CE*x^(2*(q+1)) := by
  intro x L ol oh lo rv lv
  have rd := hSol.2.2.2.1
  have l := hSol.2.2.1.log (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
  have subV := Model2.partialV_subset hSub hE hp (rd.differentiableOn (by decide) _ (hSub hp))
  have jet {f : ℝ × ℝ → ℝ} (i : ℕ) (hf : ContDiffOn ℝ i f D) :=
    CovRootA.iteratePartialV_subset hSub hSol.2.1 hE i hf hp
  refine ⟨by simpa only [div_eq_inv_mul] using ol,oh,subV ▸ lo,?_,?_,?_,?_,?_⟩
  · rw [← subV]
    have h := rv 1 (by decide)
    simp only [Nat.cast_one,one_mul,Function.iterate_one] at h
    rw [show q+1+1 = q+2 from by ring] at h
    exact (le_abs_self _).trans h
  · rw [← jet 2 (rd.of_le (by decide))]
    exact rv 2 (by decide)
  · rw [← jet 3 (rd.of_le (by decide))]
    exact rv 3 (by decide)
  · have e : partialV E L p = partialV D L p :=
      Model2.partialV_subset hSub hE hp (l.differentiableOn (by decide) _ (hSub hp))
    rw [← e]
    simpa only [Nat.cast_one,one_mul,Function.iterate_one] using lv 1 (by decide) (by decide)
  · rw [← jet 2 (l.of_le (by decide))]
    exact lv 2 (by decide) (by decide)

/-- Enlarge the absolute coefficient and package the outgoing lapse and
scalar derivatives with their common weights. -/
theorem exteriorNative_weightedBounds {q B C : ℝ} {Q : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hB : 0 < B) (hBC : B ≤ C)
    (h : ExteriorNativeWeightedRows q B Q Ω r φ p) :
    let x := |p.1|
    |r p+p.1/2| ≤ C*x^(q+2) ∧ |partialU Q r p+1/2| ≤ C*x^(q+1) ∧
    C⁻¹*x^(q+2) ≤ partialV Q r p ∧ partialV Q r p ≤ C*x^(q+2) ∧
    (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] r) p| ≤ C*x^((i:ℝ)*(q+1)+1)) ∧
    C⁻¹*x^q ≤ Ω p ∧ Ω p ≤ C*x^q ∧
    (∀ j ∈ Icc (1:ℕ) 3, |((partialV Q)^[j] (fun z => Real.log (Ω z))) p| ≤ C*x^((j:ℝ)*(q+1)) ∧
      |((partialV Q)^[j] φ) p| ≤ C*x^((j:ℝ)*(q+1))) ∧
    |partialU Q φ p| ≤ C*x^(-1:ℝ) := by
  have up {z x : ℝ} (hz : z ≤ B*x) (hx : 0 ≤ x) := hz.trans (mul_le_mul_of_nonneg_right hBC hx)
  have down {z x : ℝ} (hz : B⁻¹*x ≤ z) (hx : 0 ≤ x) :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hB hBC) hx).trans hz
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀⟩ := h
  exact ⟨up a₁ (by positivity),up a₂ (by positivity),down a₃ (by positivity),
    up a₄ (by positivity),fun i hi => up (a₅ i hi) (by positivity),down a₆ (by positivity),
    up a₇ (by positivity),fun j hj => ⟨up (a₈ j hj) (by positivity),up (a₉ j hj) (by positivity)⟩,
    up a₁₀ (by positivity)⟩

end CriticalCollapse.Cond
