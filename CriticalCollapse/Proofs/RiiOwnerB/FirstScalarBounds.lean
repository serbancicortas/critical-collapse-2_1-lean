module

public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiSource
public import CriticalCollapse.Proofs.RiiOwnerB.MixedScalarBound

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1757–1759): both pointwise estimates for the actual source fields,
with one coefficient before the canonical signs, initial time and fields.
The complete C0B and DUPHI conclusions, including their boundary clauses,
are retained as named predecessor hypotheses. -/
theorem dVPhi_first_pointwise_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (C₀ P₀ : ℝ) (hC₀ : 0 < C₀) (hP₀ : 0 < P₀) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ →
      HasCurveCData c Λ uIn (regionII c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (w p)
      (hRiiC0B : (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C₀ *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C₀ * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ)) →
      (hRiiDuphi :
        0 < P₀ ∧
        (∀ p ∈ P, |partialU P Φ p - c / (|p.1|)| ≤ P₀ * |p.1| ^ (1 - alphaC c)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F (partialU P Φ) P ∧
          ∀ p ∈ coneC0Minus uIn, |F p - c / (|p.1|)| ≤ P₀ * |p.1| ^ (1 - alphaC c)) →
      ∀ p ∈ P, |partialV P Φ p| ≤
        C * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |partialU P (partialV P Φ) p| ≤ C *
          (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) := by
  obtain ⟨B, hB, HB⟩ := riiDvphiB_of_inputs n hn Λ hΛ A hA C₀ P₀ hC₀ hP₀
  let q := (2 * (n : ℝ) - 1) / (2 * n)
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  let L := Real.sqrt K
  let M := C₀ + 1
  let C := B + 2 * M * (B + (1 + P₀) * (1 + L))
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hL : 0 ≤ L := Real.sqrt_nonneg K
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hMC : 2 * M * (B + (1 + P₀) * (1 + L)) ≤ C := by
    dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ hsol hdata P w R O Φ hRiiC0B hRiiDuphi
  have HB' := HB c hc uIn huIn Ω2 r φ hsol hdata hRiiC0B hRiiDuphi
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  have hcq : c ^ 2 = q := hc
  have hcn : |c| ≤ 1 := by
    have hh : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hα := SmallB151.two_sub_alphaC_mem n hn c hc
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hsol
  intro p hp
  have H := hRiiC0B.1 p hp
  have hg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  have hx : 0 < |p.1| := abs_pos.mpr hg.2.1.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hg.2.1]; linarith [huIn.1, hg.1]
  have hy : 0 < |p.2| := abs_pos.mpr hg.2.2.2.ne
  have hdu : |partialU P Φ p| ≤ (1 + P₀) * |p.1| ^ (-1 : ℝ) :=
    duPhi_bound_of_asymptotic hx hx1 hcn (by linarith [hα.1]) hP₀.le (hRiiDuphi.2.1 p hp)
  have hru : |partialU P R p| ≤ M := by
    have ht := abs_sub (partialU P R p + 1 / 2) (1 / 2)
    have hs : |p.1| ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hx.le hx1
    have hb := (H.2.2.2.2.1).trans (mul_le_mul_of_nonneg_left hs hC₀.le)
    norm_num at ht
    dsimp [M]
    linarith
  have hrvpos : 0 < partialV P R p :=
    (by positivity : 0 < C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le H.2.2.1.1
  have hrv : |partialV P R p| ≤ M * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) := by
    rw [abs_of_pos hrvpos]
    apply H.2.2.1.2.trans
    apply mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)
  let a := uCurve c Λ (-|p.2| ^ (2 * n))
  have hh := regionIIV_horizontal hn hc hΛ (u := p.1) (V := p.2) hp
  have haP : (a, p.2) ∈ P := hh.2 a ⟨hh.1, le_rfl⟩
  have ha := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (a, p.2)).1 haP
  have hm : 0 < |a| := abs_pos.mpr ha.2.1.ne
  have hm1 : |a| ≤ 1 := by rw [abs_of_neg ha.2.1]; linarith [ha.1, huIn.1]
  have hmX : |a| ≤ |p.1| := by rw [abs_of_neg ha.2.1, abs_of_neg hg.2.1]; linarith [hh.1]
  have hk : Riid288.curveK c Λ = K := by simp only [Riid288.curveK, zC, hcq, K]
  have hcurve : |p.2| ^ (n : ℝ) * |p.1| ^ (-(1 / 2) : ℝ) ≤ L := by
    have HM := (curve_sqrt_power_control hy hm hm1 hK hq.le (by
      simpa only [hcq, hk, a] using matching_curve_power hn hc hΛ hp)).2
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm hmX (by norm_num : (-(1 / 2) : ℝ) ≤ 0))
      (by positivity : 0 ≤ |p.2| ^ (n : ℝ))).trans HM
  have Hmix := mixedScalar_pointwise_bound hx hy hM.le (by positivity : 0 ≤ 1 + P₀)
    hL H.1.1 hru hrv hdu (HB' p hp) hcurve
    (by simpa only [neg_mul] using (hchart.2.2.2.2.2.2 p hp).1)
  exact ⟨(HB' p hp).trans (mul_le_mul_of_nonneg_right hBC (by positivity)),
    Hmix.trans (mul_le_mul_of_nonneg_right hMC (by positivity))⟩

end CriticalCollapse.RiiOwnerB
