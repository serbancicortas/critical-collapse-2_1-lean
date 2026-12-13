module

public import CriticalCollapse.Proofs.RiiOwnerB.MovingSourceIntegrals
public import CriticalCollapse.Proofs.RiiOwnerB.RegionExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph nodes RII-C0X, RII-D2PHI and the scalar/lapse derivative steps
(RII-MAIN-GAPS §§5.1, 7.2): the exact matching strip controls every mixed
monomial by a single power of the incoming coordinate. -/
theorem source_monomial_majorant {X Y K β a b : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hcurve : Y ≤ K * X ^ β) :
    Y ^ b * X ^ a ≤ K ^ b * X ^ (a + b * β) := by
  have H := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hY hcurve hb)
    (Real.rpow_nonneg hX.le a)
  apply H.trans_eq
  rw [Real.mul_rpow hK (Real.rpow_nonneg hX.le β), ← Real.rpow_mul hX.le,
    mul_assoc, ← Real.rpow_add hX]
  congr 2
  ring

/-- Graph nodes RII-D2PHI and the first scalar/lapse derivatives
(RII-MAIN-GAPS §§5.4, 7.2): all monomials whose source exponent is
nonnegative have a global majorant, fixed before the initial time and point. -/
theorem regionII_monomial_bounded {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {a b : ℝ} (hb : 0 ≤ b) (he : 0 ≤ a + b * (2 - alphaC c)) :
    ∃ K > 0, ∀ uIn ∈ Ico (-1 : ℝ) 0,
      ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn,
        |p.2| ^ b * |p.1| ^ a ≤ K := by
  obtain ⟨K, hK, hKeq⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  refine ⟨K ^ b, Real.rpow_pos_of_pos hK _, ?_⟩
  intro uIn huIn p hp
  have hh := regionIIV_strip_geometry hn hc hΛ (uIn := uIn)
  have hp' := hp
  rw [hh.2.2.2.2] at hp'
  have hx : 0 < |p.1| := abs_pos.mpr hp'.1.2.ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp'.1.2]
    linarith [huIn.1, hp'.1.1]
  have hcurve : |p.2| ≤ K * |p.1| ^ (2 - alphaC c) := by
    have hbottom := hKeq p.1
    rw [abs_of_nonpos hp'.2.2]
    linarith [hp'.2.1]
  exact (source_monomial_majorant hx (abs_nonneg _) hK.le hb hcurve).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.le hx1 he)
      (Real.rpow_nonneg hK.le b)).trans_eq (mul_one _))

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): each of the seven displayed
integrand exponents is strictly positive for n≥4. Consequently constant
majorants suffice on the full source strip, including its limiting edge. -/
theorem secondScalar_majorant_exponents (N : ℝ) (hN : 4 ≤ N) :
    let q := (2 * N - 1) / (2 * N)
    let β := (6 * N - 1) / (4 * N ^ 2)
    0 < 2 * q + 3 / 2 ∧
      0 < -(5 / 2) + (4 * N - 2) * β ∧
      0 < q + 1 / 2 ∧
      0 < -(3 / 2) + (2 * N - 2) * β ∧
      0 < q ∧
      0 < -2 + (3 * N - 2) * β ∧
      0 < q - 1 / 2 + (2 * N - 1) * β := by
  intro q β
  have hN0 : 0 < N := by linarith
  have hq : 7 / 8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : 0 < 2 * N)]
    linarith
  have hβ : 0 < β := by dsimp [β]; exact div_pos (by linarith) (by positivity)
  have hNB : 1 < (N - 1) * β := by
    dsimp [β]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 4 * N ^ 2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ N - 4) (by linarith : 0 ≤ 2 * N + 1)]
  refine ⟨by linarith, ?_, by linarith, ?_, by linarith, ?_, ?_⟩
  all_goals nlinarith [mul_nonneg hβ.le (by linarith : 0 ≤ N)]

/-- Graph nodes RII-D2PHI and the first scalar/lapse derivatives
(RII-MAIN-GAPS §5.1): a finite sum of the source monomials gives the
dominated-continuity conclusion on the actual closed Region II carrier. -/
theorem regionII_integral_continuous_of_monomials {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn : ℝ} (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0)
    {ι : Type*} (s : Finset ι) (A a b : ι → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (he : ∀ i ∈ s, 0 ≤ a i + b i * (2 - alphaC c))
    {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn,
      ‖g p‖ ≤ ∑ i ∈ s, A i * (|p.2| ^ (b i) * |p.1| ^ (a i))) :
    ContinuousOn (fun p => ∫ t in p.1..uCurve c Λ (-|p.2| ^ (2 * n)), g (t, p.2))
      (regionIIV n c Λ uIn ∪ coneC0Minus uIn) := by
  classical
  have HK : ∀ i ∈ s, ∃ K > 0,
      ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn,
        |p.2| ^ (b i) * |p.1| ^ (a i) ≤ K := by
    intro i hi
    obtain ⟨K, hK, HK⟩ := regionII_monomial_bounded hn hc hΛ (hb i hi) (he i hi)
    exact ⟨K, hK, HK uIn huIn⟩
  choose K hK HK using HK
  let M (i : ι) : ℝ := if hi : i ∈ s then K i hi else 0
  apply regionII_moving_integral_continuous hn hc hΛ hg
    (bound := fun _ => ∑ i ∈ s, A i * M i) ?_ ?_
  · intro p hp
    apply (hbound p hp).trans
    apply Finset.sum_le_sum
    intro i hi
    simpa only [M, dite_eq_left hi] using
      mul_le_mul_of_nonneg_left (HK i hi p hp) (hA i hi)
  · exact (continuousOn_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self

end CriticalCollapse.RiiOwnerB
