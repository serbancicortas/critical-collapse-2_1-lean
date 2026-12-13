module

public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra
public import CriticalCollapse.Proofs.Riia291.Smallness
public import CriticalCollapse.Proofs.Rii283.CurveInputs

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS3): the A4 sublevel
forces a positive outgoing derivative and makes the 1/8 truncation inactive,
at one cutoff independent of the development and its qualitative collar. -/
theorem riiBc_truncation_inactive (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
    ∀ uIn ∈ Ico (-U) 0, ∀ p ∈ regionII c Λ uIn, ∀ rv : ℝ,
      |rv - dvRA c Λ p| ≤ |p.1| ^ ((2 - alphaC c) / 2) *
        (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) →
      1 / 4 ≤ rv ∧ max rv (1 / 8) = rv := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let β := 2 - q * (q + 1)
  let k : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hβ : 0 < β / 2 := by
    dsimp [β]
    nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  have hk : 0 < k := by dsimp [k]; have hL := abs_pos.mpr hΛ.ne; positivity
  obtain ⟨U1, hU1, H1⟩ := Riia291.power_absorb (a := 0) (b := β / 2) hβ one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Uk, hUk, Hk⟩ := Riia291.power_absorb (a := 0) (b := β / 2) hβ one_pos hk
  refine ⟨min U1 Uk, lt_min hU1 hUk, ?_⟩
  intro c hc uIn huIn p hp rv hA4
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hxU : |p.1| ≤ min U1 Uk := by rw [abs_of_neg hp.2.1]; linarith [huIn.1, hp.1]
  have hβeq : 2 - alphaC c = β := by dsimp [alphaC, β]; rw [hc]
  have he1 : |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 4 := by
    simpa only [hβeq, Real.rpow_zero, one_mul, mul_one] using H1 |p.1| hx (hxU.trans (min_le_left _ _))
  have hek : |p.1| ^ ((2 - alphaC c) / 2) ≤ k := by
    simpa only [hβeq, Real.rpow_zero, one_mul, mul_one] using Hk |p.1| hx (hxU.trans (min_le_right _ _))
  let Q := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hda : dvRA c Λ p = 1 / 2 + k * Q := by
    dsimp [dvRA, k, Q]; rw [hc]; ring
  have hlo : 1 / 4 ≤ rv := by
    rw [hda] at hA4
    have H := (abs_le.mp hA4).1
    change -(|p.1| ^ ((2 - alphaC c) / 2) * (1 + Q)) ≤ rv - (1 / 2 + k * Q) at H
    nlinarith [mul_le_mul_of_nonneg_right hek hQ]
  exact ⟨hlo, max_eq_left (by linarith)⟩

end CriticalCollapse.RiiOwnerA
