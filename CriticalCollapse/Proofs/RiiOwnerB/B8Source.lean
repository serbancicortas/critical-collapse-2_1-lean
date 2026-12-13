module

public import CriticalCollapse.Proofs.RiiOwnerB.Interpolation
public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-D2PHI (RII-MAIN-GAPS L.332–333): the B8 interpolation
applies to the actual matching endpoint, with one coefficient before both
canonical signs, initial times and points. No curve comparison is assumed;
it is derived from the frozen source curve. -/
theorem b8_actual_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ p ∈ regionIIV n c Λ uIn,
      |p.1| ^ (c ^ 2) * (|p.2| ^ ((n : ℝ) - 1) *
          |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) ≤
        C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * c ^ 2 + 1)) := by
  let q := (2 * (n : ℝ) - 1) / (2 * n)
  let β := (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  let J := K ^ (1 / (2 * (n : ℝ)))
  have hK : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hJ : 0 < J := Real.rpow_pos_of_pos hK _
  refine ⟨J ^ (1 / (2 * β)), Real.rpow_pos_of_pos hJ _, ?_⟩
  intro c hc uIn huIn p hp
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  have hx : 0 < |p.1| := abs_pos.mpr hg.2.1.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hg.2.1]; linarith [huIn.1, hg.1]
  have hy : 0 < |p.2| := abs_pos.mpr hg.2.2.2.ne
  let a := uCurve c Λ (-|p.2| ^ (2 * n))
  have hhor := regionIIV_horizontal hn hc hΛ hp
  have haP := hhor.2 a ⟨hhor.1, le_rfl⟩
  have ha := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (a, p.2)).1 haP
  have hm : 0 < |a| := abs_pos.mpr ha.2.1.ne
  have hcurve := matching_curve_power hn hc hΛ hp
  change |p.2| ^ (2 * (n : ℝ)) = Riid288.curveK c Λ * |a| ^ (c ^ 2 + 2) at hcurve
  have hKeq : Riid288.curveK c Λ = K := by simp only [Riid288.curveK, zC, hc]; rfl
  rw [hKeq] at hcurve
  have he : (c ^ 2 + 2) * (1 / (2 * (n : ℝ))) = β := by
    rw [hc]
    dsimp [β]
    field_simp
    ring
  have hycurve : |p.2| = J * |a| ^ β := by
    calc
      _ = (|p.2| ^ (2 * (n : ℝ))) ^ (1 / (2 * (n : ℝ))) := by
        rw [← Real.rpow_mul hy.le, mul_one_div_cancel (by positivity : 2 * (n : ℝ) ≠ 0), Real.rpow_one]
      _ = (K * |a| ^ (c ^ 2 + 2)) ^ (1 / (2 * (n : ℝ))) := congrArg (fun z : ℝ => z ^ (1 / (2 * (n : ℝ)))) hcurve
      _ = _ := by rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hm.le, he]
  have H := b8_interpolation (n : ℝ) hnR hx hx1 hy hm hJ hycurve.le
  simpa only [← hc] using H

end CriticalCollapse.RiiOwnerB
