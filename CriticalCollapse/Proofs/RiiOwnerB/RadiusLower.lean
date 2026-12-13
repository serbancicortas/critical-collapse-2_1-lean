module

public import CriticalCollapse.Proofs.Rii283.UniversalBootstrap
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2, first sentence):
the actual source radius lies between |u|/4 and |u| throughout every bootstrap
rectangle, below one cutoff fixed before either canonical sign, fields and corner.
The landed full preliminary export supplies its radius error bound. This is the
radius clause of RII-C0B, not its remaining comparisons or extension clauses. -/
theorem riiC0B_radius_lower (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ u v : ℝ, (u, v) ∈ regionII c Λ uIn →
      Rii283.regionIIUVRect c Λ uIn u v ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ Rii283.regionIIUVRect c Λ uIn u v,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ Rii283.regionIIUVRect c Λ uIn u v,
        |p.1| / 4 ≤ r p ∧ r p ≤ |p.1| ∧ 0 < r p := by
  obtain ⟨UP, hUP, Cr, hCr, HP⟩ :=
    Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  obtain ⟨US, hUS, HS⟩ := Riia291.power_absorb
    (a := 1) (b := q + 2) (by linarith : 1 < q + 2) hCr
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨min UP US, lt_min hUP hUS, ?_⟩
  intro c hc uIn huIn D Ω2 r φ u v hcorner hsub hsol hdata hboot p hp
  have huP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith [huIn.1, min_le_left UP US], huIn.2⟩
  have hpre := HP c hc uIn huP D Ω2 r φ u v hcorner hsub hsol hdata hboot p hp
  have hrad : |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) := by
    simpa only [neg_div, sub_neg_eq_add] using hpre.2.2.2.2.2.2.1
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxS : |p.1| ≤ US := by
    rw [abs_of_neg hp.1.2.1]
    linarith [hp.1.1, huIn.1, min_le_right UP US]
  have hsmall : Cr * |p.1| ^ (c ^ 2 + 2) ≤ |p.1| / 4 := by
    simpa only [hc, q, Real.rpow_one, div_eq_mul_inv, mul_comm, one_mul] using HS |p.1| hx hxS
  have hrad' := hrad.trans hsmall
  rw [abs_of_neg hp.1.2.1] at hrad'
  have hlow := (abs_le.mp hrad').1
  have hhigh := (abs_le.mp hrad').2
  rw [abs_of_neg hp.1.2.1]
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [hp.1.2.1]

end CriticalCollapse.RiiOwnerB
