module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyIntegrals
public import CriticalCollapse.Proofs.ExtOwnerB.ScalarCrossBounds

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-DA3/P5IMP-DA4, source regularity
(P51-P52-IMPROVE sections 4.1–4.2): the actual difference forcing
is C(k-1), from the two classical solutions and positive radii. -/
theorem difference_forcing_regular {D : Set (ℝ × ℝ)} {k : ℕ} {Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hδ : IsDoubleNullSolution k Λ D Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ D Ωε rε φε)
    (hrδ : ∀ p ∈ D, 0 < rδ p) (hrε : ∀ p ∈ D, 0 < rε p) :
    ContDiffOn ℝ (k-1:ℕ) (Cm232.differenceForcing D rδ rε φε) D := by
  have hk := hδ.1
  have hD := hδ.2.1
  have hrδ' : ContDiffOn ℝ (k-1+1:ℕ) rδ D := hδ.2.2.2.1.of_le (by norm_cast; omega)
  have hrε' : ContDiffOn ℝ (k-1+1:ℕ) rε D := hε.2.2.2.1.of_le (by norm_cast; omega)
  have hφ : ContDiffOn ℝ (k-1+1:ℕ) φε D := hε.2.2.2.2.1.of_le (by norm_cast; omega)
  exact ((Calc.contDiffOn_partialV hD hφ).mul
    (((Calc.contDiffOn_partialU hD hrε').div (hrε'.of_le (by norm_cast; omega))
        (fun p hp => (hrε p hp).ne')).sub
      ((Calc.contDiffOn_partialU hD hrδ').div (hrδ'.of_le (by norm_cast; omega))
        (fun p hp => (hrδ p hp).ne')))).add
    ((Calc.contDiffOn_partialU hD hφ).mul
      (((Calc.contDiffOn_partialV hD hrε').div (hrε'.of_le (by norm_cast; omega))
          (fun p hp => (hrε p hp).ne')).sub
        ((Calc.contDiffOn_partialV hD hrδ').div (hrδ'.of_le (by norm_cast; omega))
          (fun p hp => (hrδ p hp).ne'))))

/-- Graph nodes P5IMP-DA3/P5IMP-DA4, DF-square bulk bound
(P51-P52-IMPROVE sections 4.1–4.2): the source DF weight gives its
cubic-V L2 amplitude with no endpoint loss. This is the square estimate
used in S2d and in the outgoing recurrence. -/
theorem difference_forcing_square_bulk {u b V ε χ w η₁ C_D : ℝ} {i : ℕ}
    {F : ℝ × ℝ → ℝ} (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V)
    (hε : 0 < ε) (hw : 1 ≤ w) (hη₁ : 0 ≤ η₁) (hCD : 0 ≤ C_D)
    (hF : ContinuousOn F (Icc u b ×ˢ Icc 0 V))
    (hpoint : ∀ s ∈ Icc u b, ∀ v ∈ Icc 0 V,
      |F (s,v)| ≤ C_D*ε^χ*v*|s|^(((i:ℝ)+1)*w+η₁-1)) :
    (∫ s in u..b, ∫ v in 0..V, |s| *(F (s,v))^2) ≤
      (C_D*ε^χ*V^(3/2:ℝ)*|u|^(((i:ℝ)+1)*w+η₁))^2 := by
  let e := ((i:ℝ)+1)*w+η₁
  have hq : 1 ≤ 2*e := by dsimp [e]; nlinarith [(show (0:ℝ) ≤ i from Nat.cast_nonneg i)]
  have hW : ContinuousOn (fun p : ℝ × ℝ => |p.1| *(F p)^2) (Icc u b ×ˢ Icc 0 V) :=
    continuous_fst.abs.continuousOn.mul (hF.pow 2)
  have hh := rectangle_power_cubic hub hb hV (sq_nonneg (C_D*ε^χ)) hq hW
    (by
      intro s hs v hv
      have hsp : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hb).ne
      have hbound := hpoint s hs v hv
      have hbase : 0 ≤ C_D*ε^χ*v*|s|^(e-1) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg hCD (Real.rpow_nonneg hε.le χ)) hv.1) (Real.rpow_nonneg hsp.le _)
      have hsquare : (F (s,v))^2 ≤ (C_D*ε^χ*v*|s|^(e-1))^2 := by
        have habs : (|F (s,v)|)^2 = (F (s,v))^2 := sq_abs _
        change |F (s,v)| ≤ C_D*ε^χ*v*|s|^(e-1) at hbound
        nlinarith [abs_nonneg (F (s,v))]
      dsimp only
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg s) (sq_nonneg _))]
      apply (mul_le_mul_of_nonneg_left hsquare (abs_nonneg s)).trans_eq
      have hspow : (|s|^(e-1))^2 = |s|^((e-1)*2) := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hsp.le]
        norm_num
      rw [mul_pow,hspow]
      have he : |s| *(|s|^((e-1)*2)) = |s|^(2*e-1) := by
        rw [mul_comm,← Real.rpow_add_one hsp.ne']
        congr 1
        ring
      rw [show |s| *((C_D*ε^χ*v)^2*|s|^((e-1)*2)) = (C_D*ε^χ)^2*v^2*(|s| *|s|^((e-1)*2)) by ring,he])
  apply le_trans (le_abs_self _) (hh.trans_eq ?_)
  have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV]
    norm_num
  have hupow : (|u|^e)^2 = |u|^(2*e) := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg u)]
    congr 1
    ring
  change (C_D*ε^χ)^2*V^3*|u|^(2*e) = (C_D*ε^χ*V^(3/2:ℝ)*|u|^e)^2
  simp only [mul_pow,hV3,hupow]

end CriticalCollapse.ExtOwnerB
