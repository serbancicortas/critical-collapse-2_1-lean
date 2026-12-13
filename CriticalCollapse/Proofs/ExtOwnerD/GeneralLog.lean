module

public import CriticalCollapse.Proofs.Fb241.LrPointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P: general radius comparability and preliminary mixed-radius
weights imply both families of logarithmic coefficients. The coefficient
is fixed before the rectangle, radius, exponent and evaluation point. -/
theorem generalized_radius_log_coefficients (k : ℕ) (C R : ℝ) (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (a b T w : ℝ) (r : ℝ × ℝ → ℝ), a < b → b < 0 → 0 < T →
    ContDiffOn ℝ (k+1:ℕ) r (Icc a b ×ˢ Icc 0 T) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |u|/R ≤ r (u,V) ∧ r (u,V) ≤ R*|u|) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc a b ×ˢ Icc 0 T))^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*w+1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU (Icc a b ×ˢ Icc 0 T)
        ((partialV (Icc a b ×ˢ Icc 0 T))^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*w)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (u,V)| ≤
          L*|u|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1,
        |partialU (Icc a b ×ˢ Icc 0 T)
          ((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (u,V)| ≤
          L*|u|^((j:ℝ)*w-1)) := by
  let A := R*(C+R+1)
  have hRp : 0 < R := by linarith
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hCA : C ≤ A := by dsimp [A]; nlinarith
  have hRA : R ≤ A*(4/R) := by
    dsimp [A]
    field_simp
    nlinarith
  have hCscale : C ≤ A*(4/R) := by
    dsimp [A]
    field_simp
    nlinarith
  obtain ⟨L,hL,hl⟩ := Fb241.p52gLr_pointwise_of_radius_bounds k A hA
  let Lout := L*(R+1)
  have hLL : L ≤ Lout := by dsimp [Lout]; nlinarith
  refine ⟨Lout,by dsimp [Lout]; positivity,?_⟩
  intro a b T w r hab hb hT hr hrange hnormal hmixed u hu V hV
  let D := Icc a b ×ˢ Icc 0 T
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hDc : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact (div_pos (abs_pos.mpr (hp.1.2.trans_lt hb).ne) (by linarith : 0 < R)).trans_le
      (hrange p.1 hp.1 p.2 hp.2).1
  have hs (j : ℕ) : |u| *(|u|^w)^j = |u|^((j:ℝ)*w+1) := by
    rw [← Real.rpow_mul_natCast hx.le,Real.rpow_add hx,Real.rpow_one]
    rw [show w*(j:ℝ) = (j:ℝ)*w by ring]
    ring
  have hn (s : ℝ) (hs' : s ∈ Icc 0 T) (j : ℕ) (hj : j ≤ k) :
      |((partialV D)^[j] r) (u,s)| ≤ A*((4/R)*|u|) *(|u|^w)^j := by
    by_cases hj0 : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,pow_zero,mul_one]
      rw [abs_of_pos (hrpos (u,s) ⟨hu,hs'⟩)]
      exact (hrange u hu s hs').2.trans (by
        have hh := mul_le_mul_of_nonneg_right hRA hx.le
        nlinarith)
    · have hh := hnormal u hu s hs' j (by omega) hj
      rw [← hs,← mul_assoc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_right hCscale hx.le] : C*|u| ≤ A*((4/R)*|u|))
        (pow_nonneg (Real.rpow_nonneg hx.le _) j))
  have hm (s : ℝ) (hs' : s ∈ Icc 0 T) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] r) (u,s)| ≤ A*(|u|^w)^j := by
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring]
    exact (hmixed u hu s hs' j hj).trans
      (mul_le_mul_of_nonneg_right hCA (by positivity))
  have hh := hl D D r r hD hD hDc hDc hr hr hrpos hrpos
    (Icc 0 T) (Icc 0 T) (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hT)
    u V ((4/R)*|u|) (|u|^w) 2 hV h0 (by positivity) (Real.rpow_pos_of_pos hx _) (by norm_num)
    (fun s hs' => ⟨hu,hs'⟩) (fun s hs' => ⟨hu,hs'⟩)
    (by convert (hrange u hu V hV).1 using 1; ring)
    (by convert (hrange u hu 0 h0).1 using 1; ring) (hn V hV) (hn 0 h0)
    (fun j hj => (abs_sub _ _).trans (by linarith [hn V hV j hj,hn 0 h0 j hj]))
    (hm V hV) (hm 0 h0)
    (fun j hj => (abs_sub _ _).trans (by linarith [hm V hV j hj,hm 0 h0 j hj]))
  constructor
  · intro j hj hjk
    have hh' := (hh.1 j hj hjk).1
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right hLL (by positivity))
  · intro j hj
    have hh' := (hh.2 j hj).1
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring] at hh'
    apply hh'.trans
    rw [Real.rpow_sub hx,Real.rpow_one]
    have hcoef : L/((4/R)*|u|) ≤ Lout/|u| := by
      apply (div_le_div_iff₀ (by positivity : 0 < (4/R)*|u|) hx).mpr
      have he : Lout*((4/R)*|u|) = (L*(R+1)*4/R)*|u| := by dsimp [Lout]; ring
      rw [he]
      apply mul_le_mul_of_nonneg_right _ hx.le
      apply (le_div_iff₀ hRp).mpr
      nlinarith
    have hh'' := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx.le ((j:ℝ)*w))
    convert hh'' using 1; ring

end CriticalCollapse.ExtOwnerD
