module

public import CriticalCollapse.Proofs.Fb241.LrPointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-phi,
coefficient step for L2145–2146: the preliminary radius and mixed-radius
weights imply both families of logarithmic coefficients. The coefficient
is fixed before the rectangle, radius, exponent and evaluation point. -/
theorem radius_log_coefficients_of_bounds (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (a b T w : ℝ) (r : ℝ × ℝ → ℝ), a < b → b < 0 → 0 < T →
    ContDiffOn ℝ (k+1:ℕ) r (Icc a b ×ˢ Icc 0 T) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |u|/4 ≤ r (u,V) ∧ r (u,V) ≤ |u|) →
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
  obtain ⟨L,hL,hl⟩ := Fb241.p52gLr_pointwise_of_radius_bounds k C hC
  refine ⟨L,hL,?_⟩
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
    exact (div_pos (abs_pos.mpr (hp.1.2.trans_lt hb).ne) (by norm_num)).trans_le
      (hrange p.1 hp.1 p.2 hp.2).1
  have hs (j : ℕ) : |u| *(|u|^w)^j = |u|^((j:ℝ)*w+1) := by
    rw [← Real.rpow_mul_natCast hx.le,Real.rpow_add hx,Real.rpow_one]
    rw [show w*(j:ℝ) = (j:ℝ)*w by ring]
    ring
  have hn (s : ℝ) (hs' : s ∈ Icc 0 T) (j : ℕ) (hj : j ≤ k) :
      |((partialV D)^[j] r) (u,s)| ≤ C*|u| *(|u|^w)^j := by
    by_cases hj0 : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,pow_zero,mul_one]
      rw [abs_of_pos (hrpos (u,s) ⟨hu,hs'⟩)]
      exact (hrange u hu s hs').2.trans (by nlinarith)
    · rw [mul_assoc,hs]
      exact hnormal u hu s hs' j (by omega) hj
  have hm (s : ℝ) (hs' : s ∈ Icc 0 T) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] r) (u,s)| ≤ C*(|u|^w)^j := by
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring]
    exact hmixed u hu s hs' j hj
  have hh := hl D D r r hD hD hDc hDc hr hr hrpos hrpos
    (Icc 0 T) (Icc 0 T) (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hT)
    u V |u| (|u|^w) 2 hV h0 hx (Real.rpow_pos_of_pos hx _) (by norm_num)
    (fun s hs' => ⟨hu,hs'⟩) (fun s hs' => ⟨hu,hs'⟩)
    (hrange u hu V hV).1 (hrange u hu 0 h0).1 (hn V hV) (hn 0 h0)
    (fun j hj => (abs_sub _ _).trans (by linarith [hn V hV j hj,hn 0 h0 j hj]))
    (hm V hV) (hm 0 h0)
    (fun j hj => (abs_sub _ _).trans (by linarith [hm V hV j hj,hm 0 h0 j hj]))
  constructor
  · intro j hj hjk
    have hh' := (hh.1 j hj hjk).1
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring] at hh'
    exact hh'
  · intro j hj
    have hh' := (hh.2 j hj).1
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring] at hh'
    convert hh' using 1
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring

end CriticalCollapse.ExtOwnerA
