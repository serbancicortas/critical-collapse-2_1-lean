module

public import CriticalCollapse.Proofs.ExtOwnerD.InteriorMixed
public import CriticalCollapse.Proofs.ExtOwnerD.ThirdScalar
public import CriticalCollapse.Proofs.ExtOwnerD.ThirdLapse
public import CriticalCollapse.Proofs.ExtOwnerD.FourthRadius

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-TOP, all quantitative conclusions: on a classical class-three solution, the lower pointwise rows
and outgoing L4 imply all four source top bounds. Every mixed coefficient,
commuted source and top transport is derived internally. This analytic
intermediate leaves the separate class-three development construction to
the source regularity argument. Its constant precedes all domains/fields. -/
theorem p52pTop_bounds_of_lower_rows (Λ β C H : ℝ)
    (hβ : 1 ≤ β) (hC : 1 ≤ C) (hH : 0 ≤ H) :
    ∃ C_T : ℝ, 0 < C_T ∧
    ∀ (a b T : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ), a < b → b < 0 → 0 < T →
    let D := Icc a b ×ˢ Icc 0 T
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 3 Λ D Ω2 r φ →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |partialU D φ (u,V)| ≤ C*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) (u,V)| ≤ C*|u|^((j:ℝ)*β)) ∧
      (C⁻¹*|u| ≤ r (u,V) ∧ r (u,V) ≤ C*|u|) ∧
      (C⁻¹ ≤ -partialU D r (u,V) ∧ -partialU D r (u,V) ≤ C) ∧
      (C⁻¹*|u|^(β+1) ≤ partialV D r (u,V) ∧ partialV D r (u,V) ≤ C*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 3 → |((partialV D)^[i] r) (u,V)| ≤ C*|u|^((i:ℝ)*β+1)) ∧
      (C⁻¹*|u|^(β-1) ≤ Ω2 (u,V) ∧ Ω2 (u,V) ≤ C*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] ω) (u,V)| ≤ C*|u|^((j:ℝ)*β))) →
    (∀ V ∈ Icc 0 T,
      |((partialV D)^[3] φ) (b,V)| ≤ H*|b|^(3*β) ∧
      |((partialV D)^[3] ω) (b,V)| ≤ H*|b|^(3*β)) →
    ∀ p ∈ D,
      |((partialV D)^[3] φ) p| ≤ C_T*|p.1|^(3*β) ∧
      |((partialV D)^[3] ω) p| ≤ C_T*|p.1|^(3*β) ∧
      |((partialV D)^[4] r) p| ≤ C_T*|p.1|^(4*β+1) ∧
      |Cm232.mixedV (Icc a b) D 2 φ p| ≤ C_T*|p.1|^(2*β-1) := by
  obtain ⟨M,hM,hMixed⟩ := interior_mixed_of_lower_bounds 2 Λ β C hC
  obtain ⟨S,hS,hScalar⟩ := third_scalar_of_lower_jets Λ β C M H hβ hC hM.le hH
  obtain ⟨L,hL,hLapse⟩ := third_lapse_of_lower_jets Λ β C M (C+S) H
    hβ hC hM.le (by positivity) hH
  let K := C+S+L
  have hK : 0 < K := by dsimp [K]; positivity
  let R := 4*K*C+16*C*K^2
  let C_T := M+S+L+R+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hSCT : S ≤ C_T := by dsimp [C_T]; linarith
  have hLCT : L ≤ C_T := by dsimp [C_T]; linarith
  have hRCT : R ≤ C_T := by dsimp [C_T]; linarith
  have hMCT : M ≤ C_T := by dsimp [C_T]; linarith
  refine ⟨C_T,by dsimp [C_T]; positivity,?_⟩
  intro a b T Ω2 r φ hab hb hT
  dsimp only
  intro hs hrows hL4
  let D := Icc a b ×ˢ Icc 0 T
  let ω := fun p => Real.log (Ω2 p)
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hCp : 0 < C := by linarith
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact (mul_pos (inv_pos.mpr hCp) (abs_pos.mpr (hp.1.2.trans_lt hb).ne)).trans_le
      (hrows p.1 hp.1 p.2 hp.2).2.2.1.1
  have hs2 : IsDoubleNullSolution 2 Λ D Ω2 r φ :=
    ⟨by omega,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hm : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j ≤ 3, |Cm232.mixedV (Icc a b) D j r (u,V)| ≤ M*|u|^((j:ℝ)*β)) ∧
      (∀ j ≤ 2, |Cm232.mixedV (Icc a b) D j φ (u,V)| ≤ M*|u|^((j:ℝ)*β-1)) := by
    intro u hu V hV
    have hh := hMixed (Icc a b) (Icc 0 T) ordConnected_Icc ordConnected_Icc hIn hJn
      (fun s hs' => hs'.2.trans_lt hb) Ω2 r φ hs2 hrpos V hV
      (fun s hs' => hrows s hs' V hV) u hu
    exact ⟨hh.1,hh.2.1⟩
  have hrjets : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ 3,
      |((partialV D)^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*β+1) := by
    intro u hu V hV j hj
    rcases j with _|j
    · simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one,
        abs_of_pos (hrpos (u,V) ⟨hu,hV⟩)] using (hrows u hu V hV).2.2.1.2
    · by_cases hj0 : j = 0
      · subst j
        have hbnd := (hrows u hu V hV).2.2.2.2.1
        simp only [Nat.zero_add,Nat.cast_one,one_mul,Function.iterate_one]
        change |partialV D r (u,V)| ≤ C*|u|^(β+1)
        rw [abs_of_pos ((mul_pos (inv_pos.mpr hCp)
          (Real.rpow_pos_of_pos (abs_pos.mpr (hu.2.trans_lt hb).ne) _)).trans_le hbnd.1)]
        exact hbnd.2
      · exact (hrows u hu V hV).2.2.2.2.2.1 (j+1) (by omega) hj
  have hscalar : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |((partialV D)^[3] φ) (u,V)| ≤ S*|u|^(3*β) := by
    apply hScalar a b T Ω2 r φ hab hb hT hs
    · intro u hu V hV
      simpa only [div_eq_mul_inv,mul_comm] using (hrows u hu V hV).2.2.1
    · intro u hu V hV j hj hj3; exact hrjets u hu V hV j hj3
    · intro u hu V hV j hj hj2; exact (hm u hu V hV).1 j (by omega)
    · intro u hu V hV j hj hj2; exact (hrows u hu V hV).2.1 j hj hj2
    · intro u hu V hV j hj; exact (hm u hu V hV).2 j hj
    · intro V hV; exact (hL4 V hV).1
  have hφ3 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((partialV D)^[j] φ) p| ≤ (C+S)*|p.1|^((j:ℝ)*β) := by
    intro p hp j hj hj3
    by_cases hj2 : j ≤ 2
    · exact ((hrows p.1 hp.1 p.2 hp.2).2.1 j hj hj2).trans (by gcongr; linarith)
    · have hj' : j = 3 := by omega
      subst j
      exact (hscalar p.1 hp.1 p.2 hp.2).trans (by norm_num; gcongr; linarith)
  have hlapse : ∀ p ∈ D, |((partialV D)^[3] ω) p| ≤ L*|p.1|^(3*β) := by
    apply hLapse a b T Ω2 r φ hab hb hT hs hrpos
    · intro p hp; exact (hrows p.1 hp.1 p.2 hp.2).2.2.2.2.2.2.1.2
    · intro p hp; exact (hrows p.1 hp.1 p.2 hp.2).2.2.2.2.2.2.2
    · exact hφ3
    · intro p hp; exact (hm p.1 hp.1 p.2 hp.2).2
    · intro V hV; exact (hL4 V hV).2
  intro p hp
  refine ⟨(hscalar p.1 hp.1 p.2 hp.2).trans (by gcongr),
    (hlapse p hp).trans (by gcongr),?_,?_⟩
  · have hφK : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV D)^[j] φ) p| ≤ K*|p.1|^((j:ℝ)*β) := by
      intro j hj hj3
      exact (hφ3 p hp j hj hj3).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))
    have hωK : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV D)^[j] ω) p| ≤ K*|p.1|^((j:ℝ)*β) := by
      intro j hj hj3
      by_cases hj2 : j ≤ 2
      · exact ((hrows p.1 hp.1 p.2 hp.2).2.2.2.2.2.2.2 j hj hj2).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))
      · have hj' : j = 3 := by omega
        subst j
        exact (hlapse p hp).trans (by norm_num; exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))
    have hh := fourth_radius_of_third_bounds ordConnected_Icc ordConnected_Icc hIn hJn
      hs hCp.le hK.le hp (hp.1.2.trans_lt hb).ne (hrjets p.1 hp.1 p.2 hp.2) hφK hωK
    exact hh.trans (by change R*|p.1|^(4*β+1) ≤ _; gcongr)
  · have hh := (hm p.1 hp.1 p.2 hp.2).2 2 (by omega)
    exact hh.trans (by norm_num; gcongr)

end CriticalCollapse.ExtOwnerD
