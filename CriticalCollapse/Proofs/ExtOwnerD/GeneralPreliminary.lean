module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralRadius
public import CriticalCollapse.Proofs.Pa236.Mixed
public import CriticalCollapse.Proofs.Pa236.LapseJets
public import CriticalCollapse.Proofs.Pa236.Radius

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P: the preliminary
radius, lapse and mixed-radius estimates on a classical bootstrap rectangle
follow from the complete B1–B7 data and A1–A2. The radius comparabilities
are general, and neither outgoing Taylor data nor an asymptotic radius
gauge is assumed. The mixed coefficient precedes all rectangles and deltas. -/
theorem generalized_preliminary (k : ℕ) (Λ β C_H : ℝ) (hk : 2 ≤ k) (hCH : 1 ≤ C_H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b T δ₁ δ₂ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 → 0 < δ₁ → 0 < δ₂ →
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |((partialV D)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ V*|u|^((i:ℝ)*β+δ₂)) →
    (∀ u ∈ Icc a b, |u|^δ₁ ≤ (2*C_H)⁻¹ ∧ |u|^β ≤ 1/2 ∧
      |u|^δ₂ ≤ Real.log 2 ∧ K*|u|^β ≤ (2*C_H)⁻¹) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      ((2*C_H)⁻¹*|u|^(β+1) ≤ partialV D r (u,V) ∧ partialV D r (u,V) ≤ 2*C_H*|u|^(β+1)) ∧
      ((2*C_H)⁻¹*|u| ≤ r (u,V) ∧ r (u,V) ≤ 2*C_H*|u|) ∧
      ((2*C_H)⁻¹*|u|^(β-1) ≤ Ω (u,V) ∧ Ω (u,V) ≤ 2*C_H*|u|^(β-1)) ∧
      (∀ j ≤ k, |((partialV D)^[j] r) (u,V)| ≤ 2*C_H*|u|^((j:ℝ)*β+1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ 2*C_H*|u|^((j:ℝ)*β)) ∧
      (∀ i ≤ k-1, |((partialV D)^[i] r) (u,V)-((partialV D)^[i] r) (u,0)| ≤ 2*C_H*V*|u|^(((i:ℝ)+1)*β+1)) ∧
      (∀ i ≤ k-1, |partialU D ((partialV D)^[i] r) (u,V)-partialU D ((partialV D)^[i] r) (u,0)| ≤ K*V*|u|^(((i:ℝ)+1)*β)) ∧
      ((2*C_H)⁻¹ ≤ -partialU D r (u,V) ∧ -partialU D r (u,V) ≤ 2*C_H) := by
  have hCp : 0 < C_H := by linarith
  have h2Cp : 0 < 2*C_H := by positivity
  have hInv : C_H⁻¹ = 2*(2*C_H)⁻¹ := by field_simp
  have hInvLe : (2*C_H)⁻¹ ≤ C_H := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ h2Cp).mpr
    nlinarith
  obtain ⟨A,hA,hAj⟩ := Pa236.p52gPa_lapse_jets k (2*C_H) (by linarith)
  let K₀ := |Λ|/2*(2:ℝ)^k*A*(2*C_H)
  let K := K₀+1
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro a b T δ₁ δ₂ Ω r φ hab hb ha1 hT hT1 hδ₁ hδ₂
  dsimp only
  intro hs hB hboot hsmall
  let D := Icc a b ×ˢ Icc 0 T
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hrbase (u : ℝ) (hu : u ∈ Icc a b) (j : ℕ) (hj : j ≤ k) :
      |((partialV D)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*β+1) := by
    obtain ⟨_,_,hr,_,hv,hj',_,_⟩ := hB u hu
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      rw [abs_of_pos ((mul_pos (inv_pos.mpr hCp) (hx u hu).1).trans_le hr.1)]
      exact hr.2
    | succ j =>
      by_cases hz : j = 0
      · subst j
        simp only [Nat.zero_add,Nat.cast_one,one_mul]
        change |partialV D r (u,0)| ≤ _
        rw [abs_of_pos ((mul_pos (inv_pos.mpr hCp) (Real.rpow_pos_of_pos (hx u hu).1 _)).trans_le hv.1)]
        exact hv.2
      · exact hj' (j+1) (by omega) (by omega)
  have hnormal (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |((partialV D)^[j] r) (u,V)| ≤ 2*C_H*|u|^((j:ℝ)*β+1) := by
    have h := Pa236.p52gPa_radius_derivative (hu.2.trans_lt hb) (hx u hu).2
      (show V ∈ Icc 0 1 from ⟨hV.1,hV.2.trans hT1⟩) hδ₁.le
      (hrbase u hu) (fun i hi => (hboot u hu V hV i hi).1)
      (i := j-1) (by omega) (by omega)
    have he : j-1+1 = j := by omega
    have heR : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast he
    rw [he,heR] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : C_H+1 ≤ 2*C_H) (by positivity))
  have hlog (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k-1) :
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ 2*C_H*|u|^((j:ℝ)*β) := by
    have hh := Pa236.p52gPa_logLapse_derivative (hu.2.trans_lt hb) (hx u hu).2
      (show V ∈ Icc 0 1 from ⟨hV.1,hV.2.trans hT1⟩) hδ₂.le
      (fun j hj hjk => (hB u hu).2.2.2.2.2.2.2 j hj (by omega))
      (fun i hi => (hboot u hu V hV i hi).2) hj hjk
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith : C_H+1 ≤ 2*C_H) (by positivity))
  have hRv (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T) :
      (2*C_H)⁻¹*|u|^(β+1) ≤ partialV D r (u,V) ∧ partialV D r (u,V) ≤ 2*C_H*|u|^(β+1) := by
    have he := (hboot u hu V hV 0 (by omega)).1
    simp only [Nat.cast_zero,zero_add,one_mul,Function.iterate_one] at he
    change |partialV D r (u,V)-partialV D r (u,0)| ≤ _ at he
    have hw : V*|u|^(β+1+δ₁) ≤ (2*C_H)⁻¹*|u|^(β+1) := by
      rw [Real.rpow_add (hx u hu).1]
      have hh := mul_le_mul (hV.2.trans hT1) (hsmall u hu).1
        (Real.rpow_nonneg (abs_nonneg u) δ₁) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (abs_nonneg u) (β+1))]
    have hbase : C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧
        partialV D r (u,0) ≤ C_H*|u|^(β+1) := (hB u hu).2.2.2.2.1
    rw [hInv] at hbase
    constructor
    · linarith [(abs_le.mp (he.trans hw)).1]
    · have hp : (2*C_H)⁻¹*|u|^(β+1) ≤ C_H*|u|^(β+1) := mul_le_mul_of_nonneg_right hInvLe (by positivity)
      linarith [(abs_le.mp (he.trans hw)).2,hbase.2]
  have hrange (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T) :
      (2*C_H)⁻¹*|u| ≤ r (u,V) ∧ r (u,V) ≤ 2*C_H*|u| := by
    have hrd := hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
    have hmono : MonotoneOn (fun v => r (u,v)) (Icc 0 T) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => partialV D r (u,v)) (convex_Icc 0 T)
      · intro v hv
        exact (Calc.hasDerivWithinAt_slice_partialV hu (hrd (u,v) ⟨hu,hv⟩)).continuousWithinAt
      · intro v hv
        exact (Calc.hasDerivWithinAt_slice_partialV hu
          (hrd (u,v) ⟨hu,interior_subset hv⟩)).mono interior_subset
      · intro v hv
        exact (mul_nonneg (inv_nonneg.mpr h2Cp.le) (Real.rpow_nonneg (abs_nonneg u) _)).trans
          (hRv u hu v (interior_subset hv)).1
    have hr0 := (hB u hu).2.2.1
    have hi := normal_increment_of_next_bound rfl hab hT
      (hs.2.2.2.1.of_le (by exact_mod_cast (show k ≤ k+1 by omega)))
      (show 0+1 ≤ k by omega) u hu (fun v hv => hnormal u hu v hv 1 (by omega) (by omega)) V hV
    simp only [Function.iterate_zero_apply,Nat.cast_one,one_mul] at hi
    have hgain : 2*C_H*V*|u|^(β+1) ≤ C_H*|u| := by
      rw [Real.rpow_add (hx u hu).1,Real.rpow_one]
      have hh := mul_le_mul (hV.2.trans hT1) (hsmall u hu).2.1
        (Real.rpow_nonneg (abs_nonneg u) β) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*C_H*|u| by positivity)]
    constructor
    · have hh : (2*C_H)⁻¹*|u| ≤ C_H⁻¹*|u| := by
        rw [hInv]
        nlinarith [mul_nonneg (inv_nonneg.mpr h2Cp.le) (abs_nonneg u)]
      exact hh.trans (hr0.1.trans (hmono h0 hV hV.1))
    · linarith [(abs_le.mp (hi.trans hgain)).2,hr0.2]
  have hΩrange (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T) :
      (2*C_H)⁻¹*|u|^(β-1) ≤ Ω (u,V) ∧ Ω (u,V) ≤ 2*C_H*|u|^(β-1) := by
    have he := (hboot u hu V hV 0 (by omega)).2
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add] at he
    have hlogdiff : |Real.log (Ω (u,V))-Real.log (Ω (u,0))| ≤ Real.log 2 := by
      have hh : V*|u|^δ₂ ≤ Real.log 2 := by
        exact (mul_le_mul_of_nonneg_right (hV.2.trans hT1) (Real.rpow_nonneg (abs_nonneg u) _)).trans (by simpa using (hsmall u hu).2.2.1)
      exact he.trans hh
    have hpos := hs.2.2.2.2.2.1 (u,V) ⟨hu,hV⟩
    have hpos0 := hs.2.2.2.2.2.1 (u,0) ⟨hu,h0⟩
    have hbase := (hB u hu).2.2.2.2.2.2.1
    have hl : Ω (u,0)/2 ≤ Ω (u,V) := by
      have hh := Real.exp_le_exp.mpr (show Real.log (Ω (u,0))-Real.log 2 ≤ Real.log (Ω (u,V)) by linarith [(abs_le.mp hlogdiff).1])
      simpa only [Real.exp_sub,Real.exp_log hpos0,Real.exp_log hpos,Real.exp_log (by norm_num : (0:ℝ)<2)] using hh
    have hh : Ω (u,V) ≤ 2*Ω (u,0) := by
      have hh := Real.exp_le_exp.mpr (show Real.log (Ω (u,V)) ≤ Real.log 2+Real.log (Ω (u,0)) by linarith [(abs_le.mp hlogdiff).2])
      simpa only [Real.exp_add,Real.exp_log hpos0,Real.exp_log hpos,Real.exp_log (by norm_num : (0:ℝ)<2)] using hh
    constructor
    · rw [hInv] at hbase
      linarith [hbase.1]
    · linarith [hbase.2]
  have hnormal0 (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T) :
      ∀ j ≤ k, |((partialV D)^[j] r) (u,V)| ≤ 2*C_H*|u|^((j:ℝ)*β+1) := by
    intro j hj
    by_cases hz : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      rw [abs_of_pos ((mul_pos (inv_pos.mpr h2Cp) (hx u hu).1).trans_le (hrange u hu V hV).1)]
      exact (hrange u hu V hV).2
    · exact hnormal u hu V hV j (by omega) hj
  have hcl : D ⊆ closure (interior D) := Cm232.product_subset_closure_interior
    ordConnected_Icc ordConnected_Icc
    ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
    ⟨0,h0,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hmix (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T) (i : ℕ) (hi : i ≤ k-1) :
      |partialU D ((partialV D)^[i] r) (u,V)-partialU D ((partialV D)^[i] r) (u,0)| ≤ K*V*|u|^(((i:ℝ)+1)*β) := by
    have hlap := hAj D Ω hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 u T |u| β hT (hx u hu).1
      (fun v hv => ⟨hu,hv⟩)
      (fun v hv => (hΩrange u hu v hv).2.trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left h2Cp.le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))) (by positivity)))
      (fun j hj hjk v hv => (hlog u hu v hv j hj hjk).trans (by gcongr; linarith))
    have hh := Pa236.p52gPa_mixed_increment (B := 2*C_H) hT hs hcl (fun v hv => show (u,v) ∈ D from ⟨hu,hv⟩)
      (hx u hu).1 hlap
      (by
        intro j hj v hv
        have he : 2*C_H*|u| * (|u|^β)^j = 2*C_H*|u|^((j:ℝ)*β+1) := by
          rw [← Real.rpow_mul_natCast (hx u hu).1.le,Real.rpow_add (hx u hu).1,Real.rpow_one]
          rw [mul_comm β (j:ℝ)]
          ring
        rw [he]
        exact hnormal0 u hu v hv j (by omega)) hi hV
    apply hh.trans
    have hi2 : (2:ℝ)^i ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (hi.trans (Nat.sub_le _ _))
    have hc : |Λ|/2*(2:ℝ)^i*A*(2*C_H) ≤ K := by
      have hh := mul_le_mul_of_nonneg_right hi2 (show 0 ≤ |Λ|/2*A*(2*C_H) by positivity)
      dsimp [K,K₀]
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hV.1) (by positivity)
  intro u hu V hV
  refine ⟨hRv u hu V hV,hrange u hu V hV,hΩrange u hu V hV,hnormal0 u hu V hV,
    hlog u hu V hV,?_,hmix u hu V hV,?_⟩
  · intro i hi
    simpa only [Nat.cast_add,Nat.cast_one] using normal_increment_of_next_bound rfl hab hT
      (hs.2.2.2.1.of_le (by exact_mod_cast (show k ≤ k+1 by omega)))
      (show i+1 ≤ k by omega) u hu (fun v hv => hnormal0 u hu v hv (i+1) (by omega)) V hV
  · have hh := hmix u hu V hV 0 (by omega)
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] at hh
    have hgain : K*V*|u|^β ≤ (2*C_H)⁻¹ := by
      have hV0 := hV.1
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV.2.trans hT1) (by dsimp [K]; positivity)) (by positivity)).trans
        (by simpa using (hsmall u hu).2.2.2)
    have hb := (hB u hu).2.2.2.1
    rw [hInv] at hb
    constructor <;> linarith [(abs_le.mp (hh.trans hgain)).1,(abs_le.mp (hh.trans hgain)).2]

end CriticalCollapse.ExtOwnerD
