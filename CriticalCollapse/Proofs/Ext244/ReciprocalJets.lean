module

public import CriticalCollapse.Proofs.Ext244.LogRadius

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87):
Leibniz applied to f times its reciprocal gives the exact all-order
reciprocal-jet recurrence. Derivatives are within the classical domain. -/
theorem p52gLr_reciprocal_recurrence {J : Set ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (n+1:ℕ) f J)
    (hnz : ∀ v ∈ J, f v ≠ 0) {v : ℝ} (hv : v ∈ J) :
    iteratedDerivWithin (n+1) (fun t => (f t)⁻¹) J v =
      -(f v)⁻¹ * ∑ j ∈ Finset.range (n+1), ((n+1).choose (j+1):ℝ) *
        iteratedDerivWithin (j+1) f J v *
        iteratedDerivWithin (n-j) (fun t => (f t)⁻¹) J v := by
  have hi : ContDiffOn ℝ (n+1:ℕ) (fun t => (f t)⁻¹) J := hf.inv hnz
  have he : Set.EqOn (f*(fun t => (f t)⁻¹)) (fun _ => (1:ℝ)) J := by
    intro t ht
    simp only [Pi.mul_apply,mul_inv_cancel₀ (hnz t ht)]
  have hp := iteratedDerivWithin_mul hv hJ (hf v hv) (hi v hv)
  rw [iteratedDerivWithin_congr he hv,iteratedDerivWithin_const,
    ite_eq_right (by omega : n+1 ≠ 0),Finset.sum_range_succ'] at hp
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDerivWithin_zero,
    Nat.sub_zero,Nat.add_sub_add_right] at hp
  have hv0 := hnz v hv
  field_simp
  simp only [one_div]
  linear_combination -hp

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87–88):
the normalized reciprocal-jet hierarchy is uniformly bounded and has
uniform relative differences at every finite order. The recurrence inputs
are the preceding Leibniz identity, not additional source assumptions of
FB. The coefficient is chosen before all jets and the relative error. -/
theorem p52gLr_reciprocal_sequence_bounds (n : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (X Y R S : ℕ → ℝ) (ρ : ℝ), 0 ≤ ρ → 1/4 ≤ X 0 → 1/4 ≤ Y 0 →
      (∀ j ≤ n, |X j| ≤ C) → (∀ j ≤ n, |Y j| ≤ C) →
      (∀ j ≤ n, |X j-Y j| ≤ C*ρ) →
      R 0 = (X 0)⁻¹ → S 0 = (Y 0)⁻¹ →
      (∀ m < n, R (m+1) = -(X 0)⁻¹ *
        ∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*X (j+1)*R (m-j)) →
      (∀ m < n, S (m+1) = -(Y 0)⁻¹ *
        ∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*Y (j+1)*S (m-j)) →
      ∀ j ≤ n, |R j| ≤ A ∧ |S j| ≤ A ∧ |R j-S j| ≤ A*ρ := by
  have hC0 : 0 < C := by linarith
  induction n with
  | zero =>
    refine ⟨16*C+4,by positivity,?_⟩
    intro X Y R S ρ hρ hX0 hY0 _hX _hY hd hR hS _hr _hs j hj
    have hj0 : j = 0 := by omega
    subst j
    obtain ⟨hiX,hiY,hiD⟩ := p52gLr_reciprocal_difference (x := 1) (by norm_num) hX0 hY0
    rw [hR,hS]
    norm_num only [div_one,one_pow] at hiX hiY hiD
    refine ⟨hiX.trans (by linarith),hiY.trans (by linarith),?_⟩
    calc
      _ ≤ 16*|X 0-Y 0| := hiD
      _ ≤ 16*(C*ρ) := mul_le_mul_of_nonneg_left (hd 0 le_rfl) (by norm_num)
      _ ≤ (16*C+4)*ρ := by nlinarith
  | succ n ih =>
    obtain ⟨A,hA,hbound⟩ := ih
    let B : ℝ := 2^(n+1)
    let L : ℝ := ((n+1:ℕ):ℝ)*B*C*A
    let K : ℝ := (16*C+8)*L
    have hB : 0 < B := by dsimp [B]; positivity
    have hL : 0 < L := by dsimp [L]; positivity
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨max A K,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
    intro X Y R S ρ hρ hX0 hY0 hX hY hd hR hS hr hs j hj
    have hprev := hbound X Y R S ρ hρ hX0 hY0
      (fun j hj => hX j (by omega)) (fun j hj => hY j (by omega))
      (fun j hj => hd j (by omega)) hR hS
      (fun m hm => hr m (by omega)) (fun m hm => hs m (by omega))
    by_cases hjn : j ≤ n
    · obtain ⟨h1,h2,h3⟩ := hprev j hjn
      exact ⟨h1.trans (le_max_left _ _),h2.trans (le_max_left _ _),
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ)⟩
    have hjtop : j = n+1 := by omega
    subst j
    let TX := ∑ j ∈ Finset.range (n+1), ((n+1).choose (j+1):ℝ)*X (j+1)*R (n-j)
    let TY := ∑ j ∈ Finset.range (n+1), ((n+1).choose (j+1):ℝ)*Y (j+1)*S (n-j)
    have hchoose (j : ℕ) : |((n+1).choose (j+1):ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      dsimp only [B]
      exact_mod_cast Nat.choose_le_two_pow (n+1) (j+1)
    have hsum (Z W : ℕ → ℝ)
        (hZ : ∀ j ≤ n+1, |Z j| ≤ C) (hW : ∀ j ≤ n, |W j| ≤ A) :
        |∑ j ∈ Finset.range (n+1), ((n+1).choose (j+1):ℝ)*Z (j+1)*W (n-j)| ≤ L := by
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1),
            |((n+1).choose (j+1):ℝ)*Z (j+1)*W (n-j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (n+1), B*C*A := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn := Finset.mem_range.mp hj
          rw [abs_mul,abs_mul]
          exact mul_le_mul (mul_le_mul (hchoose j) (hZ (j+1) (by omega))
            (abs_nonneg _) hB.le) (hW (n-j) (by omega)) (abs_nonneg _) (by positivity)
        _ = L := by simp [L,mul_assoc]
    have hTX : |TX| ≤ L := hsum X R hX (fun j hj => (hprev j hj).1)
    have hTY : |TY| ≤ L := hsum Y S hY (fun j hj => (hprev j hj).2.1)
    have hTD : |TX-TY| ≤ 2*L*ρ := by
      dsimp [TX,TY]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1),
            |((n+1).choose (j+1):ℝ)*X (j+1)*R (n-j)-
              ((n+1).choose (j+1):ℝ)*Y (j+1)*S (n-j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (n+1), 2*B*C*A*ρ := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn := Finset.mem_range.mp hj
          have he : ((n+1).choose (j+1):ℝ)*X (j+1)*R (n-j)-
              ((n+1).choose (j+1):ℝ)*Y (j+1)*S (n-j) =
              ((n+1).choose (j+1):ℝ)*
                ((X (j+1)-Y (j+1))*R (n-j)+Y (j+1)*(R (n-j)-S (n-j))) := by ring
          rw [he,abs_mul]
          have hpiece : |(X (j+1)-Y (j+1))*R (n-j)+Y (j+1)*(R (n-j)-S (n-j))| ≤
              2*C*A*ρ := by
            calc
              _ ≤ |(X (j+1)-Y (j+1))*R (n-j)|+|Y (j+1)*(R (n-j)-S (n-j))| := abs_add_le _ _
              _ = |X (j+1)-Y (j+1)| * |R (n-j)| + |Y (j+1)| * |R (n-j)-S (n-j)| := by
                rw [abs_mul,abs_mul]
              _ ≤ (C*ρ)*A+C*(A*ρ) := by
                apply add_le_add
                · exact mul_le_mul (hd (j+1) (by omega)) (hprev (n-j) (by omega)).1
                    (abs_nonneg _) (by positivity)
                · exact mul_le_mul (hY (j+1) (by omega)) (hprev (n-j) (by omega)).2.2
                    (abs_nonneg _) hC0.le
              _ = _ := by ring
          calc
            _ ≤ B*(2*C*A*ρ) := mul_le_mul (hchoose j) hpiece (abs_nonneg _) hB.le
            _ = _ := by ring
        _ = _ := by simp [L,mul_assoc]; ring
    obtain ⟨hiX,hiY,hiD⟩ := p52gLr_reciprocal_difference (x := 1) (by norm_num) hX0 hY0
    norm_num only [div_one,one_pow] at hiX hiY hiD
    have hiD' : |(X 0)⁻¹-(Y 0)⁻¹| ≤ 16*C*ρ :=
      hiD.trans ((mul_le_mul_of_nonneg_left (hd 0 (by omega)) (by norm_num)).trans_eq (by ring))
    have htopX : |R (n+1)| ≤ K := by
      rw [hr n (by omega),abs_mul,abs_neg]
      change |(X 0)⁻¹| * |TX| ≤ K
      calc
        _ ≤ 4*L := mul_le_mul hiX hTX (abs_nonneg _) (by norm_num)
        _ ≤ K := by dsimp [K]; nlinarith
    have htopY : |S (n+1)| ≤ K := by
      rw [hs n (by omega),abs_mul,abs_neg]
      change |(Y 0)⁻¹| * |TY| ≤ K
      calc
        _ ≤ 4*L := mul_le_mul hiY hTY (abs_nonneg _) (by norm_num)
        _ ≤ K := by dsimp [K]; nlinarith
    refine ⟨htopX.trans (le_max_right _ _),htopY.trans (le_max_right _ _),?_⟩
    have htel : R (n+1)-S (n+1) =
        -(((X 0)⁻¹-(Y 0)⁻¹)*TX+(Y 0)⁻¹*(TX-TY)) := by
      rw [hr n (by omega),hs n (by omega)]
      dsimp [TX,TY]
      ring
    calc
      _ ≤ |((X 0)⁻¹-(Y 0)⁻¹)*TX|+|(Y 0)⁻¹*(TX-TY)| := by
        rw [htel,abs_neg]
        exact abs_add_le _ _
      _ = |(X 0)⁻¹-(Y 0)⁻¹| * |TX| + |(Y 0)⁻¹| * |TX-TY| := by rw [abs_mul,abs_mul]
      _ ≤ (16*C*ρ)*L+4*(2*L*ρ) := by
        exact add_le_add (mul_le_mul hiD' hTX (abs_nonneg _) (by positivity))
          (mul_le_mul hiY hTD (abs_nonneg _) (by norm_num))
      _ = K*ρ := by dsimp [K]; ring
      _ ≤ max A K*ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ

end CriticalCollapse.Ext244
