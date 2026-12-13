module

public import CriticalCollapse.Proofs.Phia285.Scale

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `R1F-T` (REGION-I-FOURTH L.252–261), helper.
Numerical Faà di Bruno bounds for `R1F-T`(d,e)
( L.259–260), with a common constant
chosen before the scales and derivative values. -/
theorem r1fT_rootScale (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ U V : ℝ, 0 < U → 0 < V → V ≤ U →
    ∀ v₁ v₂ v₃ z : ℝ,
      |v₁| ≤ C → |v₂| ≤ C * V ^ (-1 : ℝ) → |v₃| ≤ C * V ^ (-2 : ℝ) →
      |z| ≤ M * U ^ (-(1 / 2 : ℝ)) →
      |-(1 / 2) * v₁ * z ^ 3| ≤ B * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) ∧
      |-(1 / 2) * v₂ * z ^ 3 + (3 / 4) * v₁ ^ 2 * z ^ 5| ≤ B * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) ∧
      |-(1 / 2) * v₃ * z ^ 3 + (9 / 4) * v₁ * v₂ * z ^ 5 - (15 / 8) * v₁ ^ 3 * z ^ 7| ≤
        B * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) ∧
      |(1 / 2) * v₁ * z| ≤ B * U ^ (-(1 / 2 : ℝ)) ∧
      |(1 / 2) * v₂ * z - (1 / 4) * v₁ ^ 2 * z ^ 3| ≤ B * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) ∧
      |(1 / 2) * v₃ * z - (3 / 4) * v₁ * v₂ * z ^ 3 + (3 / 8) * v₁ ^ 3 * z ^ 5| ≤
        B * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
  let K₁ := (1 / 2) * (C * M ^ 3)
  let K₂ := (1 / 2) * (C * M ^ 3) + (3 / 4) * (C ^ 2 * M ^ 5)
  let K₃ := (1 / 2) * (C * M ^ 3) + (9 / 4) * (C ^ 2 * M ^ 5) + (15 / 8) * (C ^ 3 * M ^ 7)
  let K₄ := (1 / 2) * (C * M)
  let K₅ := (1 / 2) * (C * M) + (1 / 4) * (C ^ 2 * M ^ 3)
  let K₆ := (1 / 2) * (C * M) + (3 / 4) * (C ^ 2 * M ^ 3) + (3 / 8) * (C ^ 3 * M ^ 5)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have hK₄ : 0 ≤ K₄ := by dsimp [K₄]; positivity
  have hK₅ : 0 ≤ K₅ := by dsimp [K₅]; positivity
  have hK₆ : 0 ≤ K₆ := by dsimp [K₆]; positivity
  let B := 1 + M + K₁ + K₂ + K₃ + K₄ + K₅ + K₆
  have hB : 0 < B := by dsimp only [B]; positivity
  have hKB : ∀ x ∈ ({K₁, K₂, K₃, K₄, K₅, K₆} : Set ℝ), x ≤ B := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [B] <;> linarith only [hM, hK₁, hK₂, hK₃, hK₄, hK₅, hK₆]
  refine ⟨B, hB, ?_⟩
  intro U V hU hV hVU v₁ v₂ v₃ z hv₁ hv₂ hv₃ hz
  have h1 : |v₁| ≤ C * (U ^ (0 : ℝ) * V ^ (0 : ℝ)) := by simpa using hv₁
  have h2 : |v₂| ≤ C * (U ^ (0 : ℝ) * V ^ (-1 : ℝ)) := by simpa using hv₂
  have h3 : |v₃| ≤ C * (U ^ (0 : ℝ) * V ^ (-2 : ℝ)) := by simpa using hv₃
  have hz0 : |z| ≤ M * (U ^ (-(1 / 2 : ℝ)) * V ^ (0 : ℝ)) := by simpa using hz
  have h11 : |v₁ ^ 2| ≤ C ^ 2 * (U ^ (0 : ℝ) * V ^ (0 : ℝ)) := by
    simpa using scale_power hU hV hC h1 2
  have h111 : |v₁ ^ 3| ≤ C ^ 3 * (U ^ (0 : ℝ) * V ^ (0 : ℝ)) := by
    simpa using scale_power hU hV hC h1 3
  have h12 : |v₁ * v₂| ≤ C ^ 2 * (U ^ (0 : ℝ) * V ^ (-1 : ℝ)) := by
    simpa [pow_two] using scale_product hU hV hVU hC hC h1 h2 (A := 0) (B := -1) (by norm_num) (by norm_num)
  have hz1 : |z ^ 1| ≤ M ^ 1 * (U ^ (-(1 / 2 : ℝ)) * V ^ (0 : ℝ)) := by
    convert scale_power hU hV hM hz0 1 using 1; norm_num
  have hz3 : |z ^ 3| ≤ M ^ 3 * (U ^ (-(3 / 2 : ℝ)) * V ^ (0 : ℝ)) := by
    convert scale_power hU hV hM hz0 3 using 1; norm_num
  have hz5 : |z ^ 5| ≤ M ^ 5 * (U ^ (-(5 / 2 : ℝ)) * V ^ (0 : ℝ)) := by
    convert scale_power hU hV hM hz0 5 using 1; norm_num
  have hz7 : |z ^ 7| ≤ M ^ 7 * (U ^ (-(7 / 2 : ℝ)) * V ^ (0 : ℝ)) := by
    convert scale_power hU hV hM hz0 7 using 1; norm_num
  have ta : |(v₁) * z ^ 3| ≤ (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h1 hz3 (by norm_num) (by norm_num)
  have tb : |(v₂) * z ^ 3| ≤ (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h2 hz3 (by norm_num) (by norm_num)
  have td : |(v₁ ^ 2) * z ^ 5| ≤ (C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h11 hz5 (by norm_num) (by norm_num)
  have te : |(v₃) * z ^ 3| ≤ (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h3 hz3 (by norm_num) (by norm_num)
  have tf : |(v₁ * v₂) * z ^ 5| ≤ (C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h12 hz5 (by norm_num) (by norm_num)
  have tg : |(v₁ ^ 3) * z ^ 7| ≤ (C ^ 3 * M ^ 7) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h111 hz7 (by norm_num) (by norm_num)
  have tj : |(v₁) * z ^ 1| ≤ (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-0 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h1 hz1 (by norm_num) (by norm_num)
  have tk : |(v₂) * z ^ 1| ≤ (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h2 hz1 (by norm_num) (by norm_num)
  have tl : |(v₁ ^ 2) * z ^ 3| ≤ (C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h11 hz3 (by norm_num) (by norm_num)
  have tm : |(v₃) * z ^ 1| ≤ (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h3 hz1 (by norm_num) (by norm_num)
  have t_o : |(v₁ * v₂) * z ^ 3| ≤ (C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h12 hz3 (by norm_num) (by norm_num)
  have tp : |(v₁ ^ 3) * z ^ 5| ≤ (C ^ 3 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
    exact scale_product hU hV hVU (by positivity) (by positivity) h111 hz5 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hraw : |-(1 / 2) * v₁ * z ^ 3| ≤ K₁ * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
      have sa : |(-(1 / 2) * ((v₁) * z ^ 3))| ≤ (1 / 2) * (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
        calc
          _ = (1 / 2) * |(v₁) * z ^ 3| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 2) * ((C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ))) :=
            mul_le_mul_of_nonneg_left ta (by norm_num)
          _ = _ := by ring
      have heq : -(1 / 2) * v₁ * z ^ 3 = (-(1 / 2) * ((v₁) * z ^ 3)) := by ring
      rw [heq]
      exact sa
    have hh := hraw.trans (mul_le_mul_of_nonneg_right (hKB K₁ (by simp)) (by positivity))
    simpa only [pow_one, neg_zero, Real.rpow_zero, mul_one] using hh
  · have hraw : |-(1 / 2) * v₂ * z ^ 3 + (3 / 4) * v₁ ^ 2 * z ^ 5| ≤ K₂ * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
      have sb : |(-(1 / 2) * ((v₂) * z ^ 3))| ≤ (1 / 2) * (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
        calc
          _ = (1 / 2) * |(v₂) * z ^ 3| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 2) * ((C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left tb (by norm_num)
          _ = _ := by ring
      have sd : |((3 / 4) * ((v₁ ^ 2) * z ^ 5))| ≤ (3 / 4) * (C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
        calc
          _ = (3 / 4) * |(v₁ ^ 2) * z ^ 5| := by rw [abs_mul]; norm_num
          _ ≤ (3 / 4) * ((C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left td (by norm_num)
          _ = _ := by ring
      have heq : -(1 / 2) * v₂ * z ^ 3 + (3 / 4) * v₁ ^ 2 * z ^ 5 = (-(1 / 2) * ((v₂) * z ^ 3)) + ((3 / 4) * ((v₁ ^ 2) * z ^ 5)) := by ring
      rw [heq]
      calc
        _ ≤ |(-(1 / 2) * ((v₂) * z ^ 3))| + |((3 / 4) * ((v₁ ^ 2) * z ^ 5))| := abs_add_le _ _
        _ ≤ (1 / 2) * (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) + (3 / 4) * (C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := add_le_add sb sd
        _ = _ := by dsimp only [K₂]; ring
    have hh := hraw.trans (mul_le_mul_of_nonneg_right (hKB K₂ (by simp)) (by positivity))
    simpa only [pow_one, neg_zero, Real.rpow_zero, mul_one] using hh
  · have hraw : |-(1 / 2) * v₃ * z ^ 3 + (9 / 4) * v₁ * v₂ * z ^ 5 - (15 / 8) * v₁ ^ 3 * z ^ 7| ≤ K₃ * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
      have se : |(-(1 / 2) * ((v₃) * z ^ 3))| ≤ (1 / 2) * (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
        calc
          _ = (1 / 2) * |(v₃) * z ^ 3| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 2) * ((C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ))) :=
            mul_le_mul_of_nonneg_left te (by norm_num)
          _ = _ := by ring
      have sf : |((9 / 4) * ((v₁ * v₂) * z ^ 5))| ≤ (9 / 4) * (C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
        calc
          _ = (9 / 4) * |(v₁ * v₂) * z ^ 5| := by rw [abs_mul]; norm_num
          _ ≤ (9 / 4) * ((C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ))) :=
            mul_le_mul_of_nonneg_left tf (by norm_num)
          _ = _ := by ring
      have sg : |(-(15 / 8) * ((v₁ ^ 3) * z ^ 7))| ≤ (15 / 8) * (C ^ 3 * M ^ 7) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := by
        calc
          _ = (15 / 8) * |(v₁ ^ 3) * z ^ 7| := by rw [abs_mul]; norm_num
          _ ≤ (15 / 8) * ((C ^ 3 * M ^ 7) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ))) :=
            mul_le_mul_of_nonneg_left tg (by norm_num)
          _ = _ := by ring
      have heq : -(1 / 2) * v₃ * z ^ 3 + (9 / 4) * v₁ * v₂ * z ^ 5 - (15 / 8) * v₁ ^ 3 * z ^ 7 = (-(1 / 2) * ((v₃) * z ^ 3)) + ((9 / 4) * ((v₁ * v₂) * z ^ 5)) + (-(15 / 8) * ((v₁ ^ 3) * z ^ 7)) := by ring
      rw [heq]
      calc
        _ ≤ |(-(1 / 2) * ((v₃) * z ^ 3))| + |((9 / 4) * ((v₁ * v₂) * z ^ 5))| + |(-(15 / 8) * ((v₁ ^ 3) * z ^ 7))| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (1 / 2) * (C * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) + (9 / 4) * (C ^ 2 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) + (15 / 8) * (C ^ 3 * M ^ 7) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-3 : ℝ)) := add_le_add (add_le_add se sf) sg
        _ = _ := by dsimp only [K₃]; ring
    have hh := hraw.trans (mul_le_mul_of_nonneg_right (hKB K₃ (by simp)) (by positivity))
    simpa only [pow_one, neg_zero, Real.rpow_zero, mul_one] using hh
  · have hraw : |(1 / 2) * v₁ * z| ≤ K₄ * (U ^ (-(1 / 2 : ℝ)) * V ^ (-0 : ℝ)) := by
      have sj : |((1 / 2) * ((v₁) * z ^ 1))| ≤ (1 / 2) * (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-0 : ℝ)) := by
        calc
          _ = (1 / 2) * |(v₁) * z ^ 1| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 2) * ((C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-0 : ℝ))) :=
            mul_le_mul_of_nonneg_left tj (by norm_num)
          _ = _ := by ring
      have heq : (1 / 2) * v₁ * z = ((1 / 2) * ((v₁) * z ^ 1)) := by ring
      rw [heq]
      convert sj using 1
      dsimp only [K₄]
      ring
    have hh := hraw.trans (mul_le_mul_of_nonneg_right (hKB K₄ (by simp)) (by positivity))
    simpa only [pow_one, neg_zero, Real.rpow_zero, mul_one] using hh
  · have hraw : |(1 / 2) * v₂ * z - (1 / 4) * v₁ ^ 2 * z ^ 3| ≤ K₅ * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
      have sk : |((1 / 2) * ((v₂) * z ^ 1))| ≤ (1 / 2) * (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
        calc
          _ = (1 / 2) * |(v₂) * z ^ 1| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 2) * ((C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ))) :=
            mul_le_mul_of_nonneg_left tk (by norm_num)
          _ = _ := by ring
      have sl : |(-(1 / 4) * ((v₁ ^ 2) * z ^ 3))| ≤ (1 / 4) * (C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := by
        calc
          _ = (1 / 4) * |(v₁ ^ 2) * z ^ 3| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 4) * ((C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ))) :=
            mul_le_mul_of_nonneg_left tl (by norm_num)
          _ = _ := by ring
      have heq : (1 / 2) * v₂ * z - (1 / 4) * v₁ ^ 2 * z ^ 3 = ((1 / 2) * ((v₂) * z ^ 1)) + (-(1 / 4) * ((v₁ ^ 2) * z ^ 3)) := by ring
      rw [heq]
      calc
        _ ≤ |((1 / 2) * ((v₂) * z ^ 1))| + |(-(1 / 4) * ((v₁ ^ 2) * z ^ 3))| := abs_add_le _ _
        _ ≤ (1 / 2) * (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) + (1 / 4) * (C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-1 : ℝ)) := add_le_add sk sl
        _ = _ := by dsimp only [K₅]; ring
    have hh := hraw.trans (mul_le_mul_of_nonneg_right (hKB K₅ (by simp)) (by positivity))
    simpa only [pow_one, neg_zero, Real.rpow_zero, mul_one] using hh
  · have hraw : |(1 / 2) * v₃ * z - (3 / 4) * v₁ * v₂ * z ^ 3 + (3 / 8) * v₁ ^ 3 * z ^ 5| ≤ K₆ * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
      have sm : |((1 / 2) * ((v₃) * z ^ 1))| ≤ (1 / 2) * (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
        calc
          _ = (1 / 2) * |(v₃) * z ^ 1| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 2) * ((C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left tm (by norm_num)
          _ = _ := by ring
      have so : |(-(3 / 4) * ((v₁ * v₂) * z ^ 3))| ≤ (3 / 4) * (C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
        calc
          _ = (3 / 4) * |(v₁ * v₂) * z ^ 3| := by rw [abs_mul]; norm_num
          _ ≤ (3 / 4) * ((C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left t_o (by norm_num)
          _ = _ := by ring
      have sp : |((3 / 8) * ((v₁ ^ 3) * z ^ 5))| ≤ (3 / 8) * (C ^ 3 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := by
        calc
          _ = (3 / 8) * |(v₁ ^ 3) * z ^ 5| := by rw [abs_mul]; norm_num
          _ ≤ (3 / 8) * ((C ^ 3 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left tp (by norm_num)
          _ = _ := by ring
      have heq : (1 / 2) * v₃ * z - (3 / 4) * v₁ * v₂ * z ^ 3 + (3 / 8) * v₁ ^ 3 * z ^ 5 = ((1 / 2) * ((v₃) * z ^ 1)) + (-(3 / 4) * ((v₁ * v₂) * z ^ 3)) + ((3 / 8) * ((v₁ ^ 3) * z ^ 5)) := by ring
      rw [heq]
      calc
        _ ≤ |((1 / 2) * ((v₃) * z ^ 1))| + |(-(3 / 4) * ((v₁ * v₂) * z ^ 3))| + |((3 / 8) * ((v₁ ^ 3) * z ^ 5))| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (1 / 2) * (C * M ^ 1) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) + (3 / 4) * (C ^ 2 * M ^ 3) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) + (3 / 8) * (C ^ 3 * M ^ 5) * (U ^ (-(1 / 2 : ℝ)) * V ^ (-2 : ℝ)) := add_le_add (add_le_add sm so) sp
        _ = _ := by dsimp only [K₆]; ring
    have hh := hraw.trans (mul_le_mul_of_nonneg_right (hKB K₆ (by simp)) (by positivity))
    simpa only [pow_one, neg_zero, Real.rpow_zero, mul_one] using hh

end CriticalCollapse.Phia285
