module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.MiscBGB.SourceGammaWeight
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (BG-CEPS §7.2–7.3): bound the second Bondi quotient
in Region II from the first and second null derivative estimates. The
scale comparison is made before expanding the radius correction. -/
theorem o2D2_thetaQuotientBound {s y X Y A B R d f f₂ d₂ L H M : ℝ}
    (hs : 0 < s) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hL : 0 < L) (hH : 0 < H) (hM : 0 < M)
    (hscale : X = s * B) (hyB : y * B ≤ 1) (hyR : y * R ≤ M)
    (hsmall : Y < X → B * Y ≤ A * X) (hlarge : X ≤ Y → B ≤ A)
    (hd : L * (X + Y) ≤ d)
    (hf : |f| ≤ H * (A + B))
    (hf₂ : |f₂| ≤ H * (A / y + B ^ 2))
    (hd₂ : |d₂| ≤ H * (X * B + X * R + Y / y)) :
    |f₂ / d ^ 2 - f * d₂ / d ^ 3| ≤
      (H / L ^ 2 + H ^ 2 / L ^ 3 * (5 + 2 * M)) *
        (s⁻¹ ^ 2 + (A / y) / max X Y ^ 2 +
          (if Y < X then (A + B) * R / X ^ 2 else 0)) := by
  have hZ : 0 < X + Y := add_pos hX hY
  have hmax : 0 < max X Y := hX.trans_le (le_max_left _ _)
  have hd0 : 0 < d := (mul_pos hL hZ).trans_le hd
  let T := s⁻¹ ^ 2 + (A / y) / max X Y ^ 2 +
    (if Y < X then (A + B) * R / X ^ 2 else 0)
  have hpiece : 0 ≤ (if Y < X then (A + B) * R / X ^ 2 else 0) := by
    split_ifs <;> positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hbase : B ^ 2 / (X + Y) ^ 2 ≤ s⁻¹ ^ 2 := by
    have hb0 : 0 < B := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hs.le h
      linarith
    calc
      _ ≤ B ^ 2 / X ^ 2 := by gcongr <;> linarith
      _ = _ := by rw [hscale]; field_simp <;> ring
  have hmaxZ : max X Y ≤ X + Y := max_le (by linarith) (by linarith)
  have hout : (A / y) / (X + Y) ^ 2 ≤ (A / y) / max X Y ^ 2 := by gcongr
  have hfirst : (A / y + B ^ 2) / (X + Y) ^ 2 ≤ T := by
    rw [add_div]
    dsimp only [T]
    linarith
  have hYcross : B * Y ≤ A * (X + Y) := by
    by_cases h : Y < X
    · exact (hsmall h).trans (by gcongr; linarith)
    · exact (mul_le_mul_of_nonneg_right (hlarge (le_of_not_gt h)) hY.le).trans
        (by gcongr; linarith)
  have hABy : A * B ≤ A / y := by
    apply (le_div_iff₀ hy).2
    calc
      A * B * y = A * (y * B) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hyB hA
      _ = A := mul_one A
  have hGB : (A + B) * (X * B) / (X + Y) ^ 3 ≤ T := by
    calc
      _ ≤ (A * B + B ^ 2) / (X + Y) ^ 2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        rw [show (X + Y) ^ 3 = (X + Y) ^ 2 * (X + Y) by ring]
        have h := mul_le_mul_of_nonneg_left (show X ≤ X + Y by linarith)
          (show 0 ≤ (A * B + B ^ 2) * (X + Y) ^ 2 by positivity)
        convert h using 1 <;> ring
      _ ≤ (A / y + B ^ 2) / (X + Y) ^ 2 :=
        div_le_div_of_nonneg_right (add_le_add_left hABy _) (by positivity)
      _ ≤ T := hfirst
  have hGY : (A + B) * (Y / y) / (X + Y) ^ 3 ≤ 2 * T := by
    have hAY : A * Y ≤ A * (X + Y) := by gcongr; linarith
    have hnum : (A + B) * (Y / y) ≤ 2 * (A / y) * (X + Y) := by
      have h := div_le_div_of_nonneg_right (add_le_add hAY hYcross) hy.le
      convert h using 1 <;> ring
    calc
      _ ≤ (2 * (A / y) * (X + Y)) / (X + Y) ^ 3 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ((A / y) / (X + Y) ^ 2) := by field_simp
      _ ≤ 2 * T := by dsimp only [T]; linarith [sq_nonneg s⁻¹]
  have hGR : (A + B) * (X * R) / (X + Y) ^ 3 ≤ (1 + 2 * M) * T := by
    by_cases h : Y < X
    · have hU : (A + B) * (X * R) / (X + Y) ^ 3 ≤ (A + B) * R / X ^ 2 := by
        calc
          _ ≤ (A + B) * (X * R) / X ^ 3 := by gcongr <;> linarith
          _ = _ := by field_simp
      have hUT : (A + B) * R / X ^ 2 ≤ T := by
        dsimp only [T]; rw [ite_eq_left h]
        exact le_add_of_nonneg_left (by positivity)
      exact hU.trans (hUT.trans (by nlinarith [mul_nonneg hM.le hT]))
    · have hBR : A + B ≤ 2 * A := by linarith [hlarge (le_of_not_gt h)]
      have hAR : A * R ≤ M * (A / y) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hy).2
        calc
          A * R * y = A * (y * R) := by ring
          _ ≤ A * M := mul_le_mul_of_nonneg_left hyR hA
          _ = M * A := mul_comm _ _
      calc
        _ ≤ (2 * (A * R) * (X + Y)) / (X + Y) ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hXR : X * R ≤ (X + Y) * R :=
            mul_le_mul_of_nonneg_right (by linarith only [hY]) hR
          calc
            (A + B) * (X * R) ≤ (2 * A) * ((X + Y) * R) :=
              mul_le_mul hBR hXR (by positivity) (by positivity)
            _ = _ := by ring
        _ = 2 * (A * R / (X + Y) ^ 2) := by field_simp
        _ ≤ 2 * (M * (A / y) / (X + Y) ^ 2) := by gcongr
        _ ≤ (1 + 2 * M) * T := by
          have hh : (A / y) / (X + Y) ^ 2 ≤ T :=
            hout.trans (by dsimp only [T]; linarith only [hpiece, sq_nonneg s⁻¹])
          have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * M by positivity)
          calc
            _ = (2 * M) * ((A / y) / (X + Y) ^ 2) := by ring
            _ ≤ (2 * M) * T := hm
            _ ≤ _ := by linarith only [hT]
  have hsecond : (A + B) * (X * B + X * R + Y / y) / (X + Y) ^ 3 ≤ (5 + 2 * M) * T := by
    rw [mul_add, mul_add, add_div, add_div]
    linarith only [hGB, hGY, hGR, hT]
  have hden₂ : 0 < (L * (X + Y)) ^ 2 := by positivity
  have hden₃ : 0 < (L * (X + Y)) ^ 3 := by positivity
  have hterm₁ : |f₂ / d ^ 2| ≤ H / L ^ 2 * T := by
    rw [abs_div, abs_of_nonneg (sq_nonneg d)]
    calc
      _ ≤ (H * (A / y + B ^ 2)) / (L * (X + Y)) ^ 2 := by gcongr
      _ = H / L ^ 2 * ((A / y + B ^ 2) / (X + Y) ^ 2) := by rw [mul_pow]; field_simp
      _ ≤ _ := by gcongr
  have hterm₂ : |f * d₂ / d ^ 3| ≤ H ^ 2 / L ^ 3 * ((5 + 2 * M) * T) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ d ^ 3)]
    calc
      _ ≤ (H * (A + B) * (H * (X * B + X * R + Y / y))) /
          (L * (X + Y)) ^ 3 := by gcongr
      _ = H ^ 2 / L ^ 3 * ((A + B) * (X * B + X * R + Y / y) / (X + Y) ^ 3) := by rw [mul_pow]; field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ |f₂ / d ^ 2| + |f * d₂ / d ^ 3| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ _ := (add_le_add hterm₁ hterm₂).trans_eq (by ring)

/-- Graph node O2-D2 (BG-CEPS §7.2–7.3): the within-domain
second Bondi derivative is the quotient of null derivatives. -/
theorem o2D2_thetaQuotientIdentity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hd : partialV D r p ≠ 0) :
    bondiRadial D r (bondiRadial D r φ) p =
      partialV D (partialV D φ) p / partialV D r p ^ 2 -
        partialV D φ p * partialV D (partialV D r) p / partialV D r p ^ 3 := by
  unfold bondiRadial
  rw [Cont180.partialV_div' (hSol.2.1 p hp) hd (Cont180.dn_dφv hSol hp) (Cont180.dn_dA hSol hp)]
  field_simp
  <;> ring

/-- Graph node O2-D2 (BG-CEPS §7.2–7.3): the physical Region II
scales give the product comparisons for the null derivative quotient. -/
theorem o2D2_thetaRegionIIScales {N q s y a k : ℝ}
    (hN : 4 ≤ N) (hq : 7 / 8 ≤ q) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hk : 0 < k)
    (ha : k * y ^ (2 * N / (q + 2)) ≤ a) :
    let X := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    let A := s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)
    let B := s ^ (q + 1)
    let R := a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)
    X = s * B ∧ y * B ≤ 1 ∧ y * R ≤ k ^ (-(1 / 2 : ℝ)) ∧
      (Y < X → B * Y ≤ A * X) ∧ (X ≤ Y → B ≤ A) := by
  intro X Y A B R
  have hyN : y ^ N = y ^ (N - 1) * y := by
    calc
      _ = y ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hy, Real.rpow_one]
  have hXeq : X = s * B := by
    calc
      _ = s ^ (1 + (q + 1)) := by dsimp only [X]; congr 1; ring
      _ = _ := by rw [Real.rpow_add hs, Real.rpow_one]
  have hhalf : s ^ (-(1 / 2 : ℝ)) * s = s ^ (1 / 2 : ℝ) := by
    rw [show s ^ (1 / 2 : ℝ) = s ^ (-(1 / 2 : ℝ) + 1) by congr 1 <;> norm_num,
      Real.rpow_add hs, Real.rpow_one]
  refine ⟨hXeq, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul hy1 (Real.rpow_le_one hs.le hs1 (by linarith)) (by positivity)
      (by norm_num : 0 ≤ (1 : ℝ))).trans_eq (one_mul 1)
  · have hRpow := Real.rpow_le_rpow_of_nonpos
      (mul_pos hk (Real.rpow_pos_of_pos hy _)) ha (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hpow : (k * y ^ (2 * N / (q + 2))) ^ (-(1 / 2 : ℝ)) * y ^ N =
        k ^ (-(1 / 2 : ℝ)) * y ^ (N - N / (q + 2)) := by
      rw [Real.mul_rpow hk.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le, mul_assoc,
        ← Real.rpow_add hy]
      congr 2
      ring
    have hnq : 0 ≤ N - N / (q + 2) := by
      have hNq := mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ q + 1 by linarith)
      have h : N / (q + 2) ≤ N := (div_le_iff₀ (show 0 < q + 2 by linarith)).2
        (by linarith only [hNq])
      exact sub_nonneg.mpr h
    change y * (a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) ≤ _
    calc
      _ = a ^ (-(1 / 2 : ℝ)) * y ^ N := by rw [hyN]; ring
      _ ≤ (k * y ^ (2 * N / (q + 2))) ^ (-(1 / 2 : ℝ)) * y ^ N :=
        mul_le_mul_of_nonneg_right hRpow (by positivity)
      _ = _ := hpow
      _ ≤ k ^ (-(1 / 2 : ℝ)) := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hy.le hy1 hnq)
  · intro hYX
    have hy₂ : y ^ (2 * N) ≤ s := calc
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
      _ ≤ X := hYX.le
      _ ≤ s := by
        rw [hXeq]
        exact mul_le_of_le_one_right hs.le (Real.rpow_le_one hs.le hs1 (by linarith))
    have hyhalf := Real.rpow_le_rpow (Real.rpow_nonneg hy.le _) hy₂
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [← Real.rpow_mul hy.le, show 2 * N * (1 / 2) = N by ring] at hyhalf
    have hYeq : Y = y ^ (N - 1) * y ^ N := by
      dsimp only [Y]; rw [← Real.rpow_add hy]; congr 1; ring
    rw [hYeq, hXeq]
    dsimp only [A]
    calc
      _ = (B * y ^ (N - 1)) * y ^ N := by ring
      _ ≤ (B * y ^ (N - 1)) * s ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by rw [← hhalf]; ring
  · intro hXY
    have hroot := Real.rpow_le_rpow (show 0 ≤ X by positivity) hXY
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    dsimp only [X, Y] at hroot
    rw [← Real.rpow_mul hs.le, ← Real.rpow_mul hy.le] at hroot
    have h := calc
      s ^ (q + 3 / 2) ≤ s ^ ((q + 2) * (1 / 2)) :=
        Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
      _ ≤ y ^ ((2 * N - 1) * (1 / 2)) := hroot
      _ ≤ y ^ (N - 1) := Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
    change s ^ (q + 1) ≤ s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)
    calc
      _ = s ^ (-(1 / 2 : ℝ)) * s ^ (q + 3 / 2) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Graph node O2-D2 (BG-CEPS §7.2–7.3): pointwise BTheta-prime
from the Region II null derivative bounds. Here a is the magnitude
of the background Region I/II seam time on the fixed characteristic. -/
theorem o2D2_thetaRegionIIEnvelope {N q k L H : ℝ}
    (hN : 4 ≤ N) (hq : 7 / 8 ≤ q) (hk : 0 < k) (hL : 0 < L) (hH : 0 < H) :
    ∃ C > 0, ∀ s y a d f f₂ d₂ : ℝ,
      0 < s → s ≤ 1 → 0 < y → y ≤ 1 → k * y ^ (2 * N / (q + 2)) ≤ a →
      let X := s ^ (q + 2)
      let Y := y ^ (2 * N - 1)
      L * (X + Y) ≤ d →
      |f| ≤ H * (s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) + s ^ (q + 1)) →
      |f₂| ≤ H * (s ^ (-(1 / 2 : ℝ)) * y ^ (N - 2) + s ^ (2 * q + 2)) →
      |d₂| ≤ H * (s ^ (2 * q + 3) +
        X * (y ^ (N - 1) * a ^ (-(1 / 2 : ℝ))) + y ^ (2 * N - 2)) →
      |f₂ / d ^ 2 - f * d₂ / d ^ 3| ≤ C *
        (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / X) ^ 2) +
          (if Y < X then X⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
            (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0)) := by
  let M := k ^ (-(1 / 2 : ℝ))
  have hM : 0 < M := Real.rpow_pos_of_pos hk _
  refine ⟨H / L ^ 2 + H ^ 2 / L ^ 3 * (5 + 2 * M), by positivity, ?_⟩
  intro s y a d f f₂ d₂ hs hs1 hy hy1 ha X Y hd hf hf₂ hd₂
  let A := s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)
  let B := s ^ (q + 1)
  let R := a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)
  have ha0 : 0 < a := (mul_pos hk (Real.rpow_pos_of_pos hy _)).trans_le ha
  have hX : 0 < X := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  obtain ⟨hscale, hyB, hyR, hsmall, hlarge⟩ :=
    o2D2_thetaRegionIIScales hN hq hs hs1 hy hy1 hk ha
  have hAdiv : A / y = s ^ (-(1 / 2 : ℝ)) * y ^ (N - 2) := by
    dsimp only [A]
    have h : y ^ (N - 1) / y = y ^ (N - 2) := by
      calc
        _ = y ^ (N - 1) / y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hy]; congr 1; ring
    rw [mul_div_assoc, h]
  have hBsq : B ^ 2 = s ^ (2 * q + 2) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, Nat.cast_ofNat]
    congr 1
    ring
  have hXB : X * B = s ^ (2 * q + 3) := by
    dsimp only [X, B]; rw [← Real.rpow_add hs]; congr 1; ring
  have hYdiv : Y / y = y ^ (2 * N - 2) := by
    dsimp only [Y]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hy]
    congr 1
    ring
  have hradius : |d₂| ≤ H * (X * B + X * R + Y / y) := by
    rw [hXB, hYdiv]
    simpa only [R, mul_comm (a ^ (-(1 / 2 : ℝ)))] using hd₂
  have he := o2D2_thetaQuotientBound hs hy hX hY
    (show 0 ≤ A by dsimp [A]; positivity) (show 0 ≤ B by dsimp [B]; positivity)
    (show 0 ≤ R by dsimp [R]; positivity) hL hH hM hscale hyB hyR hsmall hlarge
    hd hf (by rwa [hAdiv, hBsq]) hradius
  have hs₂ : s⁻¹ ^ 2 = s ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hBY : (A / y) / Y ^ 2 = s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) := by
    rw [hAdiv]
    dsimp only [Y]
    rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      ← Real.rpow_sub hy, Nat.cast_ofNat]
    congr 2
    ring
  have hmax : (A / y) / max X Y ^ 2 = (A / y) / Y ^ 2 * min 1 ((Y / X) ^ 2) := by
    by_cases h : X ≤ Y
    · have hd : 1 ≤ Y / X := (le_div_iff₀ hX).2 (by simpa using h)
      have hh : 1 ≤ (Y / X) ^ 2 := by nlinarith only [hd, sq_nonneg (Y / X - 1)]
      rw [max_eq_right h, min_eq_left hh, mul_one]
    · have h' : Y ≤ X := (le_of_not_ge h)
      have hd : Y / X ≤ 1 := (div_le_iff₀ hX).2 (by simpa using h')
      have hh : (Y / X) ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ Y / X) hd 2
      rw [max_eq_left h', min_eq_right hh]
      field_simp
  have hind : (if Y < X then (A + B) * R / X ^ 2 else 0) =
      (if Y < X then X⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0) := by
    by_cases h : Y < X
    · simp only [h, if_true, A, B, R, div_eq_mul_inv, inv_pow]
      ring
    · simp only [h, if_false]
  rw [hs₂, hmax, hBY, hind] at he
  exact he

open Set MiscBGB Elem Riid288

/-- Graph node O2-D2 (BG-CEPS §7.2–7.3): the pointwise corrected
BTheta bound for the selected background in the physical Region II chart.
The actual common-domain Bondi derivative agrees with its restriction. -/
theorem o2D2_thetaBackgroundRegionII {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∀ uIn ∈ Ico (-(min 1 (bgSourceCutoff hn hΛ))) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let P := B0.toUV n '' B0.regionII n Λ uIn
      let q := b0c n ^ 2
      let r := bgCommonRadius hn hΛ uIn
      let φ := bgCommonScalar hn hΛ uIn
      ∀ p ∈ P,
        let s := |p.1|
        let y := |p.2|
        let X := s ^ (q + 2)
        let Y := y ^ (2 * (n : ℝ) - 1)
        let a := |uCurve (b0c n) Λ (-y ^ (2 * n))|
        |bondiRadial D r (bondiRadial D r φ) p| ≤ C *
          (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * (n : ℝ)) * min 1 ((Y / X) ^ 2) +
            (if Y < X then X⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1) *
              (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1)) else 0)) := by
  let q := b0c n ^ 2
  let C₀ := bgSourceCoefficient hn hΛ
  have hC₀ : 0 < C₀ := bgSourceCoefficient_pos hn hΛ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 7 / 8 ≤ q := by
    dsimp only [q]
    rw [b0c_sq_eq n hn]
    apply (le_div_iff₀ (show 0 < 2 * (n : ℝ) by linarith)).2
    linarith
  have hq0 : 0 < q := by linarith
  let k := (curveK (b0c n) Λ) ^ (-(1 / (q + 2)))
  have hk : 0 < k := Real.rpow_pos_of_pos (curveK_pos _ hΛ) _
  let H := C₀ + Real.sqrt C₀ * C₀
  have hH : 0 < H := by dsimp only [H]; positivity
  have hC₀H : C₀ ≤ H := le_add_of_nonneg_right (by positivity)
  have hrootC₀H : Real.sqrt C₀ * C₀ ≤ H := le_add_of_nonneg_left hC₀.le
  obtain ⟨C, hC, HΘ⟩ := o2D2_thetaRegionIIEnvelope hnR hq hk (inv_pos.mpr hC₀) hH
  refine ⟨C, hC, ?_⟩
  intro uIn huCut D P q' r φ p hp s y X Y a
  have hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huCut.1, min_le_right 1 (bgSourceCutoff hn hΛ)], huCut.2⟩
  obtain ⟨z, hz, rfl⟩ := hp
  have hp : B0.toUV n z ∈ P := ⟨z, hz, rfl⟩
  have hzD := bgSource_regionII_subset hn hΛ uIn hu hz
  have hs : 0 < |z.1| := abs_pos.mpr hz.2.1.ne
  have hs1 : |z.1| ≤ 1 := by
    rw [abs_of_neg hz.2.1]
    linarith only [hz.1, huCut.1, min_le_left 1 (bgSourceCutoff hn hΛ)]
  have hy : 0 < |(B0.toUV n z).2| := abs_pos.mpr (B0.b0Vchart_neg hz.2.2.2).ne
  have hy1 : |(B0.toUV n z).2| ≤ 1 := by
    have hv1 : |z.2| ≤ 1 := by
      rw [abs_of_neg hz.2.2.2]
      linarith only [hs1, abs_of_neg hz.2.1, hzD.2.1]
    change |- (|z.2| ^ (1 / (2 * (n : ℝ))))| ≤ 1
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) hv1 (by positivity)
  let p := B0.toUV n z
  let rP := bgSourceOutgoingRadius hn hΛ uIn
  let φP := bgSourceOutgoingScalar hn hΛ uIn
  have hSP := (bgSource_spec hn hΛ uIn hu).2.1.2.1 2 le_rfl
  have hSD := bgSource_common_chart_solution hn hΛ uIn hu 2 le_rfl
  have hPD : P ⊆ D := Set.image_mono (bgSource_regionII_subset hn hΛ uIn hu)
  have hfield := bgCommon_regionII_partials hn hΛ uIn hu
  have hrr := (bgSource_spec hn hΛ uIn hu).2.1.2.2.2.2.2.1 p hp
  obtain ⟨hr, _, hd, _, _, _, _, _, _, _, _, _, hf, _, _, hd₂, hf₂, _⟩ := hrr
  have hyPow : (y ^ (2 * n)) ^ (1 / (q + 2)) = y ^ (2 * (n : ℝ) / (q + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg p.2), Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  have ha : k * y ^ (2 * (n : ℝ) / (q + 2)) = a := by
    dsimp only [a]
    rw [uCurve_eq hq0 hΛ, abs_neg, abs_of_nonneg (by positivity), abs_neg,
      abs_of_nonneg (by positivity)]
    exact congrArg (k * ·) hyPow.symm
  have hd0 : 0 < partialV P rP p :=
    (mul_pos (inv_pos.mpr hC₀) (by positivity : 0 < X + Y)).trans_le hd
  have hradEq : EqOn (bondiRadial D r φ) (bondiRadial P rP φP) P :=
    fun z hz => by
      unfold bondiRadial
      rw [(hfield z hz).2.1, (hfield z hz).2.2.2]
  have hrad₂ :
      bondiRadial D r (bondiRadial D r φ) p =
        bondiRadial P rP (bondiRadial P rP φP) p := by
    have hderiv : partialV D r p = partialV P rP p := (hfield p hp).2.1
    have hdiff : DifferentiableWithinAt ℝ (bondiRadial D r φ) D p :=
      Cont180.dwa_div (Cont180.dn_dφv hSD (hPD hp)) (Cont180.dn_dA hSD (hPD hp))
        (by rw [hderiv]; exact hd0.ne')
    change partialV D (bondiRadial D r φ) p / partialV D r p = _
    rw [← Model2.partialV_subset hPD hSP.2.1 hp hdiff, Calc.partialV_congr hradEq hp,
      hderiv]
    rfl
  rw [hrad₂, o2D2_thetaQuotientIdentity hSP hp hd0.ne']
  apply HΘ s y a _ _ _ _ hs hs1 hy hy1 ha.le hd
  · have hf' : |partialV P φP p| ≤
        C₀ * (y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ)) + s ^ (q + 1)) := hf
    rw [mul_comm (y ^ ((n : ℝ) - 1))] at hf'
    exact hf'.trans (mul_le_mul_of_nonneg_right hC₀H (by positivity))
  · have hr' : s / C₀ ≤ rP p := by
      rw [div_eq_mul_inv, mul_comm]
      exact hr
    have hsr : s ≤ C₀ * rP p :=
      ((div_le_iff₀ hC₀).1 hr').trans_eq (mul_comm _ _)
    have hroot := Real.sqrt_le_sqrt hsr
    rw [Real.sqrt_mul hC₀.le] at hroot
    let f₂ := partialV P (partialV P φP) p
    have hweighted : Real.sqrt s * |f₂| ≤ (Real.sqrt C₀ * C₀) *
        (y ^ ((n : ℝ) - 2) + s ^ (2 * q + 5 / 2)) := by
      calc
        _ ≤ Real.sqrt C₀ * (Real.sqrt (rP p) * |f₂|) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hroot (abs_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          simpa only [f₂, rP, φP, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hf₂
    have h : |f₂| ≤ ((Real.sqrt C₀ * C₀) *
        (y ^ ((n : ℝ) - 2) + s ^ (2 * q + 5 / 2))) / Real.sqrt s :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hs)).2 (by rwa [mul_comm |f₂|])
    have hpow : (y ^ ((n : ℝ) - 2) + s ^ (2 * q + 5 / 2)) / Real.sqrt s =
        s ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 2) + s ^ (2 * q + 2) := by
      have hs' : 0 < s := hs
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hs'.le, add_mul,
        mul_comm (y ^ ((n : ℝ) - 2)), ← Real.rpow_add hs',
        show 2 * q + 5 / 2 + -(1 / 2) = 2 * q + 2 by ring]
    calc
      |f₂| ≤ (Real.sqrt C₀ * C₀) *
          ((y ^ ((n : ℝ) - 2) + s ^ (2 * q + 5 / 2)) / Real.sqrt s) := by
        rw [← mul_div_assoc]
        exact h
      _ ≤ _ := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hrootC₀H (by positivity)
  · exact (by simpa only [rP, X, mul_assoc] using hd₂ :
      |partialV P (partialV P rP) p| ≤ C₀ *
        (s ^ (2 * q + 3) + X * (y ^ ((n : ℝ) - 1) * a ^ (-(1 / 2 : ℝ))) +
          y ^ (2 * (n : ℝ) - 2))).trans
        (mul_le_mul_of_nonneg_right hC₀H (by positivity))

end CriticalCollapse.O2Chain
