module

public import CriticalCollapse.Proofs.Gt18Fix.RadiusTime
public import CriticalCollapse.Proofs.Gt18Fix.ComponentBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
the square of the second radius is bounded by a constant times the first radius,
using only regular-centre comparison and compact classical coefficient bounds. -/
lemma gt18p_radius_sq_comparison {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ R ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d, r₂ p ^ 2 ≤ R * r₁ p := by
  obtain ⟨c, hc, hcb⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  obtain ⟨K, hK, hKb⟩ := exists_gap_bound_of_diagonal_zero
    (H.right.2.2.2.1.of_le (by norm_num)) (fun t ht =>
      H.regular_right.radiusZero t ⟨ht.1, le_rfl, ht.2⟩)
  obtain ⟨R, hR, hRb⟩ := continuousOn_triangle_abs_bound H.right.2.2.2.1.continuousOn
  refine ⟨R * K / c, by positivity, ?_⟩
  intro p hp
  have h1 : r₂ p ^ 2 ≤ R * (K * (p.2 - p.1)) := by
    have hi := mul_le_mul (hRb p hp) (hKb p hp) (abs_nonneg _) hR
    nlinarith [sq_abs (r₂ p)]
  have hi := mul_le_mul_of_nonneg_left (hcb p hp) (div_nonneg (mul_nonneg hR hK) hc.le)
  have he : (R * K / c) * (c * (p.2 - p.1)) = R * (K * (p.2 - p.1)) := by field_simp
  rw [he] at hi
  exact h1.trans hi

/-- Graph node GT-18p#source-L2-gronwall-closure:
a common compact bound for all classical coefficients in the radius-time forcing. -/
lemma gt18p_radiusTime_coefficients {Λ d : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ L ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialV (CentreExt.centreTriangle 0 d) (fun q => Real.log (Ω₁ q)) p| ≤ L ∧
      |partialV (CentreExt.centreTriangle 0 d) r₂ p| ≤ L ∧
      |partialV (CentreExt.centreTriangle 0 d) φ₁ p| ≤ L ∧
      |partialV (CentreExt.centreTriangle 0 d) φ₂ p| ≤ L ∧ |Ω₁ p| ≤ L ∧ |r₂ p| ≤ L := by
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hω := H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')
  have hωv := (contDiffOn_partialV (n := 1) hω H.left.2.1).continuousOn
  have hrv := (contDiffOn_partialV (n := 1)
    (H.right.2.2.2.1.of_le (by norm_num)) H.left.2.1).continuousOn
  have hφ1 := (contDiffOn_partialV (n := 1) H.left.2.2.2.2.1 H.left.2.1).continuousOn
  have hφ2 := (contDiffOn_partialV (n := 1) H.right.2.2.2.2.1 H.left.2.1).continuousOn
  obtain ⟨L0, hL0, hL0b⟩ := continuousOn_triangle_abs_bound
    (((((hωv.abs.add hrv.abs).add hφ1.abs).add hφ2.abs).add
      H.left.2.2.1.continuousOn.abs).add H.right.2.2.2.1.continuousOn.abs)
  let L := 1 + L0
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLb : ∀ p ∈ D,
      |partialV D (fun q => Real.log (Ω₁ q)) p| ≤ L ∧
      |partialV D r₂ p| ≤ L ∧ |partialV D φ₁ p| ≤ L ∧ |partialV D φ₂ p| ≤ L ∧
      |Ω₁ p| ≤ L ∧ |r₂ p| ≤ L := by
    intro p hp
    have hh := hL0b p hp
    simp only [Pi.add_apply] at hh
    rw [abs_of_nonneg (by positivity)] at hh
    dsimp [L]
    have h1 := abs_nonneg (partialV D (fun q => Real.log (Ω₁ q)) p)
    have h2 := abs_nonneg (partialV D r₂ p)
    have h3 := abs_nonneg (partialV D φ₁ p)
    have h4 := abs_nonneg (partialV D φ₂ p)
    have h5 := abs_nonneg (Ω₁ p)
    have h6 := abs_nonneg (r₂ p)
    exact ⟨by linarith only [hh, h2, h3, h4, h5, h6],
      by linarith only [hh, h1, h3, h4, h5, h6],
      by linarith only [hh, h1, h2, h4, h5, h6],
      by linarith only [hh, h1, h2, h3, h5, h6],
      by linarith only [hh, h1, h2, h3, h4, h6],
      by linarith only [hh, h1, h2, h3, h4, h5]⟩
  exact ⟨L, hL, hLb⟩

/-- Graph node GT-18p#source-L2-gronwall-closure (L.1250): elementary four-term
triangle inequality, separated to keep the PDE proof small. -/
lemma abs_add_sub_sub (a b c d : ℝ) : |a + b - c - d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_sub (a + b - c) d
  have h2 := abs_sub (a + b) c
  have h3 := abs_add_le a b
  linarith only [h1, h2, h3]

/-- Graph node GT-18p#source-L2-gronwall-closure (L.1250): the elementary
quadratic estimate for three forcing components. -/
lemma force_square_bound {q A X L z w R e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e)
    (hb : |q| ≤ A * X + L * |z| + 2 * L * |w|) (hw : w ^ 2 ≤ R * e) :
    q ^ 2 ≤ 3 * (A ^ 2 + L ^ 2 + 4 * L ^ 2 * R) * (X ^ 2 + z ^ 2 + e) := by
  have hsq := mul_self_le_mul_self (abs_nonneg q) hb
  have hthree : (A * X + L * |z| + 2 * L * |w|) ^ 2 ≤
      3 * ((A * X) ^ 2 + (L * |z|) ^ 2 + (2 * L * |w|) ^ 2) := by
    nlinarith only [sq_nonneg (A * X - L * |z|), sq_nonneg (A * X - 2 * L * |w|),
      sq_nonneg (L * |z| - 2 * L * |w|)]
  have h1 : q ^ 2 ≤ 3 * (A ^ 2 * X ^ 2 + L ^ 2 * z ^ 2 + 4 * L ^ 2 * w ^ 2) := by
    calc
      _ = |q| ^ 2 := (sq_abs q).symm
      _ ≤ (A * X + L * |z| + 2 * L * |w|) ^ 2 := by simpa only [pow_two] using hsq
      _ ≤ _ := hthree
      _ = _ := by simp only [mul_pow, sq_abs]; ring
  calc
    _ ≤ 3 * (A ^ 2 * X ^ 2 + L ^ 2 * z ^ 2 + 4 * L ^ 2 * (R * e)) := by
      apply h1.trans
      gcongr
    _ ≤ _ := by
      have ha : A ^ 2 ≤ A ^ 2 + L ^ 2 + 4 * L ^ 2 * R := by nlinarith only [sq_nonneg L, mul_nonneg (sq_nonneg L) hR]
      have hl : L ^ 2 ≤ A ^ 2 + L ^ 2 + 4 * L ^ 2 * R := by nlinarith only [sq_nonneg A, mul_nonneg (sq_nonneg L) hR]
      have hr : 4 * L ^ 2 * R ≤ A ^ 2 + L ^ 2 + 4 * L ^ 2 * R := by nlinarith only [sq_nonneg A, sq_nonneg L]
      have hsum := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right ha (sq_nonneg X))
        (mul_le_mul_of_nonneg_right hl (sq_nonneg z)))
        (mul_le_mul_of_nonneg_right hr he)
      nlinarith only [hsum]

/-- Graph node GT-18p#source-L2-gronwall-closure: a quadratic bound for the exact outgoing radius-time forcing.
The geometry terms are the actual component suprema, not extra hypotheses. -/
theorem gt18p_radiusTime_forcing_sq {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ Q ≥ 0, ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      partialV (CentreExt.centreTriangle 0 d)
        (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) p ^ 2 ≤
      Q * ((radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a +
        logLapseMax Ω₁ Ω₂ s a) ^ 2 +
        partialV (CentreExt.centreTriangle 0 d)
          (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p ^ 2 +
        r₁ p * partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p ^ 2) := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨L, hL, hLb⟩ := gt18p_radiusTime_coefficients H
  obtain ⟨N, hN, hNb⟩ := gt18p_normalized_radius_ambient hd H
  obtain ⟨R1, hR1, hR1b⟩ := continuousOn_triangle_abs_bound H.left.2.2.2.1.continuousOn
  obtain ⟨J, hJ, hJb⟩ := gt18p_lapse_log_lipschitz H.left H.right
  obtain ⟨R, hR, hRb⟩ := gt18p_radius_sq_comparison hd H
  let U := N * R1 + J + 1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let A := L + U * L ^ 2 + 2 * |Λ / 2| * L * U
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let Q := 3 * (A ^ 2 + L ^ 2 + 4 * L ^ 2 * R)
  refine ⟨Q, by dsimp [Q]; positivity, ?_⟩
  intro a ha s hs p hp
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hrdc := (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hωdc := (H.left.2.2.1.log (fun q hq => (H.left.2.2.2.2.2.1 q hq).ne')).continuousOn.sub
    (H.right.2.2.1.log (fun q hq => (H.right.2.2.2.2.2.1 q hq).ne')).continuousOn
  let M := radiusDerivativeMax D r₁ r₂ s a
  let W := logLapseMax Ω₁ Ω₂ s a
  let X := M + W
  have hM := (componentMax_bounds ha hs hrdc).1
  have hW := (componentMax_bounds ha hs hωdc).1
  change 0 ≤ M at hM
  change 0 ≤ W at hW
  have hX : 0 ≤ X := add_nonneg hM hW
  have hpD : p ∈ D := ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩
  have hr0 := H.regular_left.radiusNonneg p hpD
  obtain ⟨hωp, hrvp, hφ1p, hφ2p, hΩp, hr2p⟩ := hLb p hpD
  have hδrv : |partialV D (delta r₁ r₂) p| ≤ X :=
    ((componentMax_bounds ha hs hrdc).2 p hp).trans (le_add_of_nonneg_right hW)
  have hδr : |delta r₁ r₂ p| ≤ U * X := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1, p.1) := by ext <;> simp [he]
      have hz : delta r₁ r₂ p = 0 := by
        rw [ep]
        simp [delta, H.regular_left.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.2.1.trans (hp.2.2.2.trans ha.2)⟩,
          H.regular_right.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.2.1.trans (hp.2.2.2.trans ha.2)⟩]
      rw [hz, abs_zero]; positivity
    have hrp := H.radius_left_positive p hpD (lt_of_le_of_ne hp.2.2.1 he)
    have hn := (div_le_iff₀ hrp).1 (hNb a ha s hs p hp)
    have hb : r₁ p ≤ R1 := (le_abs_self _).trans (hR1b p hpD)
    have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg hN hM)
    have hNR : N * R1 ≤ U := by dsimp [U]; linarith
    calc
      _ ≤ N * R1 * M := by nlinarith
      _ ≤ U * X := mul_le_mul hNR (le_add_of_nonneg_right hW) hM hU
  have hδΩ : |delta Ω₁ Ω₂ p| ≤ U * X := by
    have hh := (hJb p hpD).trans (mul_le_mul_of_nonneg_left ((componentMax_bounds ha hs hωdc).2 p hp) hJ)
    have hJU : J ≤ U := by dsimp [U]; nlinarith [mul_nonneg hN hR1]
    exact hh.trans (mul_le_mul hJU (le_add_of_nonneg_left hM) hW hU)
  let z := partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p
  let w := r₂ p * partialV D (delta φ₁ φ₂) p
  have hb : |partialV D (partialT D (delta r₁ r₂)) p| ≤ A * X + L * |z| + 2 * L * |w| := by
    rw [gt18p_radiusTime_forcing hd H hpD]
    have htri := abs_add_le
      (partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p +
        z * partialV D r₂ p - delta r₁ r₂ p * partialV D φ₁ p ^ 2 -
        w * (partialV D φ₁ p + partialV D φ₂ p))
      ((Λ / 2) * (Ω₁ p * delta r₁ r₂ p + r₂ p * delta Ω₁ Ω₂ p))
    have hmain : |partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p +
        z * partialV D r₂ p - delta r₁ r₂ p * partialV D φ₁ p ^ 2 -
        w * (partialV D φ₁ p + partialV D φ₂ p)| ≤
        L * X + |z| * L + U * X * L ^ 2 + |w| * (L + L) := by
      calc
        _ ≤ |partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p| +
            |z * partialV D r₂ p| + |delta r₁ r₂ p * partialV D φ₁ p ^ 2| +
            |w * (partialV D φ₁ p + partialV D φ₂ p)| :=
          abs_add_sub_sub _ _ _ _
        _ ≤ _ := by
          simp only [abs_mul, abs_pow]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add hφ1p hφ2p)
    have hlast : |(Λ / 2) * (Ω₁ p * delta r₁ r₂ p + r₂ p * delta Ω₁ Ω₂ p)| ≤
        |Λ / 2| * (L * (U * X) + L * (U * X)) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by simp only [abs_mul]; gcongr)
    have heq : r₂ p * (partialV D φ₁ p + partialV D φ₂ p) * partialV D (delta φ₁ φ₂) p =
        w * (partialV D φ₁ p + partialV D φ₂ p) := by dsimp [w]; ring
    rw [heq]
    exact (htri.trans (add_le_add hmain hlast)).trans_eq (by dsimp [A]; ring)
  have hw : w ^ 2 ≤ R * (r₁ p * partialV D (delta φ₁ φ₂) p ^ 2) := by
    dsimp [w]
    simpa only [mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_right (hRb p hpD) (sq_nonneg (partialV D (delta φ₁ φ₂) p))
  have hEn : 0 ≤ r₁ p * partialV D (delta φ₁ φ₂) p ^ 2 := mul_nonneg hr0 (sq_nonneg _)
  exact force_square_bound hR hEn hb hw

end CriticalCollapse.Gt18Fix.Analysis
