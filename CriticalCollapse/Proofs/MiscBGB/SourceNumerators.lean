module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 source numerator assembly (BDFAM-CLOSE section 2.6): the
six G0-G4 numerator rows and both strip width comparisons imply their
uniform sharp powers, with one coefficient before U and the jets. -/
theorem source_numerator_bounds {n : ℕ} (hn : 4 ≤ n) {A B : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) :
    let a : ℝ := 1 - 1 / (2 * (n : ℝ))
    let theta := (a + 2) / (2 * (n : ℝ))
    ∃ C : ℝ, 1 ≤ C ∧ A ≤ C ∧ ∀ U v w r1 r2 r3 p1 p2 p3 : ℝ,
      0 < U → U ≤ 1 → |v| ≤ B * U ^ theta → |w| ≤ B * U ^ theta →
      |r1| ≤ A * (U ^ (a + 2) + |w| ^ (2 * (n : ℝ) - 1)) →
      |r2| ≤ A * (U ^ (2 * a + 3) + U ^ (a + 2) *
        |w| ^ ((n : ℝ) - 1 - (n : ℝ) / (a + 2)) + |w| ^ (2 * (n : ℝ) - 2)) →
      |r3| ≤ A * (U ^ (3 * a + 4) + U ^ (a + 2) *
        |v| ^ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) + |v| ^ (2 * (n : ℝ) - 3)) →
      |p1| ≤ A * (U ^ (a + 1) + |w| ^ ((n : ℝ) - 1) * U ^ (-1 / 2 : ℝ)) →
      |p2| ≤ A * (U ^ (2 * a + 2) + |v| ^ ((n : ℝ) - 2) * U ^ (-1 / 2 : ℝ)) →
      |p3| ≤ A * (U ^ (3 * a + 3) + |v| ^ ((n : ℝ) - 3) * U ^ (-1 / 2 : ℝ) +
        |v| ^ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * U ^ (a + 1)) →
      |r1| ≤ C * U ^ (161 / 64 : ℝ) ∧
      |r2| ≤ C * U ^ (69 / 32 : ℝ) ∧
      |r3| ≤ C * U ^ (115 / 64 : ℝ) ∧
      |p1| ≤ C * U ^ (37 / 64 : ℝ) ∧
      |p2| ≤ C * U ^ (7 / 32 : ℝ) ∧
      |p3| ≤ C * U ^ (-9 / 64 : ℝ) := by
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  let theta := (a + 2) / (2 * (n : ℝ))
  obtain ⟨ha, ha1, htheta, hb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := strip_exponent_margins hn
  change 7 / 8 ≤ a at ha
  change a ≤ 1 at ha1
  change 0 < theta at htheta
  change 0 ≤ (n : ℝ) - 2 - (n : ℝ) / (a + 2) at hb
  change (69 / 64 : ℝ) ≤ ((n : ℝ) - 1) * theta at h1
  change (23 / 32 : ℝ) ≤ ((n : ℝ) - 2) * theta at h2
  change (23 / 64 : ℝ) ≤ ((n : ℝ) - 3) * theta at h3
  change (161 / 64 : ℝ) ≤ (2 * (n : ℝ) - 1) * theta at h4
  change (69 / 32 : ℝ) ≤ (2 * (n : ℝ) - 2) * theta at h5
  change (115 / 64 : ℝ) ≤ (2 * (n : ℝ) - 3) * theta at h6
  change (37 / 64 : ℝ) ≤ ((n : ℝ) - 1 - (n : ℝ) / (a + 2)) * theta at h7
  change (7 / 32 : ℝ) ≤ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * theta at h8
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hfrac : 0 ≤ (n : ℝ) / (a + 2) := by positivity
  let L := A * B ^ (2 * (n : ℝ) + 1)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow hB (by positivity))
  have hAL : A ≤ L := by
    dsimp [L]
    nlinarith [Real.one_le_rpow hB (show (0 : ℝ) ≤ 2 * (n : ℝ) + 1 by positivity)]
  refine ⟨3 * L, by linarith, by linarith, ?_⟩
  intro U v w r1 r2 r3 p1 p2 p3 hU hU1 hv hw hr1 hr2 hr3 hp1 hp2 hp3
  have hmono (x aa bb k : ℝ) (hx : |x| ≤ B * U ^ theta)
      (hb0 : 0 ≤ bb) (hbhi : bb ≤ 2 * (n : ℝ) + 1) (hk : k ≤ aa + theta * bb) :
      A * (U ^ aa * |x| ^ bb) ≤ L * U ^ k := by
    have hm := strip_monomial_bound hU hU1 (by linarith : 0 ≤ B) hx hb0 hk
    calc
      _ ≤ A * (B ^ bb * U ^ k) := mul_le_mul_of_nonneg_left hm (by linarith)
      _ = (A * B ^ bb) * U ^ k := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB hbhi) (by linarith)
  have r1t0 := hmono w (a + 2) (0) (161 / 64) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha])
  have r1t1 := hmono w (0) (2 * (n : ℝ) - 1) (161 / 64) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [h4])
  have Hr1 : |r1| ≤ (3 * L) * U ^ (161 / 64 : ℝ) := by
    have hn : 0 ≤ L * U ^ (161 / 64 : ℝ) := by positivity
    simp only [Real.rpow_zero, mul_one] at r1t0
    simp only [Real.rpow_zero, one_mul] at r1t1
    nlinarith only [hr1, r1t0, r1t1, hn]
  have r2t0 := hmono w (2 * a + 3) (0) (69 / 32) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha])
  have r2t1 := hmono w (a + 2) ((n : ℝ) - 1 - (n : ℝ) / (a + 2)) (69 / 32) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha, h7])
  have r2t2 := hmono w (0) (2 * (n : ℝ) - 2) (69 / 32) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [h5])
  have Hr2 : |r2| ≤ (3 * L) * U ^ (69 / 32 : ℝ) := by
    have hn : 0 ≤ L * U ^ (69 / 32 : ℝ) := by positivity
    simp only [Real.rpow_zero, mul_one] at r2t0
    simp only [Real.rpow_zero, one_mul] at r2t2
    nlinarith only [hr2, r2t0, r2t1, r2t2, hn]
  have r3t0 := hmono v (3 * a + 4) (0) (115 / 64) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha])
  have r3t1 := hmono v (a + 2) ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) (115 / 64) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha, h8])
  have r3t2 := hmono v (0) (2 * (n : ℝ) - 3) (115 / 64) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [h6])
  have Hr3 : |r3| ≤ (3 * L) * U ^ (115 / 64 : ℝ) := by
    have hn : 0 ≤ L * U ^ (115 / 64 : ℝ) := by positivity
    simp only [Real.rpow_zero, mul_one] at r3t0
    simp only [Real.rpow_zero, one_mul] at r3t2
    nlinarith only [hr3, r3t0, r3t1, r3t2, hn]
  have p1t0 := hmono w (a + 1) (0) (37 / 64) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha])
  have p1t1 := hmono w (-1 / 2) ((n : ℝ) - 1) (37 / 64) hw (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [h1])
  have Hp1 : |p1| ≤ (3 * L) * U ^ (37 / 64 : ℝ) := by
    have hn : 0 ≤ L * U ^ (37 / 64 : ℝ) := by positivity
    simp only [Real.rpow_zero, mul_one] at p1t0
    nlinarith only [hp1, p1t0, p1t1, hn]
  have p2t0 := hmono v (2 * a + 2) (0) (7 / 32) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha])
  have p2t1 := hmono v (-1 / 2) ((n : ℝ) - 2) (7 / 32) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [h2])
  have Hp2 : |p2| ≤ (3 * L) * U ^ (7 / 32 : ℝ) := by
    have hn : 0 ≤ L * U ^ (7 / 32 : ℝ) := by positivity
    simp only [Real.rpow_zero, mul_one] at p2t0
    nlinarith only [hp2, p2t0, p2t1, hn]
  have p3t0 := hmono v (3 * a + 3) (0) (-9 / 64) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha])
  have p3t1 := hmono v (-1 / 2) ((n : ℝ) - 3) (-9 / 64) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [h3])
  have p3t2 := hmono v (a + 1) ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) (-9 / 64) hv (by linarith only [hn4, hb]) (by linarith only [hn4, hfrac]) (by nlinarith only [ha, h8])
  have Hp3 : |p3| ≤ (3 * L) * U ^ (-9 / 64 : ℝ) := by
    have hn : 0 ≤ L * U ^ (-9 / 64 : ℝ) := by positivity
    simp only [Real.rpow_zero, mul_one] at p3t0
    nlinarith only [hp3, p3t0, p3t1, p3t2, hn]
  exact ⟨Hr1, Hr2, Hr3, Hp1, Hp2, Hp3⟩

end CriticalCollapse.MiscBGB
