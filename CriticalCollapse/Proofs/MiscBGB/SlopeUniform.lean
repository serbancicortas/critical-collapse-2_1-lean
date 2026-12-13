module

public import CriticalCollapse.Proofs.MiscBGB.SharpFamilies
public import CriticalCollapse.Proofs.MiscBGB.SourceNumerators
public import CriticalCollapse.Proofs.MiscBGB.GeometryPoint

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- S2-SLOPE-E/S2-K20 source assembly (BDFAM-CLOSE section 2.6):
the complete RR-65-4 input, scalar-free geometry and separately proved
scalar transport imply every epsilon-family outgoing slope. The width
premise is supplied from full BD-V in the source application. -/
theorem slope_uniform_core {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn uEnd Ve : J → ℝ} {inverseChart : J → ℝ → ℝ}
    {Lambda A B Cr Cru Cg Cn : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hCr : 0 < Cr) (hCru : 0 < Cru) (hCn : 0 < Cn)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
    (hi : ∀ j, De j ⊆ closure (interior (De j)))
    (hDomain : ∀ j, Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 ⊆ De j)
    (hU : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 → 0 < |p.1| ∧ |p.1| ≤ 1)
    (hWidth : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      |p.2| ≤ B * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))) ∧
      |inverseChart j p.2| ≤ B * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))))
    (hC0 : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
      |partialU (De j) (re j) p| ≤ Cru ∧ |bondiGammabar (De j) (re j) p| ≤ Cg)
    (hScalar : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ))
    (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))) :
    ∃ C > 0, ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      (∀ q : KFamily, |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤
        C * |p.1| ^ (-12 : ℝ)) ∧
      |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) p| ≤
        C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨Cs, hCs, hACs, hNumerators⟩ := source_numerator_bounds hn hA hB
  obtain ⟨M, hM, hAM, hCrM, hCruM, hCnM, hCsM, hLM⟩ :
      ∃ M : ℝ, 1 ≤ M ∧ A ≤ M ∧ Cr ≤ M ∧ Cru ≤ M ∧ Cn ≤ M ∧ Cs ≤ M ∧
        |Lambda| * A * Cr ≤ M := by
    have hL : 0 ≤ |Lambda| * A * Cr := by positivity
    refine ⟨1 + A + Cr + Cru + Cn + Cs + |Lambda| * A * Cr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals linarith only [hA, hCr, hCru, hCn, hCs, hL]
  obtain ⟨C, hC, hSlopes⟩ := sharp_family_slopes (Lambda := Lambda) hM
  refine ⟨C, hC, ?_⟩
  intro j p hp
  have hD := hDomain j hp
  have hUp := hU j p hp
  have hUpos := hUp.1
  have hwidth := hWidth j p hp
  have hc := hC0 j p hp
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  have ha : 0 ≤ a := by
    have hfrac : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    have hh : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    dsimp [a]
    linarith only [hh]
  rcases (hRR654 j).2.2.2 p hp with
    ⟨hrvL, hrvU, hgL, hgU, hOL, hOU, hp1, hl1, hr2, hp2, hl2, hr3, hp3⟩
  have hgeom := geometry_denominator_bounds hUp.1 hUp.2
    (by positivity : 0 ≤ |p.2| ^ (2 * (n : ℝ) - 1)) hA ha1 hrvL
    (by
      change 0 ≤ Omega2e j p / partialV (De j) (re j) p
      exact div_nonneg ((hsol j).2.2.2.2.2.1 p hD).le
        ((by positivity : 0 ≤ A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) +
          |p.2| ^ (2 * (n : ℝ) - 1))).trans hrvL)) hgU
  have hnums := hNumerators |p.1| (inverseChart j p.2) p.2
    (partialV (De j) (re j) p) (partialV (De j) (partialV (De j) (re j)) p)
    (partialV (De j) (partialV (De j) (partialV (De j) (re j))) p)
    (partialV (De j) (phie j) p) (partialV (De j) (partialV (De j) (phie j)) p)
    (partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p)
    hUp.1 hUp.2 hwidth.2 hwidth.1
    (by simpa only [abs_of_pos hgeom.1] using hrvU) hr2 hr3
    (by simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hp1)
    (by simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] using hp2)
    (by simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] using hp3)
  obtain ⟨hr1s, hr2s, hr3s, hp1s, hp2s, hp3s⟩ := hnums
  have hM0 : 0 < M := by linarith only [hM]
  have hr0 : 0 < re j p := (by positivity : 0 < Cr⁻¹ * |p.1|).trans_le hc.1
  have hruv : |partialV (De j) (partialU (De j) (re j)) p| ≤ M := by
    have hrC2 : ContDiffOn ℝ 2 (re j) (De j) := (hsol j).2.2.2.1.of_le (by norm_num)
    have he := DoubleNull.partialU_partialV_comm hrC2 (hsol j).2.1 hD (hi j hD)
    have hwave := ((hsol j).2.2.2.2.2.2 p hD).2.1
    have hO0 : 0 < Omega2e j p := (hsol j).2.2.2.2.2.1 p hD
    have hpow : |p.1| ^ a ≤ 1 := Real.rpow_le_one (abs_nonneg _) hUp.2 ha
    have hbound : |Lambda| * Omega2e j p * re j p ≤ |Lambda| * A * Cr := by
      calc
        _ ≤ |Lambda| * (A * |p.1| ^ a) * (Cr * |p.1|) := by gcongr; exact hc.2.1
        _ ≤ |Lambda| * (A * 1) * (Cr * 1) := by gcongr <;> first | exact hpow | exact hUp.2
        _ = _ := by ring
    have heq : partialV (De j) (partialU (De j) (re j)) p =
        Lambda / 2 * Omega2e j p * re j p := by rw [← he]; linarith only [hwave]
    rw [heq, abs_mul, abs_mul, abs_div, abs_of_pos hO0, abs_of_pos hr0]
    norm_num
    have hnon : 0 ≤ |Lambda| * Omega2e j p * re j p := by positivity
    nlinarith only [hbound, hLM, hnon]
  apply hSlopes (De j) (Omega2e j) (re j) (phie j) p |p.1| (hsol j) (hi j) hD hUp.1 hUp.2
  · exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hM0 hCr).2 hCrM) (abs_nonneg _)).trans hc.1
  · exact hc.2.1.trans (mul_le_mul_of_nonneg_right hCrM (abs_nonneg _))
  · exact hc.2.2.1.trans hCruM
  · exact hruv
  · exact (hScalar j p hp).trans (mul_le_mul_of_nonneg_right hCnM (by positivity))
  · exact hgeom.2.2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hr1s.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hr2s.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hr3s.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hp1s.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hp2s.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hp3s.trans (mul_le_mul_of_nonneg_right hCsM (by positivity))
  · exact hgeom.2.1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hgeom.1.ne'

end CriticalCollapse.MiscBGB
