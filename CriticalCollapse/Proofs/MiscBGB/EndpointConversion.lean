module

public import CriticalCollapse.Proofs.MiscBGB.EndpointLibrary

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36

/-- Graph node BD-NPHI, Step 1 (P65-BONDI-DIFFS L.178–182): the wave
equation retains both outgoing-coordinate powers in its slope majorant.
This is an algebraic estimate, used below with the landed Bondi identity. -/
theorem nphi_wave_bound {n : ℕ} {U s a A Cr r ru rw phiu phiw X : ℝ}
    (hU : 0 < U) (hs : 0 ≤ s) (hA : 0 ≤ A) (hCr : 0 < Cr)
    (hr : U / Cr ≤ r)
    (hru : |ru| ≤ A) (hrw : |rw| ≤ A * (U ^ (a + 2) + s ^ (2 * n - 1)))
    (hphiu : |phiu| ≤ A * U ^ (-1 : ℝ))
    (hphiw : |phiw| ≤ A * (U ^ (a + 1) + s ^ (n - 1) * U ^ (-1 / 2 : ℝ)))
    (hwave : X = -(ru * phiw + rw * phiu) / (2 * r)) :
    |X| ≤ (A ^ 2 * Cr) *
      (U ^ a + s ^ (n - 1) * U ^ (-3 / 2 : ℝ) + s ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by
  have hr0 : 0 < r := (div_pos hU hCr).trans_le hr
  have hUr : U ≤ Cr * r := by nlinarith [(div_le_iff₀ hCr).mp hr]
  let S := U ^ a + s ^ (n - 1) * U ^ (-3 / 2 : ℝ) + s ^ (2 * n - 1) * U ^ (-2 : ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have h1 : U ^ (a + 1) = U * U ^ a := by rw [Real.rpow_add hU, Real.rpow_one]; ring
  have h2 : U ^ (-1 / 2 : ℝ) = U * U ^ (-3 / 2 : ℝ) := by
    calc
      _ = U ^ ((1 : ℝ) + (-3 / 2)) := by norm_num
      _ = U ^ (1 : ℝ) * U ^ (-3 / 2 : ℝ) := Real.rpow_add hU _ _
      _ = _ := by rw [Real.rpow_one]
  have h3 : U ^ (a + 2) * U ^ (-1 : ℝ) = U * U ^ a := by
    rw [← Real.rpow_add hU]
    rw [← h1]
    congr 1
    ring
  have h4 : U ^ (-1 : ℝ) = U * U ^ (-2 : ℝ) := by
    calc
      _ = U ^ ((1 : ℝ) + (-2)) := by norm_num
      _ = U ^ (1 : ℝ) * U ^ (-2 : ℝ) := Real.rpow_add hU _ _
      _ = _ := by rw [Real.rpow_one]
  have hnum : |ru * phiw + rw * phiu| ≤ 2 * A ^ 2 * U * S := by
    calc
      _ ≤ |ru| * |phiw| + |rw| * |phiu| := by simpa only [abs_mul] using abs_add_le (ru * phiw) (rw * phiu)
      _ ≤ A * (A * (U ^ (a + 1) + s ^ (n - 1) * U ^ (-1 / 2 : ℝ))) +
          (A * (U ^ (a + 2) + s ^ (2 * n - 1))) * (A * U ^ (-1 : ℝ)) := by gcongr
      _ = A ^ 2 * (U ^ (a + 1) + s ^ (n - 1) * U ^ (-1 / 2 : ℝ) +
          U ^ (a + 2) * U ^ (-1 : ℝ) + s ^ (2 * n - 1) * U ^ (-1 : ℝ)) := by ring
      _ = A ^ 2 * U * (2 * U ^ a + s ^ (n - 1) * U ^ (-3 / 2 : ℝ) +
          s ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by
        rw [h3, h1, h2, h4]
        ring
      _ ≤ _ := by
        have hrem : 0 ≤ A ^ 2 * U *
            (s ^ (n - 1) * U ^ (-3 / 2 : ℝ) + s ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by positivity
        dsimp [S]
        nlinarith [hrem]
  rw [hwave, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * r)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
  change |ru * phiw + rw * phiu| ≤ (A ^ 2 * Cr) * S * (2 * r)
  have h := mul_le_mul_of_nonneg_left hUr (by positivity : 0 ≤ 2 * A ^ 2 * S)
  nlinarith


/-- BDFAM-CLOSE section 2.3, analytic conversion helper: complete G0-G4
rows and primitive radius/scalar bounds on a strip give every endpoint
k-family bound. Scalar bounds here are derived separately by transport
in the full-source application; they are not attributed to S2-C0. -/
theorem endpoint_of_geometry_and_scalar {n : ℕ} (hn : 4 ≤ n)
    {De S : Set (ℝ × ℝ)} {Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda A : ℝ} {I : Set ℝ} {inverseChart : ℝ → ℝ}
    (hA : 1 ≤ A) (hInverse0 : inverseChart 0 = 0)
    (hsole : IsDoubleNullSolution 3 Lambda De Omega2e re phie)
    (hi : De ⊆ closure (interior De))
    (hS : S ⊆ De)
    (hu : ∀ u ∈ I, u < 0) (hDomain : ∀ u ∈ I, (u, 0) ∈ S)
    (hBounds : ∀ p ∈ S,
      A⁻¹ * |p.1| ≤ re p ∧ re p ≤ A * |p.1| ∧
      |partialU De re p| ≤ A ∧ |bondiGammabar De re p| ≤ 2 * A ∧
      |partialU De phie p| ≤ A * |p.1| ^ (-1 : ℝ) ∧
      |partialV De phie p| ≤ A *
        (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hRR654 : ContDiffOn ℝ 3 phie S ∧
      ContDiffOn ℝ 3 (fun q => Real.log (Omega2e q)) S ∧
      ContDiffOn ℝ 4 re S ∧ ∀ p ∈ S,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV De re p ∧
      partialV De re p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma De Omega2e re p ∧
      bondiGamma De Omega2e re p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ Omega2e p ∧
      Omega2e p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV De phie p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (fun q => Real.log (Omega2e q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De re) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV De (partialV De phie) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (partialV De (fun q => Real.log (Omega2e q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De (partialV De re)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |inverseChart p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV De (partialV De (partialV De phie)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |inverseChart p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)))
    : ∃ Ce : ℝ,
      Ce = (let M := A ^ 3;
        1 + M + M ^ 2 + (M ^ 3 + M ^ 5) + M ^ 6 +
        (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) +
        |Lambda| * M ^ 2 + |Lambda| * (M + M ^ 7)) ∧
      0 < Ce ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| ≤ Ce * |u| ^ (-q.weight) := by
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  have hA0 : 0 < A := by linarith
  have hAM : A ≤ A ^ 3 := by nlinarith [sq_nonneg (A - 1)]
  have hM : 1 ≤ A ^ 3 := one_le_pow₀ hA
  have hinv : (A ^ 3)⁻¹ ≤ A⁻¹ :=
    (inv_le_inv₀ (by positivity : 0 < A ^ 3) hA0).2 hAM
  have hnm1 : n - 1 ≠ 0 := by omega
  have hnm2 : n - 2 ≠ 0 := by omega
  have h2nm1 : 2 * n - 1 ≠ 0 := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hrows : ∀ u ∈ I,
      (A ^ 3)⁻¹ * |u| ^ (a + 2) ≤ partialV De re (u, 0) ∧
      |re (u, 0)| ≤ A ^ 3 * |u| ∧
      |bondiGamma De Omega2e re (u, 0)| ≤ A ^ 3 * |u| ^ (-2 : ℝ) ∧
      |partialV De phie (u, 0)| ≤ A ^ 3 * |u| ^ (a + 1) ∧
      |partialV De (partialU De phie) (u, 0)| ≤ A ^ 3 * |u| ^ a ∧
      |partialV De (partialV De re) (u, 0)| ≤ A ^ 3 * |u| ^ (2 * a + 3) ∧
      |partialV De (partialV De phie) (u, 0)| ≤ A ^ 3 * |u| ^ (2 * a + 2) := by
    intro u huI
    have hU : 0 < |u| := abs_pos.mpr (hu u huI).ne
    have hpS := hDomain u huI
    have hp := hS hpS
    have hc := hBounds (u, 0) hpS
    have hg := hRR654.2.2.2 (u, 0) hpS
    have hr0 : 0 < re (u, 0) := (by positivity : 0 < A⁻¹ * |u|).trans_le hc.1
    have hrvL : A⁻¹ * |u| ^ (a + 2) ≤ partialV De re (u, 0) := by
      simpa only [Prod.fst, Prod.snd, abs_zero, Real.zero_rpow h2n, add_zero] using hg.1
    have hrvU : partialV De re (u, 0) ≤ A * |u| ^ (a + 2) := by
      simpa only [Prod.fst, Prod.snd, abs_zero, Real.zero_rpow h2n, add_zero] using hg.2.1
    have hrv0 : 0 < partialV De re (u, 0) := (by positivity : 0 < A⁻¹ * |u| ^ (a + 2)).trans_le hrvL
    have hGamma : |bondiGamma De Omega2e re (u, 0)| ≤ A * |u| ^ (-2 : ℝ) := by
      rw [abs_of_pos (show 0 < bondiGamma De Omega2e re (u, 0) from
        div_pos (hsole.2.2.2.2.2.1 _ hp) hrv0)]
      have hg0 := hg.2.2.2.1
      change bondiGamma De Omega2e re (u, 0) ≤
        A * (|u| ^ a / (|u| ^ (a + 2) + |(0 : ℝ)| ^ (2 * (n : ℝ) - 1))) at hg0
      simp only [abs_zero, Real.zero_rpow h2n, add_zero] at hg0
      rw [← Real.rpow_sub hU] at hg0
      convert hg0 using 1 <;> congr 2 <;> ring
    have hp1 : |partialV De phie (u, 0)| ≤ A * |u| ^ (a + 1) := by
      simpa only [Prod.fst, Prod.snd, abs_zero, zero_pow hnm1, zero_mul, add_zero] using hg.2.2.2.2.2.2.1
    have hp2 : |partialV De (partialV De phie) (u, 0)| ≤ A * |u| ^ (2 * a + 2) := by
      simpa only [Prod.fst, Prod.snd, hInverse0, abs_zero, zero_pow hnm2, zero_mul, add_zero] using
        hg.2.2.2.2.2.2.2.2.2.1
    have hexp : (n : ℝ) - 1 - (n : ℝ) / (a + 2) ≠ 0 := by
      have ha : 0 < a + 2 := by dsimp [a]; have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith); linarith
      have ha2 : 2 ≤ a + 2 := by
        dsimp [a]
        have : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        linarith
      have hd : (n : ℝ) / (a + 2) ≤ (n : ℝ) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) ha2
      linarith
    dsimp only [a] at hexp
    have h2n2 : 2 * (n : ℝ) - 2 ≠ 0 := by linarith
    have hr2 : |partialV De (partialV De re) (u, 0)| ≤ A * |u| ^ (2 * a + 3) := by
      simpa only [Prod.fst, Prod.snd, abs_zero, Real.zero_rpow hexp,
        Real.zero_rpow h2n2, mul_zero, add_zero] using hg.2.2.2.2.2.2.2.2.1
    have hwave := nphi_wave_bound (n := n) (s := 0) hU (by norm_num) hA0.le hA0
      (show |u| / A ≤ re (u, 0) by simpa only [div_eq_mul_inv, mul_comm] using hc.1)
      hc.2.2.1
      (by simpa only [zero_pow h2nm1, add_zero, abs_of_pos hrv0] using hrvU)
      hc.2.2.2.2.1
      (by simpa only [zero_pow hnm1, zero_mul, add_zero] using hp1)
      (BdBondi.bdBondi_nullPhi_w hsole hp (hi hp) hr0.ne')
    simp only [zero_pow hnm1, zero_pow h2nm1, zero_mul, add_zero] at hwave
    have hmix : |partialV De (partialU De phie) (u, 0)| ≤ A ^ 3 * |u| ^ a := by
      convert hwave using 1 <;> ring
    refine ⟨(mul_le_mul_of_nonneg_right hinv (by positivity)).trans hrvL,
      ?_, ?_, ?_, hmix, ?_, ?_⟩
    · rw [abs_of_pos hr0]
      exact hc.2.1.trans (mul_le_mul_of_nonneg_right hAM (abs_nonneg u))
    · exact hGamma.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
    · exact hp1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
    · exact hr2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
    · exact hp2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  obtain ⟨Ce, hCeEq, hCe, hBound⟩ := endpoint_kFamily_bounds hsole hi hM hu (fun u huI => hS (hDomain u huI))
    (a := a)
    (fun u huI => ⟨(hrows u huI).2.1, (hrows u huI).2.2.1, (hrows u huI).1⟩)
    (fun u huI => ⟨(hrows u huI).2.2.2.1, (hrows u huI).2.2.2.2.1⟩)
    (fun u huI => (hrows u huI).2.2.2.2.2.1)
    (fun u huI => (hrows u huI).2.2.2.2.2.2)
  exact ⟨Ce, hCeEq, hCe, hBound⟩


end CriticalCollapse.MiscBGB
