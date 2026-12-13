module

public import CriticalCollapse.Proofs.BondiS210.Second
public import CriticalCollapse.Proofs.BondiS210.Equations

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180 Mixed204

section W3v

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
  (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hP : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
include hΛ h hSU0 hP hpast hv

/-- Graph node MG-W3V#bondi-forms, the `γ̄` clause
(intermediate), at every point of `Φ(P \ Γ)`: `∂_r∂_uγ̄` is differentiable within `Φ(P \ Γ)`,
`∂_r²∂_uγ̄ = |Λ|(∂_uγ + r ∂_u(γ r X²))`, and `∂_r²∂_uγ̄` is continuous on `Φ(P \ Γ)`. Proof in double-null form: by (B3) `M γ̄ = |Λ| r γ`
and by (B2) `M γ = γ r X²`, with the commuting Bondi fields `M, L` (`bondiFields_commute`) and
`L r = 0`. -/
theorem mgW3v_bondiForms_gammaBar :
    (∀ p ∈ P \ centerLine,
      DifferentiableWithinAt ℝ (partialV (bondiImage D r (P \ centerLine))
          (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)))) (bondiImage D r (P \ centerLine))
          (chartMap (uB D r) r p) ∧
      partialV (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine))
          (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)))) (chartMap (uB D r) r p) =
        |Λ| * (partialU (bondiImage D r (P \ centerLine)) (bondiGam D Ω2 r (P \ centerLine)) (chartMap (uB D r) r p) +
          (chartMap (uB D r) r p).2 * partialU (bondiImage D r (P \ centerLine))
            (fun s => bondiGam D Ω2 r (P \ centerLine) s * s.2 * bondiX D r φ (P \ centerLine) s ^ 2)
            (chartMap (uB D r) r p))) ∧
    ContinuousOn (partialV (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine))
      (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine))))) (bondiImage D r (P \ centerLine)) := by
  have hDp : P \ centerLine ⊆ D := fun q hq => hP hq.1
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  set S := P \ centerLine with hS
  have hsD : IsDoubleNullSolution k Λ D Ω2 r φ := h.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hsD.1
  have hr3D : ContDiffOn ℝ 3 r D :=
    hsD.2.2.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by have := hsD.1; omega))
  have hφ2 : ContDiffOn ℝ 2 φ S := hs.2.2.2.2.1.of_le hk2
  have hr3 : ContDiffOn ℝ 3 r S :=
    hs.2.2.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hUD : ContDiffOn ℝ 2 (partialU D r) S :=
    (DoubleNull.contDiffOn_partialU (n := 2) hr3D hsD.2.1).mono hDp
  have hAD : ContDiffOn ℝ 2 (partialV D r) S :=
    (DoubleNull.contDiffOn_partialV (n := 2) hr3D hsD.2.1).mono hDp
  have hΩ : ContDiffOn ℝ 2 Ω2 S := (hsD.2.2.1.of_le hk2).mono hDp
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) S :=
    (bondiC_contDiffOn h hP hpast).of_le hk2
  have hc0 : ∀ q ∈ S, bondiC D r q ≠ 0 := fun q hq => (hcd q hq).2.ne'
  have hA0D : ∀ q ∈ S, partialV D r q ≠ 0 := fun q hq => (hv q hq.1).ne'
  have hA0 : ∀ q ∈ S, partialV S r q ≠ 0 := fun q hq => (hAS q hq).2.2.ne'
  have hγb : ContDiffOn ℝ 2 (bondiGammabarB D r) S :=
    (contDiffOn_const.mul hUD).div hc2 hc0
  have hγ : ContDiffOn ℝ 2 (bondiGammaB D Ω2 r) S :=
    hΩ.div (hc2.mul hAD) (fun q hq => mul_ne_zero (hc0 q hq) (hA0D q hq))
  have hγpos : ∀ q ∈ S, 0 < bondiGammaB D Ω2 r q := fun q hq =>
    div_pos (hs.2.2.2.2.2.1 q hq) (mul_pos (hcd q hq).2 (hv q hq.1))
  have hd : ∀ {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}, ContDiffOn ℝ n f S → 1 ≤ n → ∀ q ∈ S,
      DifferentiableWithinAt ℝ f S q := fun hf hn q hq => hf.differentiableOn
        (by exact ne_of_gt (lt_of_lt_of_le zero_lt_one hn)) q hq
  have hdr : ∀ q ∈ S, DifferentiableWithinAt ℝ r S q := hd hr3 (by norm_num)
  have hA1 : ContDiffOn ℝ 1 (partialV S r) S := DoubleNull.contDiffOn_partialV (n := 1)
    (hr3.of_le (by norm_num)) hSU
  have hU1 : ContDiffOn ℝ 1 (partialU S r) S := DoubleNull.contDiffOn_partialU (n := 1)
    (hr3.of_le (by norm_num)) hSU
  have hrc : ∀ q ∈ S, partialU S (partialV S r) q = partialV S (partialU S r) q := fun q hq =>
    DoubleNull.partialU_partialV_comm (hr3.of_le (by norm_num)) hSU hq
      (pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU0 hq)
  -- the operator `L` and the commutator on `C²` functions of `P \ Γ`
  have hL1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f S → ContDiffOn ℝ 1
      (fun q => (partialU S f q - partialU S r q / partialV S r q * partialV S f q) /
        bondiC D r q) S := fun hf =>
    ((DoubleNull.contDiffOn_partialU (n := 1) hf hSU).sub
      ((hU1.div hA1 hA0).mul (DoubleNull.contDiffOn_partialV (n := 1) hf hSU))).div
      (hc2.of_le (by norm_num)) hc0
  have hcomm : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f S → ∀ q ∈ S,
      (partialU S (fun p => partialV S f p / partialV S r p) q -
        partialU S r q / partialV S r q *
          partialV S (fun p => partialV S f p / partialV S r p) q) / bondiC D r q =
      partialV S (fun p => (partialU S f p - partialU S r p / partialV S r p * partialV S f p) /
        bondiC D r p) q / partialV S r q := fun hf q hq =>
    bondiFields_commute (hSU q hq)
      (hd (DoubleNull.contDiffOn_partialU (n := 1) hf hSU) le_rfl q hq)
      (hd (DoubleNull.contDiffOn_partialV (n := 1) hf hSU) le_rfl q hq)
      (hd hA1 le_rfl q hq) (hd hU1 le_rfl q hq) (hd hc2 (by norm_num) q hq)
      (hA0 q hq) (hc0 q hq) (hcv q hq).2
      (DoubleNull.partialU_partialV_comm hf hSU hq (pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU0 hq)) (hrc q hq)
  have hmem : ∀ q ∈ S, chartMap (uB D r) r q ∈ bondiImage D r (P \ centerLine) := fun q hq =>
    mem_image_of_mem _ hq
  -- (B3) and (B2) in double-null form
  have hB3 : ∀ q ∈ S, partialV S (bondiGammabarB D r) q / partialV S r q =
      |Λ| * (r q * bondiGammaB D Ω2 r q) := by
    intro q hq
    have h1 := (pull_at hΛ h hSU0 hP hpast hv hq (hd hγb (by norm_num) q hq)).1
    have h2 := clause_B3 hΛ h hSU0 hP hpast hv _ (hmem q hq)
    rw [show bondiGamBar D r (P \ centerLine) = bondiPullback D r (P \ centerLine) (bondiGammabarB D r) from rfl, h1] at h2
    rw [h2]
    simp only [bondiGam, bondiPullback]
    rw [left_inv hΛ h hSU0 hP hpast hv hq]
    simp only [chartMap]
    ring
  have hB2 : ∀ q ∈ S, partialV S (bondiGammaB D Ω2 r) q / partialV S r q =
      bondiGammaB D Ω2 r q * r q * (partialV S φ q / partialV S r q) ^ 2 := by
    intro q hq
    have hlogd : DifferentiableWithinAt ℝ (fun q => Real.log (bondiGammaB D Ω2 r q)) S q :=
      (hd hγ (by norm_num) q hq).log (hγpos q hq).ne'
    have h1 := (pull_at hΛ h hSU0 hP hpast hv hq hlogd).1
    have h2 := clause_B2 hΛ h hSU0 hP hpast hv _ (hmem q hq)
    have e : (fun s => Real.log (bondiGam D Ω2 r (P \ centerLine) s)) =
        bondiPullback D r (P \ centerLine) (fun q => Real.log (bondiGammaB D Ω2 r q)) := rfl
    rw [e, h1, partialV_log' (hSU q hq) (hd hγ (by norm_num) q hq) (hγpos q hq).ne',
      val_X hΛ h hSU0 hP hpast hv hq] at h2
    simp only [chartMap] at h2
    have hγ0 := (hγpos q hq).ne'
    rw [show partialV S (bondiGammaB D Ω2 r) q / partialV S r q = bondiGammaB D Ω2 r q *
      (partialV S (bondiGammaB D Ω2 r) q / bondiGammaB D Ω2 r q / partialV S r q) by
        field_simp, h2]
    ring
  -- assembly
  set γb := bondiGammabarB D r with hγbdef
  set γ := bondiGammaB D Ω2 r with hγdef
  have dγb : ∀ q ∈ S, DifferentiableWithinAt ℝ γb S q := hd hγb (by norm_num)
  have dγ : ∀ q ∈ S, DifferentiableWithinAt ℝ γ S q := hd hγ (by norm_num)
  have dLγb := hd (hL1 hγb) le_rfl
  have dLγ := hd (hL1 hγ) le_rfl
  have hUγb : EqOn (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)))
      (bondiPullback D r (P \ centerLine) (fun q => (partialU S γb q - partialU S r q / partialV S r q *
        partialV S γb q) / bondiC D r q)) (bondiImage D r (P \ centerLine)) := by
    rintro _ ⟨q, hq, rfl⟩
    change partialU (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) γb) _ = _
    rw [(pull_at hΛ h hSU0 hP hpast hv hq (dγb q hq)).2]
    simp only [bondiPullback]
    rw [left_inv hΛ h hSU0 hP hpast hv hq]
  have hB3eq : EqOn (fun p => partialV S γb p / partialV S r p) (fun p => |Λ| * (r p * γ p)) S :=
    fun q hq => hB3 q hq
  have hVUγb : EqOn (partialV (bondiImage D r (P \ centerLine)) (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine))))
      (bondiPullback D r (P \ centerLine) (fun q => |Λ| * (r q * ((partialU S γ q - partialU S r q /
        partialV S r q * partialV S γ q) / bondiC D r q)))) (bondiImage D r (P \ centerLine)) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [Calc.partialV_congr hUγb (hmem q hq), (pull_at hΛ h hSU0 hP hpast hv hq (dLγb q hq)).1,
      ← hcomm hγb q hq, Calc.partialU_congr hB3eq hq, Calc.partialV_congr hB3eq hq,
      partialU_const_mul' (f := fun p => r p * γ p) (hSU q hq) ((hdr q hq).mul (dγ q hq)),
      partialV_const_mul' (f := fun p => r p * γ p) (hSU q hq) ((hdr q hq).mul (dγ q hq)),
      DoubleNull.partialU_mul (hSU q hq) (hdr q hq) (dγ q hq),
      DoubleNull.partialV_mul (hSU q hq) (hdr q hq) (dγ q hq)]
    simp only [bondiPullback]
    rw [left_inv hΛ h hSU0 hP hpast hv hq]
    have := hA0 q hq
    have := hc0 q hq
    field_simp
    ring
  set Lγ : ℝ × ℝ → ℝ := fun q => (partialU S γ q - partialU S r q / partialV S r q *
    partialV S γ q) / bondiC D r q with hLγ
  have hK1C : ContDiffOn ℝ 1 (fun q => |Λ| * (r q * Lγ q)) S :=
    contDiffOn_const.mul ((hr3.of_le (by norm_num)).mul (hL1 hγ))
  have hval : ∀ p ∈ S, partialV (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine))
      (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)))) (chartMap (uB D r) r p) =
      partialV S (fun q => |Λ| * (r q * Lγ q)) p / partialV S r p := fun p hp => by
    rw [Calc.partialV_congr hVUγb (hmem p hp),
      (pull_at hΛ h hSU0 hP hpast hv hp (hd hK1C le_rfl p hp)).1]
  have hcont : ContinuousOn (partialV (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine))
      (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine))))) (bondiImage D r (P \ centerLine)) :=
    bondi_continuousOn_of_pull hΛ h hSU0 hP hpast hv
      ((DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hK1C) hSU).continuousOn.div
        hA1.continuousOn hA0) hval
  have hdiff : ∀ p ∈ S, DifferentiableWithinAt ℝ (partialV (bondiImage D r (P \ centerLine))
      (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)))) (bondiImage D r (P \ centerLine))
      (chartMap (uB D r) r p) := by
    intro p hp
    have hmapsΨ : MapsTo (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine))
        (bondiImage D r (P \ centerLine)) (P \ centerLine) :=
      (surjOn_image (chartMap (uB D r) r) (P \ centerLine)).mapsTo_invFunOn
    have hdS' : DifferentiableWithinAt ℝ (fun q => |Λ| * (r q * Lγ q)) S
        (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine) (chartMap (uB D r) r p)) := by
      rw [left_inv hΛ h hSU0 hP hpast hv hp]; exact hd hK1C le_rfl p hp
    have hpd : DifferentiableWithinAt ℝ (bondiPullback D r (P \ centerLine) (fun q => |Λ| * (r q * Lγ q)))
        (bondiImage D r (P \ centerLine)) (chartMap (uB D r) r p) := hdS'.comp _ (hΨ _ (hmem p hp)) hmapsΨ
    exact hpd.congr (fun y hy => hVUγb hy) (hVUγb (hmem p hp))
  refine ⟨fun p hp => ⟨hdiff p hp, ?_⟩, hcont⟩
  have hK : DifferentiableWithinAt ℝ (fun q => |Λ| * (r q * Lγ q)) S p :=
    ((hdr p hp).mul (dLγ p hp)).const_mul _
  have hlhs : partialV (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine))
      (partialU (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)))) (chartMap (uB D r) r p) =
      |Λ| * (partialV S r p * Lγ p + r p * partialV S Lγ p) / partialV S r p := by
    rw [Calc.partialV_congr hVUγb (hmem p hp), (pull_at hΛ h hSU0 hP hpast hv hp hK).1,
      partialV_const_mul' (f := fun q => r q * Lγ q) (hSU p hp) ((hdr p hp).mul (dLγ p hp)),
      DoubleNull.partialV_mul (hSU p hp) (hdr p hp) (dLγ p hp)]
  have hγu : partialU (bondiImage D r (P \ centerLine)) (bondiGam D Ω2 r (P \ centerLine)) (chartMap (uB D r) r p) = Lγ p := by
    change partialU (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) γ) _ = _
    rw [(pull_at hΛ h hSU0 hP hpast hv hp (dγ p hp)).2]
  set Y : ℝ × ℝ → ℝ := fun q => γ q * r q * (partialV S φ q / partialV S r q) ^ 2 with hY
  have hYeq : EqOn (fun s => bondiGam D Ω2 r (P \ centerLine) s * s.2 * bondiX D r φ (P \ centerLine) s ^ 2)
      (bondiPullback D r (P \ centerLine) Y) (bondiImage D r (P \ centerLine)) := by
    rintro _ ⟨q, hq, rfl⟩
    have hx := val_X hΛ h hSU0 hP hpast hv hq
    simp only [bondiGam, bondiPullback, hY] at hx ⊢
    rw [left_inv hΛ h hSU0 hP hpast hv hq, hx]
    simp only [chartMap]
    rfl
  have hdY : DifferentiableWithinAt ℝ Y S p := by
    have hQ1 : ContDiffOn ℝ 1 (partialV S φ) S := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hSU
    exact ((dγ p hp).mul (hdr p hp)).mul
      ((dwa_div (hd hQ1 le_rfl p hp) (hd hA1 le_rfl p hp) (hA0 p hp)).pow 2)
  have hYM : EqOn Y (fun q => partialV S γ q / partialV S r q) S := fun q hq => (hB2 q hq).symm
  have hXu : partialU (bondiImage D r (P \ centerLine))
      (fun s => bondiGam D Ω2 r (P \ centerLine) s * s.2 * bondiX D r φ (P \ centerLine) s ^ 2) (chartMap (uB D r) r p) =
      partialV S Lγ p / partialV S r p := by
    rw [Calc.partialU_congr hYeq (hmem p hp), (pull_at hΛ h hSU0 hP hpast hv hp hdY).2,
      Calc.partialU_congr hYM hp, Calc.partialV_congr hYM hp, hcomm hγ p hp]
  rw [hlhs, hγu, hXu]
  simp only [chartMap]
  have := hA0 p hp
  field_simp


end W3v

end CriticalCollapse.BondiS210
