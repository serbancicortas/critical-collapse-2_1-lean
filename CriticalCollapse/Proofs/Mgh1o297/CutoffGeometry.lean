module

public import CriticalCollapse.Proofs.Mgh1290.Transport
public import CriticalCollapse.Proofs.Mgh1290.HardyIbp
public import CriticalCollapse.Proofs.Mgp282.Identity
public import CriticalCollapse.Proofs.MassGap194.W3vFirst
public import CriticalCollapse.Proofs.Mgv242.GeomNoC3

@[expose] public section
namespace CriticalCollapse.Mgh1o297

open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290
open scoped ENNReal

section WeightedAlgebra

/-- Algebraic identities and inequalities for the coercive split
`c := (7 + 3σ)/(8(1+σ))` when `0 < σ < 1/7` ( L445-448, L1155). -/
lemma weighted_coercive_constants {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 7) :
    let c := (7 + 3 * σ) / (8 * (1 + σ))
    3 / 8 ≤ c ∧ c ≤ 7 / 8 ∧
    c - 3 / 8 = 1 / (2 * (1 + σ)) ∧
    c - 3 / 8 ≤ 1 / 2 ∧
    1 / 9 ≤ 1 - σ / 2 - c ∧
    c * (1 + σ) = 3 * (2 + σ) / 8 + 1 / 8 := by
  dsimp only
  have h1s : 0 < 1 + σ := by linarith
  have h8 : 0 < 8 * (1 + σ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h8]; linarith
  · rw [div_le_iff₀ h8]; linarith
  · field_simp; ring
  · have : (7 + 3 * σ) / (8 * (1 + σ)) - 3 / 8 ≤ 1 / 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ h8]
      linarith
    exact this
  · have hdiff : 1 - σ / 2 - (7 + 3 * σ) / (8 * (1 + σ)) - 1 / 9 =
        (1 + σ - 36 * σ ^ 2) / (72 * (1 + σ)) := by
      field_simp; ring
    have hsq : σ ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by nlinarith
    have hnum : 0 ≤ 1 + σ - 36 * σ ^ 2 := by nlinarith
    have hden : 0 < 72 * (1 + σ) := by positivity
    linarith [div_nonneg hnum hden.le]
  · field_simp; ring

/-- Weighted radial Hardy inequality, radial integration by parts, and `(1/9, 1/8)` coercivity
on `[r₀, R₁]` (`0 < r₀ ≤ R₁`, `0 < σ < 1/7`) ( L442-448, L1149-1155):
- `(H_σ)` `B(R₁) + (1 + σ) ∫_{r₀}^{R₁} Q_σ ≤ B(r₀) + ∫_{r₀}^{R₁} P_σ + ∫_{r₀}^{R₁} Gm_σ`;
- `(IBP_σ)` `∫_{r₀}^{R₁} T_σ = (3/8) B(R₁) - (3/8) B(r₀) + (3(2+σ) ∫ Q_σ - 3 ∫ Gm_σ) / 8`;
- coercivity with `c = (7 + 3σ)/(8(1+σ)) ≤ 7/8`:
  `(1 - σ/2) ∫ P_σ - ∫ T_σ ≥ (1/9) ∫ P_σ + (1/8) ∫ Q_σ - (c - 3/8) ∫ Gm_σ - (c - 3/8) B(r₀)`. -/
lemma weighted_hardy_ibp_radial {r₀ R₁ σ : ℝ} {Ψ g gb gbr : ℝ → ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ ≤ R₁) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 7)
    (hΨ : ∀ y ∈ Icc r₀ R₁, HasDerivWithinAt Ψ (g y) (Icc r₀ R₁) y)
    (hg : ContinuousOn g (Icc r₀ R₁))
    (hgb : ∀ y ∈ Icc r₀ R₁, HasDerivWithinAt gb (gbr y) (Icc r₀ R₁) y)
    (hgbr : ContinuousOn gbr (Icc r₀ R₁))
    (hgn : ∀ y ∈ Icc r₀ R₁, 0 ≤ gb y) :
    let P := fun y => gb y * g y ^ 2 / y ^ (1 + σ)
    let Q := fun y => gb y * Ψ y ^ 2 / y ^ (3 + σ)
    let Gm := fun y => gbr y * Ψ y ^ 2 / y ^ (2 + σ)
    let T := fun y => 3 * gb y / (8 * y ^ (2 + σ)) * (2 * Ψ y * g y)
    let B := fun y => gb y * Ψ y ^ 2 / y ^ (2 + σ)
    let c := (7 + 3 * σ) / (8 * (1 + σ))
    (B R₁ + (1 + σ) * (∫ y in r₀..R₁, Q y) ≤
      B r₀ + (∫ y in r₀..R₁, P y) + ∫ y in r₀..R₁, Gm y) ∧
    ((∫ y in r₀..R₁, T y) = 3 / 8 * B R₁ - 3 / 8 * B r₀ +
      (3 * (2 + σ) * (∫ y in r₀..R₁, Q y) - 3 * (∫ y in r₀..R₁, Gm y)) / 8) ∧
    ((1 - σ / 2) * (∫ y in r₀..R₁, P y) - (∫ y in r₀..R₁, T y) ≥
      1 / 9 * (∫ y in r₀..R₁, P y) + 1 / 8 * (∫ y in r₀..R₁, Q y) -
        (c - 3 / 8) * (∫ y in r₀..R₁, Gm y) - (c - 3 / 8) * B r₀) := by
  dsimp only
  let P : ℝ → ℝ := fun y => gb y * g y ^ 2 / y ^ (1 + σ)
  let Q : ℝ → ℝ := fun y => gb y * Ψ y ^ 2 / y ^ (3 + σ)
  let Gm : ℝ → ℝ := fun y => gbr y * Ψ y ^ 2 / y ^ (2 + σ)
  let T : ℝ → ℝ := fun y => 3 * gb y / (8 * y ^ (2 + σ)) * (2 * Ψ y * g y)
  let B : ℝ → ℝ := fun y => gb y * Ψ y ^ 2 * y ^ (-(2 + σ))
  let Br : ℝ → ℝ := fun y => Gm y + 2 * gb y * Ψ y * g y / y ^ (2 + σ) - (2 + σ) * Q y
  have hΨc : ContinuousOn Ψ (Icc r₀ R₁) := fun y hy => (hΨ y hy).continuousWithinAt
  have hgbc : ContinuousOn gb (Icc r₀ R₁) := fun y hy => (hgb y hy).continuousWithinAt
  have hypos : ∀ y ∈ Icc r₀ R₁, 0 < y := fun y hy => hr₀.trans_le hy.1
  have hyne : ∀ y ∈ Icc r₀ R₁, y ≠ 0 := fun y hy => (hypos y hy).ne'
  have hp1 : ContinuousOn (fun y : ℝ => y ^ (1 + σ)) (Icc r₀ R₁) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hyne y hy))
  have hp2 : ContinuousOn (fun y : ℝ => y ^ (2 + σ)) (Icc r₀ R₁) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hyne y hy))
  have hp3 : ContinuousOn (fun y : ℝ => y ^ (3 + σ)) (Icc r₀ R₁) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hyne y hy))
  have hPc : ContinuousOn P (Icc r₀ R₁) :=
    (hgbc.mul (hg.pow 2)).div hp1 (fun y hy => (Real.rpow_pos_of_pos (hypos y hy) _).ne')
  have hQc : ContinuousOn Q (Icc r₀ R₁) :=
    (hgbc.mul (hΨc.pow 2)).div hp3 (fun y hy => (Real.rpow_pos_of_pos (hypos y hy) _).ne')
  have hGmc : ContinuousOn Gm (Icc r₀ R₁) :=
    (hgbr.mul (hΨc.pow 2)).div hp2 (fun y hy => (Real.rpow_pos_of_pos (hypos y hy) _).ne')
  have hTc : ContinuousOn T (Icc r₀ R₁) :=
    (((continuousOn_const.mul hgbc).div (continuousOn_const.mul hp2)
      (fun y hy => mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (hypos y hy) _).ne')).mul
      ((continuousOn_const.mul hΨc).mul hg))
  have hBrc : ContinuousOn Br (Icc r₀ R₁) :=
    (hGmc.add ((((continuousOn_const.mul hgbc).mul hΨc).mul hg).div hp2
      (fun y hy => (Real.rpow_pos_of_pos (hypos y hy) _).ne'))).sub (continuousOn_const.mul hQc)
  have hPi := hPc.intervalIntegrable_of_Icc (μ := volume) hrR
  have hQi := hQc.intervalIntegrable_of_Icc (μ := volume) hrR
  have hGmi := hGmc.intervalIntegrable_of_Icc (μ := volume) hrR
  have hBri := hBrc.intervalIntegrable_of_Icc (μ := volume) hrR
  have hB_eq : ∀ y ∈ Icc r₀ R₁, B y = gb y * Ψ y ^ 2 / y ^ (2 + σ) := by
    intro y _
    dsimp only [B]
    rw [Real.rpow_neg (by linarith [hypos y ‹_›]), div_eq_mul_inv]
  have hBc : ContinuousOn B (Icc r₀ R₁) :=
    (hgbc.mul (hΨc.pow 2)).mul (continuousOn_id.rpow_const (fun y hy => Or.inl (hyne y hy)))
  have hBd : ∀ y ∈ Ioo r₀ R₁, HasDerivAt B (Br y) y := by
    intro y hy
    have hyI : y ∈ Icc r₀ R₁ := Ioo_subset_Icc_self hy
    have hy0 := hypos y hyI
    have hnb : Icc r₀ R₁ ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    have hd_gb := (hgb y hyI).hasDerivAt hnb
    have hd_Ψ := (hΨ y hyI).hasDerivAt hnb
    have hd_pow : HasDerivAt (fun x : ℝ => x ^ (-(2 + σ)))
        (-(2 + σ) * y ^ (-(2 + σ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
    have hprod := (hd_gb.mul (hd_Ψ.pow 2)).mul hd_pow
    convert hprod using 1
    have hp2_ne : y ^ (2 + σ) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hp3_ne : y ^ (3 + σ) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hneg2 : y ^ (-(2 + σ)) = (y ^ (2 + σ))⁻¹ := Real.rpow_neg hy0.le _
    have hneg3 : y ^ (-(2 + σ) - 1) = (y ^ (3 + σ))⁻¹ := by
      have : -(2 + σ) - 1 = -(3 + σ) := by ring
      rw [this, Real.rpow_neg hy0.le]
    dsimp only [Br, Gm, Q]
    rw [hneg2, hneg3]
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hFTC : (∫ y in r₀..R₁, Br y) = gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ) -
      gb r₀ * Ψ r₀ ^ 2 / r₀ ^ (2 + σ) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrR hBc hBd hBri
    rwa [hB_eq R₁ ⟨hrR, le_rfl⟩, hB_eq r₀ ⟨le_rfl, hrR⟩] at he
  -- Pointwise Hardy bound on `[r₀, R₁]`
  have hpt : ∀ y ∈ Icc r₀ R₁, Br y ≤ Gm y + P y - (1 + σ) * Q y := by
    intro y hy
    have hy0 := hypos y hy
    have hp2_pos : 0 < y ^ (2 + σ) := Real.rpow_pos_of_pos hy0 _
    have hp3_pos : 0 < y ^ (3 + σ) := Real.rpow_pos_of_pos hy0 _
    have hp1_eq : y ^ (3 + σ) = y ^ 2 * y ^ (1 + σ) := by
      have h2 : (3 + σ : ℝ) = (2 : ℕ) + (1 + σ) := by push_cast; ring
      rw [h2, Real.rpow_add hy0, Real.rpow_natCast]
    have hp2_eq : y ^ (3 + σ) = y * y ^ (2 + σ) := by
      have h1 : (3 + σ : ℝ) = 1 + (2 + σ) := by ring
      rw [h1, Real.rpow_add hy0, Real.rpow_one]
    have hsq : 0 ≤ gb y * (y * g y - Ψ y) ^ 2 / y ^ (3 + σ) :=
      div_nonneg (mul_nonneg (hgn y hy) (sq_nonneg _)) hp3_pos.le
    have hdiff : P y + Q y - 2 * gb y * Ψ y * g y / y ^ (2 + σ) =
        gb y * (y * g y - Ψ y) ^ 2 / y ^ (3 + σ) := by
      dsimp only [P, Q]
      have hpow2 : y ^ (2 + σ) = y * y ^ (1 + σ) := by
        have h1 : (2 + σ : ℝ) = 1 + (1 + σ) := by ring
        rw [h1, Real.rpow_add hy0, Real.rpow_one]
      rw [hp1_eq, hpow2]
      have hy0' := hy0.ne'
      have hp1_ne : y ^ (1 + σ) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      field_simp
      ring
    dsimp only [Br]
    linarith
  have hHardy : gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ) + (1 + σ) * (∫ y in r₀..R₁, Q y) ≤
      gb r₀ * Ψ r₀ ^ 2 / r₀ ^ (2 + σ) + (∫ y in r₀..R₁, P y) + ∫ y in r₀..R₁, Gm y := by
    have hmono := intervalIntegral.integral_mono_on hrR hBri
      ((hGmi.add hPi).sub (hQi.const_mul (1 + σ))) hpt
    rw [hFTC, intervalIntegral.integral_sub (hGmi.add hPi) (hQi.const_mul _),
      intervalIntegral.integral_add hGmi hPi, intervalIntegral.integral_const_mul] at hmono
    linarith
  have hTid : EqOn T (fun y => 3 / 8 * Br y + 3 * (2 + σ) / 8 * Q y - 3 / 8 * Gm y) (Icc r₀ R₁) := by
    intro y hy
    dsimp only [T, Br, Q, Gm]
    have hp2_ne : y ^ (2 + σ) ≠ 0 := (Real.rpow_pos_of_pos (hypos y hy) _).ne'
    field_simp
    ring
  have hIbp : (∫ y in r₀..R₁, T y) = 3 / 8 * (gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ)) -
      3 / 8 * (gb r₀ * Ψ r₀ ^ 2 / r₀ ^ (2 + σ)) +
      (3 * (2 + σ) * (∫ y in r₀..R₁, Q y) - 3 * (∫ y in r₀..R₁, Gm y)) / 8 := by
    have he := intervalIntegral.integral_congr (μ := volume) (uIcc_of_le hrR ▸ hTid)
    rw [he, intervalIntegral.integral_sub ((hBri.const_mul _).add (hQi.const_mul _))
        (hGmi.const_mul _),
      intervalIntegral.integral_add (hBri.const_mul _) (hQi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hFTC]
    ring
  refine ⟨hHardy, hIbp, ?_⟩
  obtain ⟨hc_lo, _, _, _, hc_coerc, hc_mul⟩ := weighted_coercive_constants hσ0 hσ1
  set c := (7 + 3 * σ) / (8 * (1 + σ))
  have hc0 : 0 ≤ c := by linarith
  have hc_sub : 0 ≤ c - 3 / 8 := by linarith
  have hB_R1_nn : 0 ≤ gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ) :=
    div_nonneg (mul_nonneg (hgn R₁ ⟨hrR, le_rfl⟩) (sq_nonneg _))
      (Real.rpow_pos_of_pos (hypos R₁ ⟨hrR, le_rfl⟩) _).le
  have hP_nn : 0 ≤ ∫ y in r₀..R₁, P y :=
    intervalIntegral.integral_nonneg hrR (fun y hy =>
      div_nonneg (mul_nonneg (hgn y hy) (sq_nonneg _)) (Real.rpow_pos_of_pos (hypos y hy) _).le)
  have hcHardy := mul_le_mul_of_nonneg_left hHardy hc0
  have hB_drop : (c - 3 / 8) * (gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ)) ≥ 0 :=
    mul_nonneg hc_sub hB_R1_nn
  have hP_drop : (1 - σ / 2 - c) * (∫ y in r₀..R₁, P y) ≥ 1 / 9 * (∫ y in r₀..R₁, P y) :=
    mul_le_mul_of_nonneg_right hc_coerc hP_nn
  have hcomb : (1 - σ / 2) * (∫ y in r₀..R₁, P y) - (∫ y in r₀..R₁, T y) =
      (1 - σ / 2 - c) * (∫ y in r₀..R₁, P y) + 1 / 8 * (∫ y in r₀..R₁, Q y) -
        (c - 3 / 8) * (∫ y in r₀..R₁, Gm y) - (c - 3 / 8) * (gb r₀ * Ψ r₀ ^ 2 / r₀ ^ (2 + σ)) +
        (c * (gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ) + (1 + σ) * (∫ y in r₀..R₁, Q y)) -
          c * (gb r₀ * Ψ r₀ ^ 2 / r₀ ^ (2 + σ) + (∫ y in r₀..R₁, P y) + ∫ y in r₀..R₁, Gm y)) * (-1) +
        (c - 3 / 8) * (gb R₁ * Ψ R₁ ^ 2 / R₁ ^ (2 + σ)) := by
    rw [hIbp]
    have hmul' : c * (1 + σ) * (∫ y in r₀..R₁, Q y) =
        (3 * (2 + σ) / 8 + 1 / 8) * (∫ y in r₀..R₁, Q y) := by
      rw [hc_mul]
    linarith [hmul']
  linarith

end WeightedAlgebra

section BondiBridge

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd ha hDp hv

/-- On `Uoff = Φ(Δ_p \ Γ)`, `BondiS210.bondiW`, `∂_r w`, `Ψ`, `G`, and `∂_r Ψ`
agree with the corresponding `Cont180` / `U` expressions (extending `Mgh1290.bondi_sdiff_fields`). -/
lemma bondiW_sdiff_fields {q : ℝ × ℝ}
    (hq : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine)) :
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let U := bondiImage D r a
    let wOff := BondiS210.bondiW D r φ S
    let wOn := bondiW D r φ a
    wOff q = wOn q ∧
    partialV Uoff wOff q = partialV U wOn q ∧
    psi Uoff wOff q = psi U wOn q ∧
    partialV Uoff (psi Uoff wOff) q = partialV U (psi U wOn) q := by
  dsimp only
  set S := deltaP a \ centerLine
  set Uoff := BondiS210.bondiImage D r S
  set U := bondiImage D r a
  have hUeq : ∀ {q' : ℝ × ℝ}, q' ∈ Uoff → Uoff =ᶠ[𝓝 q'] U := fun hq' =>
    bondiImage_sdiff_eventuallyEq hd hDp hq'
  have hWeq : EqOn (BondiS210.bondiW D r φ S) (bondiW D r φ a) Uoff := by
    intro q' hq'
    unfold BondiS210.bondiW bondiW partialU
    have hpe : BondiS210.bondiPullback D r S φ =ᶠ[𝓝[Uoff] q'] bondiPullback D r a φ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact bondiPullback_sdiff_eqOn hΛ hd ha hDp hv φ hy
    rw [hpe.fderivWithin_eq (bondiPullback_sdiff_eqOn hΛ hd ha hDp hv φ hq'),
      fderivWithin_congr_set (hUeq hq')]
  have hpartialV_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q' : ℝ × ℝ}, q' ∈ Uoff →
      partialV Uoff f q' = partialV U g q' := by
    intro f g hfg q' hq'
    unfold partialV
    have hfg' : f =ᶠ[𝓝[Uoff] q'] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq'), fderivWithin_congr_set (hUeq hq')]
  have hwr_eq : EqOn (partialV Uoff (BondiS210.bondiW D r φ S))
      (partialV U (bondiW D r φ a)) Uoff := fun q' hq' => hpartialV_eq hWeq hq'
  have hpsi_eq : EqOn (psi Uoff (BondiS210.bondiW D r φ S))
      (psi U (bondiW D r φ a)) Uoff := by
    intro q' hq'
    unfold psi
    rw [hwr_eq hq']
  exact ⟨hWeq hq, hwr_eq hq, hpsi_eq hq, hpartialV_eq hpsi_eq hq⟩

/-- On any generator `x ∈ (0, r(0, a)]` with label `vx = sliceInverse r 0 a x`,
`Mgp282.incomingTimes` contains `Ico 0 (uB D r vx)` and `Mgp282.incomingCurve` agrees
with `(s, generatorRadius ... s x)` on `Ico 0 (uB D r vx)`. -/
lemma incomingCurve_eq_generator {x : ℝ} (hx : x ∈ Ioc 0 (r (0, a))) :
    have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, ha⟩
    let vx := sliceInverse r 0 a x
    vx ∈ Ioc 0 a ∧
    Ico 0 (uB D r vx) ⊆ incomingTimes D (deltaP a) r vx ∧
    (∀ t ∈ Ico 0 vx,
      incomingCurve D (deltaP a) r vx (uB D r t) =
        (uB D r t, generatorRadius hd hDp hv hu0 (uB D r t) x)) := by
  have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, ha⟩
  dsimp only
  set vx := sliceInverse r 0 a x
  have hVx := sliceInverse_spec hd hDp hv hu0 ⟨hx.1.le, hx.2⟩
  have hz0 : r (0, 0) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu0 ⟨le_rfl, ha.le⟩)).2.mpr rfl
  have hvx_pos : 0 < vx := by
    apply lt_of_le_of_ne hVx.1.1
    intro he
    have := hVx.2
    rw [← he, hz0] at this
    exact hx.1.ne this
  have htl := timeLabel_regular hΛ hd hDp (deltaP_past (R := R)) hv
  have hm := uB_strictMono hd hDp hΛ ha.le
  refine ⟨⟨hvx_pos, hVx.1.2⟩, ?_, ?_⟩
  · intro s hs
    have hcont := uB_continuous hd hDp hΛ ha.le
    have hsub_Icc : Icc 0 vx ⊆ Icc 0 a := Icc_subset_Icc_right hVx.1.2
    have hlt_s : ∃ t ∈ Ico 0 vx, uB D r t = s := by
      have himg : uB D r '' Ico 0 vx = Ico (uB D r 0) (uB D r vx) :=
        (hcont.mono hsub_Icc).image_Ico_of_strictMonoOn hvx_pos.le (hm.mono hsub_Icc)
      have hz_uB : uB D r 0 = 0 := by simp [uB]
      rw [hz_uB] at himg
      rw [← himg] at hs
      exact hs
    obtain ⟨t, ht, rfl⟩ := hlt_s
    have hpS : (t, vx) ∈ deltaP a \ centerLine :=
      ⟨mem_deltaP_iff.mpr ⟨ht.1, ht.2.le, hVx.1.2, ht.2.trans_le hVx.1.2⟩,
        fun h => ht.2.ne h⟩
    exact ⟨(t, vx), hpS, rfl⟩
  · intro t ht
    have hpS : (t, vx) ∈ deltaP a \ centerLine :=
      ⟨mem_deltaP_iff.mpr ⟨ht.1, ht.2.le, hVx.1.2, ht.2.trans_le hVx.1.2⟩,
        fun h => ht.2.ne h⟩
    have hstr : straighteningRadius D (deltaP a) r (uB D r t, vx) = r (t, vx) := by
      change r (timeLabelInverse D (deltaP a) r (timeLabelMap D r (t, vx))) = r (t, vx)
      rw [htl.2.1 hpS]
    have hxt : x ∈ Icc (r (0, t)) (r (0, a)) := by
      rw [← hVx.2]
      refine ⟨(radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨ht.1, (ht.2.trans_le hVx.1.2).le⟩
        hVx.1 ht.2.le, ?_⟩
      rw [hVx.2]
      exact hx.2
    unfold incomingCurve flowMap
    rw [hstr, generatorRadius_eq hd hΛ hDp hv hu0 ⟨ht.1, ht.2.trans_le hVx.1.2⟩ hxt]

end BondiBridge

section CutoffGeometry

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
  {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hd hρ₀ hm hDp hv ha2

omit hv in
/-- Strict monotonicity of `u ↦ r (u, v)` (decreasing) on `[t₁, t₂]` with `0 ≤ t₁ ≤ t₂ < a`,
`t₂ ≤ v ≤ a`, from `∂_u r < 0` on `D_{ρ₀}` (`MG-REG`). -/
lemma radius_strictAnti_u {t₁ t₂ v : ℝ} (ht1 : 0 ≤ t₁) (ht12 : t₁ < t₂)
    (ht2v : t₂ ≤ v) (hva : v ≤ a) (ha : t₂ < a) :
    r (t₂, v) < r (t₁, v) := by
  have hreg := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2
  have hsol := hd.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hmem : ∀ x ∈ Icc t₁ t₂, ((x, v) : ℝ × ℝ) ∈ D := fun x hx =>
    hDp (mem_deltaP_iff.mpr ⟨ht1.trans hx.1, hx.2.trans ht2v, hva, hx.2.trans_lt ha⟩)
  have hder : ∀ x ∈ Icc t₁ t₂, HasDerivWithinAt (fun s => -r (s, v))
      (-partialU D r (x, v)) (Icc t₁ t₂) x := fun x hx =>
    (line_deriv_u (hr1.differentiableOn (by norm_num) _ (hmem x hx)) hmem).neg
  have hmono : StrictMonoOn (fun s => -r (s, v)) (Icc t₁ t₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂)
      (fun x hx => (hder x hx).continuousWithinAt) (fun x hx => ?_)
    rw [interior_Icc] at hx
    have hxI := Ioo_subset_Icc_self hx
    rw [((hder x hxI).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    have hru := (hreg _ (hmem x hxI) (by simpa using hva.trans ha2)).2.1
    linarith
  have hlt := hmono ⟨le_rfl, ht12.le⟩ ⟨ht12.le, le_rfl⟩ ht12
  linarith

omit hΛ hρ₀ hm ha2 in
/-- For `u ∈ Ico 0 a`, `0 < r (u, a)`. -/
lemma outer_radius_pos {u : ℝ} (hu : u ∈ Ico 0 a) : 0 < r (u, a) := by
  have hz : r (u, u) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
  rw [← hz]
  exact radius_slice_strictMono hd hDp hv hu ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2

/-- Label `v_cut(t)` of the generator passing through `(t, r = r₀)` for `t ∈ Icc 0 u`. -/
noncomputable def vCut (r : ℝ × ℝ → ℝ) (a r₀ t : ℝ) : ℝ :=
  Function.invFunOn (fun v => r (t, v)) (Icc t a) r₀

/-- Properties of `vCut` for `t ∈ Icc 0 u` when `0 < u < a` and `r₀ ∈ Ioc 0 (r (u, a))`. -/
lemma vCut_spec {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a)))
    {t : ℝ} (ht : t ∈ Icc 0 u) :
    vCut r a r₀ t ∈ Ioc t a ∧ r (t, vCut r a r₀ t) = r₀ := by
  have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
  have huI : u ∈ Ico 0 a := ⟨hu_pos.le, hua⟩
  have hru : r (u, a) ≤ r (t, a) :=
    radius_decreasing hd hΛ hDp hv htI hρ₀ hm ha2 (t := u) ⟨ht.2, hua⟩ hua.le le_rfl
  have hr₀' : r₀ ∈ Icc 0 (r (t, a)) := ⟨hr₀.1.le, hr₀.2.trans hru⟩
  have himg := radius_slice_image hd hDp hv htI
  rw [← himg] at hr₀'
  have hmem : vCut r a r₀ t ∈ Icc t a := Function.invFunOn_mem hr₀'
  have heq : r (t, vCut r a r₀ t) = r₀ := Function.invFunOn_eq hr₀'
  have hz : r (t, t) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp htI ⟨le_rfl, htI.2.le⟩)).2.mpr rfl
  have hlt : t < vCut r a r₀ t := by
    apply lt_of_le_of_ne hmem.1
    intro h
    rw [← h, hz] at heq
    exact hr₀.1.ne heq
  exact ⟨⟨hlt, hmem.2⟩, heq⟩

/-- `vCut` is strictly increasing on `Icc 0 u`. -/
lemma vCut_strictMono {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    StrictMonoOn (vCut r a r₀) (Icc 0 u) := by
  intro t₁ ht1 t₂ ht2 hlt
  obtain ⟨hv1, hr1⟩ := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht1
  obtain ⟨hv2, hr2⟩ := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht2
  by_cases h12 : vCut r a r₀ t₁ ≤ t₂
  · exact h12.trans_lt hv2.1
  · have ht2v1 : t₂ < vCut r a r₀ t₁ := lt_of_not_ge h12
    have hanti := radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 ht1.1 hlt ht2v1.le hv1.2
      (ht2.2.trans_lt hua)
    have ht2I : t₂ ∈ Ico 0 a := ⟨ht2.1, ht2.2.trans_lt hua⟩
    by_contra hge
    have hle := not_lt.mp hge
    have hmono := (radius_slice_strictMono hd hDp hv ht2I).monotoneOn
      ⟨hv2.1.le, hv2.2⟩ ⟨ht2v1.le, hv1.2⟩ hle
    linarith [hanti, hr1, hr2, hmono]

/-- `vCut` is continuous on `Icc 0 u`. -/
lemma vCut_continuousOn {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    ContinuousOn (vCut r a r₀) (Icc 0 u) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hv0, hr0⟩ := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht₀
  have ht₀I : t₀ ∈ Ico 0 a := ⟨ht₀.1, ht₀.2.trans_lt hua⟩
  have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
  have hmono0 := radius_slice_strictMono hd hDp hv ht₀I
  -- Lower bound `vCut t > vCut t₀ - ε`
  have hlow : ∀ᶠ t in 𝓝[Icc 0 u] t₀, vCut r a r₀ t₀ - ε < vCut r a r₀ t := by
    by_cases hle : vCut r a r₀ t₀ - ε / 2 ≤ t₀
    · have hnb : Ioi (t₀ - ε / 2) ∈ 𝓝[Icc 0 u] t₀ :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hnb] with t ht hgt
      rw [mem_Ioi] at hgt
      have hvt := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht).1.1
      linarith
    · have hlt : t₀ < vCut r a r₀ t₀ - ε / 2 := lt_of_not_ge hle
      let v₁ := vCut r a r₀ t₀ - ε / 2
      have hv1_lt : v₁ < vCut r a r₀ t₀ := by dsimp [v₁]; linarith
      have hv1_mem : v₁ ∈ Icc t₀ a := ⟨hlt.le, hv1_lt.le.trans hv0.2⟩
      have hr_lt : r (t₀, v₁) < r₀ := by
        rw [← hr0]; exact hmono0 hv1_mem ⟨hv0.1.le, hv0.2⟩ hv1_lt
      have hsub1 : MapsTo (fun t => (t, v₁)) (Icc 0 u ∩ Iic v₁) D := fun t ht =>
        hDp (mem_deltaP_iff.mpr ⟨ht.1.1, ht.2, hv1_mem.2, ht.1.2.trans_lt hua⟩)
      have hc1 : ContinuousWithinAt (fun t => r (t, v₁)) (Icc 0 u ∩ Iic v₁) t₀ :=
        (hrc.comp (continuousOn_id.prodMk continuousOn_const) hsub1) t₀ ⟨ht₀, hv1_mem.1⟩
      have hev1 : ∀ᶠ t in 𝓝[Icc 0 u ∩ Iic v₁] t₀, r (t, v₁) < r₀ := hc1.eventually (gt_mem_nhds hr_lt)
      have hIic : Iic v₁ ∈ 𝓝 t₀ := Iic_mem_nhds hlt
      have hnw : 𝓝[Icc 0 u] t₀ ≤ 𝓝[Icc 0 u ∩ Iic v₁] t₀ :=
        nhdsWithin_le_iff.mpr (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hIic))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIic, hnw hev1] with t ht htv hrt
      obtain ⟨hvt, hr_eq⟩ := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht
      have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
      have hlt_v : v₁ < vCut r a r₀ t := by
        by_contra hge
        have := (radius_slice_strictMono hd hDp hv htI).monotoneOn
          ⟨hvt.1.le, hvt.2⟩ ⟨htv, hv1_mem.2⟩ (not_lt.mp hge)
        linarith
      dsimp [v₁] at hlt_v
      linarith
  -- Upper bound `vCut t < vCut t₀ + ε`
  have hhigh : ∀ᶠ t in 𝓝[Icc 0 u] t₀, vCut r a r₀ t < vCut r a r₀ t₀ + ε := by
    by_cases hva : vCut r a r₀ t₀ = a
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hvt := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht).1.2
      linarith
    · have hv_lt : vCut r a r₀ t₀ < a := lt_of_le_of_ne hv0.2 hva
      let v₂ := min a (vCut r a r₀ t₀ + ε / 2)
      have hv2_gt : vCut r a r₀ t₀ < v₂ := lt_min hv_lt (by linarith)
      have hv2_mem : v₂ ∈ Icc t₀ a := ⟨(hv0.1.trans hv2_gt).le, min_le_left _ _⟩
      have hr_gt : r₀ < r (t₀, v₂) := by
        rw [← hr0]; exact hmono0 ⟨hv0.1.le, hv0.2⟩ hv2_mem hv2_gt
      have hsub2 : MapsTo (fun t => (t, v₂)) (Icc 0 u ∩ Iic v₂) D := fun t ht =>
        hDp (mem_deltaP_iff.mpr ⟨ht.1.1, ht.2, hv2_mem.2, ht.1.2.trans_lt hua⟩)
      have hc2 : ContinuousWithinAt (fun t => r (t, v₂)) (Icc 0 u ∩ Iic v₂) t₀ :=
        (hrc.comp (continuousOn_id.prodMk continuousOn_const) hsub2) t₀ ⟨ht₀, hv2_mem.1⟩
      have hev2 : ∀ᶠ t in 𝓝[Icc 0 u ∩ Iic v₂] t₀, r₀ < r (t, v₂) := hc2.eventually (lt_mem_nhds hr_gt)
      have hIic : Iic v₂ ∈ 𝓝 t₀ := Iic_mem_nhds (hv0.1.trans hv2_gt)
      have hnw : 𝓝[Icc 0 u] t₀ ≤ 𝓝[Icc 0 u ∩ Iic v₂] t₀ :=
        nhdsWithin_le_iff.mpr (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hIic))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIic, hnw hev2] with t ht htv hrt
      obtain ⟨hvt, hr_eq⟩ := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht
      have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
      have hlt_v : vCut r a r₀ t < v₂ := by
        by_contra hge
        have := (radius_slice_strictMono hd hDp hv htI).monotoneOn
          ⟨htv, hv2_mem.2⟩ ⟨hvt.1.le, hvt.2⟩ (not_lt.mp hge)
        linarith
      have : v₂ ≤ vCut r a r₀ t₀ + ε / 2 := min_le_right _ _
      linarith
  filter_upwards [hlow, hhigh] with t hl hh
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- On `(0, u)`, `vCut` is differentiable with derivative `-∂_u r(t, vCut t) / ∂_v r(t, vCut t)`. -/
lemma vCut_hasDerivAt {u r₀ t₀ : ℝ} (hu_pos : 0 < u) (hua : u < a)
    (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) (ht₀ : t₀ ∈ Ioo 0 u) :
    HasDerivAt (vCut r a r₀)
      (-partialU D r (t₀, vCut r a r₀ t₀) / partialV D r (t₀, vCut r a r₀ t₀)) t₀ := by
  have ht₀I : t₀ ∈ Icc 0 u := Ioo_subset_Icc_self ht₀
  obtain ⟨hv0, hr0⟩ := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht₀I
  have hva : vCut r a r₀ t₀ < a := by
    have hvu := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩).1.2
    exact (vCut_strictMono hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht₀I ⟨hu_pos.le, le_rfl⟩ ht₀.2).trans_le hvu
  set v₀ := vCut r a r₀ t₀
  have hopen : interior (deltaP a) = {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} := by
    have hO : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    have hsub : {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} ⊆ deltaP a := fun q hq =>
      mem_deltaP_iff.mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.le, hq.2.1.trans hq.2.2⟩
    refine subset_antisymm ?_ (interior_maximal hsub hO)
    intro q hq
    have hq_mem := mem_deltaP_iff.1 (interior_subset hq)
    rw [mem_interior_iff_mem_nhds] at hq
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hq
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle
      have hq0 : q.1 = 0 := le_antisymm (not_lt.mp hle) hq_mem.1
      have hbad := hball (show (q.1 - ε / 2, q.2) ∈ Metric.ball q ε by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simp [abs_of_pos hε]; linarith) (by simp [hε]))
      linarith [(mem_deltaP_iff.1 hbad).1]
    · by_contra hle
      have hqq : q.1 = q.2 := le_antisymm hq_mem.2.1 (not_lt.mp hle)
      have hbad := hball (show (q.1 + ε / 4, q.2 - ε / 4) ∈ Metric.ball q ε by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simp [abs_of_pos hε]; linarith) (by simp [abs_of_pos hε]; linarith))
      linarith [(mem_deltaP_iff.1 hbad).2.1]
    · by_contra hle
      have hqa : q.2 = a := le_antisymm hq_mem.2.2.1 (not_lt.mp hle)
      have hbad := hball (show (q.1, q.2 + ε / 2) ∈ Metric.ball q ε by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simp [hε]) (by simp [abs_of_pos hε]; linarith))
      linarith [(mem_deltaP_iff.1 hbad).2.2.1]
  have hp_int : (t₀, v₀) ∈ interior (deltaP a) := by
    rw [hopen]; exact ⟨ht₀.1, hv0.1, hva⟩
  have hD_nhds : D ∈ 𝓝 (t₀, v₀) :=
    mem_of_superset (IsOpen.mem_nhds isOpen_interior hp_int) (interior_subset.trans hDp)
  have hsol := hd.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hr_fderiv : HasFDerivAt r (fderivWithin ℝ r D (t₀, v₀)) (t₀, v₀) :=
    (hr1.differentiableOn (by norm_num) _ (hDp (interior_subset hp_int))).hasFDerivWithinAt.hasFDerivAt
      hD_nhds
  set α := partialU D r (t₀, v₀)
  set β := partialV D r (t₀, v₀)
  have hβ_pos : 0 < β := hv (t₀, v₀) (interior_subset hp_int)
  have hL : ∀ dt dv : ℝ, fderivWithin ℝ r D (t₀, v₀) (dt, dv) = α * dt + β * dv := by
    intro dt dv
    rw [Calc.fderivWithin_eq_partials]
    rfl
  have hvc : ContinuousAt (vCut r a r₀) t₀ :=
    (vCut_continuousOn hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ t₀ ht₀I).continuousAt
      (Icc_mem_nhds ht₀.1 ht₀.2)
  have h_littleo := hr_fderiv.isLittleO
  -- Pull back `isLittleO` along `t ↦ (t, vCut t)`
  have hcomp_tend : Tendsto (fun t => (t, vCut r a r₀ t)) (𝓝 t₀) (𝓝 (t₀, v₀)) :=
    continuousAt_id.prodMk hvc
  have hzero_ev : ∀ᶠ t in 𝓝 t₀, r (t, vCut r a r₀ t) - r (t₀, v₀) = 0 := by
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht
    rw [(vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht).2, hr0, sub_self]
  have hlo : (fun t => α * (t - t₀) + β * (vCut r a r₀ t - v₀)) =o[𝓝 t₀]
      (fun t => (t - t₀, vCut r a r₀ t - v₀)) := by
    have hcomp := (h_littleo.comp_tendsto hcomp_tend).neg_left
    refine hcomp.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hzero_ev] with t ht
    change -(r (t, vCut r a r₀ t) - r (t₀, v₀) -
        fderivWithin ℝ r D (t₀, v₀) ((t, vCut r a r₀ t) - (t₀, v₀))) = _
    rw [ht, zero_sub, neg_neg, Prod.mk_sub_mk, hL]
  -- Deduce `|vCut t - v₀| ≤ C |t - t₀|` near `t₀`
  have hbound : (fun t => vCut r a r₀ t - v₀) =O[𝓝 t₀] (fun t => t - t₀) := by
    have hbound1 := hlo.bound (show 0 < β / 2 by positivity)
    rw [Asymptotics.isBigO_iff]
    refine ⟨(|α| + β / 2) / (β / 2), ?_⟩
    filter_upwards [hbound1] with t ht
    simp only [Real.norm_eq_abs] at ht ⊢
    have hnorm : ‖(t - t₀, vCut r a r₀ t - v₀)‖ = max |t - t₀| |vCut r a r₀ t - v₀| := rfl
    rw [hnorm] at ht
    have htri : β * |vCut r a r₀ t - v₀| ≤
        |α * (t - t₀) + β * (vCut r a r₀ t - v₀)| + |α| * |t - t₀| := by
      calc β * |vCut r a r₀ t - v₀| = |β * (vCut r a r₀ t - v₀)| := by
            rw [abs_mul, abs_of_pos hβ_pos]
        _ = |(α * (t - t₀) + β * (vCut r a r₀ t - v₀)) - α * (t - t₀)| := by
            congr 1; ring
        _ ≤ |α * (t - t₀) + β * (vCut r a r₀ t - v₀)| + |α * (t - t₀)| := abs_sub _ _
        _ = _ := by rw [abs_mul]
    have hmax_le : max |t - t₀| |vCut r a r₀ t - v₀| ≤ |t - t₀| + |vCut r a r₀ t - v₀| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have h1 : β * |vCut r a r₀ t - v₀| ≤
        β / 2 * (|t - t₀| + |vCut r a r₀ t - v₀|) + |α| * |t - t₀| :=
      htri.trans (add_le_add (ht.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))) le_rfl)
    have h2 : β / 2 * |vCut r a r₀ t - v₀| ≤ (|α| + β / 2) * |t - t₀| := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀' (show 0 < β / 2 by positivity)]
    exact h2
  have hpair_O : (fun t => (t - t₀, vCut r a r₀ t - v₀)) =O[𝓝 t₀] (fun t => t - t₀) :=
    (Asymptotics.isBigO_refl (fun t => t - t₀) (𝓝 t₀)).prod_left hbound
  have hlo_t := hlo.trans_isBigO hpair_O
  rw [hasDerivAt_iff_isLittleO]
  refine (hlo_t.const_mul_left β⁻¹).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards with t
  simp only [smul_eq_mul, v₀]
  have hβ0 := hβ_pos.ne'
  field_simp
  ring

/-- Initial radius `xCut(s) = r(0, vCut(uB⁻¹ s))` of the generator reaching `r = r₀` at Bondi
time `s ∈ [0, uB(u)]`. -/
noncomputable def xCut (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a r₀ s : ℝ) : ℝ :=
  r (0, vCut r a r₀ (Function.invFunOn (uB D r) (Icc 0 a) s))

/-- Properties of `xCut` on `Icc 0 (uB D r u)` for `0 < u < a`, `r₀ ∈ Ioc 0 (r (u, a))`. -/
lemma xCut_spec {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    let sU := uB D r u
    let rCrit := xCut D r a r₀ sU
    xCut D r a r₀ 0 = r₀ ∧
    rCrit ∈ Ioo r₀ (r (0, a)) ∪ {r (0, a)} ∧
    (r₀ < r (u, a) → rCrit < r (0, a)) ∧
    StrictMonoOn (xCut D r a r₀) (Icc 0 sU) ∧
    ContinuousOn (xCut D r a r₀) (Icc 0 sU) ∧
    (∀ t ∈ Icc 0 u, xCut D r a r₀ (uB D r t) = r (0, vCut r a r₀ t)) ∧
    (∀ t ∈ Ioo 0 u, HasDerivAt (xCut D r a r₀)
      ((1 / 2) * bondiGamBar D r a (uB D r t, r₀) /
        volumeForm hd hDp hv ⟨le_rfl, hu_pos.trans hua⟩ (uB D r t) (xCut D r a r₀ (uB D r t)))
      (uB D r t)) := by
  have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  set T := Function.invFunOn (uB D r) (Icc 0 a)
  have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm_uB.injOn.leftInvOn_invFunOn ht
  have hx_eq : ∀ t ∈ Icc 0 u, xCut D r a r₀ (uB D r t) = r (0, vCut r a r₀ t) := by
    intro t ht
    change r (0, vCut r a r₀ (T (uB D r t))) = r (0, vCut r a r₀ t)
    rw [hTt t ⟨ht.1, ht.2.trans hua.le⟩]
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hx0 : xCut D r a r₀ 0 = r₀ := by
    rw [← hz_uB, hx_eq 0 ⟨le_rfl, hu_pos.le⟩,
      (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨le_rfl, hu_pos.le⟩).2]
  have hmono_x : StrictMonoOn (xCut D r a r₀) (Icc 0 (uB D r u)) := by
    intro s₁ hs1 s₂ hs2 hlt
    have hs1' : s₁ ∈ Icc (uB D r 0) (uB D r u) := by rwa [hz_uB]
    have hs2' : s₂ ∈ Icc (uB D r 0) (uB D r u) := by rwa [hz_uB]
    obtain ⟨t₁, ht1, rfl⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua hs1'
    obtain ⟨t₂, ht2, rfl⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua hs2'
    have ht12 : t₁ < t₂ := by
      by_contra hge
      exact hlt.not_ge (hm_uB.monotoneOn ⟨ht2.1, ht2.2.trans hua.le⟩
        ⟨ht1.1, ht1.2.trans hua.le⟩ (not_lt.mp hge))
    rw [hx_eq t₁ ht1, hx_eq t₂ ht2]
    have hv1 := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht1).1
    have hv2 := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht2).1
    exact radius_slice_strictMono hd hDp hv hu0 ⟨ht1.1.trans hv1.1.le, hv1.2⟩
      ⟨ht2.1.trans hv2.1.le, hv2.2⟩
      (vCut_strictMono hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht1 ht2 ht12)
  have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
  have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
    Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le) hm_uB.injOn
  have hsub_img : Icc 0 (uB D r u) ⊆ uB D r '' Icc 0 a := by
    intro s hs
    have hs' : s ∈ Icc (uB D r 0) (uB D r u) := by rwa [hz_uB]
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua hs'
    exact ⟨t, ⟨ht.1, ht.2.trans hua.le⟩, rfl⟩
  have hTmap : MapsTo T (Icc 0 (uB D r u)) (Icc 0 u) := by
    intro s hs
    have hs' : s ∈ Icc (uB D r 0) (uB D r u) := by rwa [hz_uB]
    obtain ⟨t', ht', heq⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua hs'
    rw [← heq, hTt t' ⟨ht'.1, ht'.2.trans hua.le⟩]
    exact ht'
  have hvc_cont : ContinuousOn (fun s => vCut r a r₀ (T s)) (Icc 0 (uB D r u)) :=
    (vCut_continuousOn hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).comp (hTc.mono hsub_img) hTmap
  have hcont_x : ContinuousOn (xCut D r a r₀) (Icc 0 (uB D r u)) := by
    refine hrc.comp (continuousOn_const.prodMk hvc_cont) (fun s hs => ?_)
    have hvI := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ (hTmap hs)).1
    exact slice_mem hDp hu0 ⟨(hTmap hs).1.trans hvI.1.le, hvI.2⟩
  have hsU_pos : 0 < uB D r u := by
    rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have hrcrit_gt : r₀ < xCut D r a r₀ (uB D r u) := by
    have hlt := hmono_x ⟨le_rfl, hsU_pos.le⟩ ⟨hsU_pos.le, le_rfl⟩ hsU_pos
    rwa [hx0] at hlt
  have hvu := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩).1
  have hrcrit_le : xCut D r a r₀ (uB D r u) ≤ r (0, a) := by
    rw [hx_eq u ⟨hu_pos.le, le_rfl⟩]
    exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn
      ⟨hu_pos.le.trans hvu.1.le, hvu.2⟩ ⟨ha.le, le_rfl⟩ hvu.2
  have hlt_crit : r₀ < r (u, a) → xCut D r a r₀ (uB D r u) < r (0, a) := by
    intro hlt
    rw [hx_eq u ⟨hu_pos.le, le_rfl⟩]
    have hvua : vCut r a r₀ u < a := by
      apply lt_of_le_of_ne hvu.2
      intro he
      have := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩).2
      rw [he] at this
      exact hlt.ne this.symm
    exact radius_slice_strictMono hd hDp hv hu0 ⟨hu_pos.le.trans hvu.1.le, hvu.2⟩ ⟨ha.le, le_rfl⟩ hvua
  refine ⟨hx0, ?_, hlt_crit, hmono_x, hcont_x, hx_eq, ?_⟩
  · rcases eq_or_lt_of_le hrcrit_le with heq | hlt
    · exact Or.inr heq
    · exact Or.inl ⟨hrcrit_gt, hlt⟩
  · intro t ht
    have htI : t ∈ Icc 0 u := Ioo_subset_Icc_self ht
    have htI0 : t ∈ Ico 0 a := ⟨ht.1.le, ht.2.trans hua⟩
    have hT_deriv : HasDerivWithinAt T (2 * partialV D r (t, t))⁻¹
        (uB D r '' Ico 0 a) (uB D r t) := by
      refine timeInverse_hasDeriv hd hΛ hDp htI0 T ?_
      rintro s ⟨y, hy, rfl⟩
      rw [timeInverse_uB hd hΛ hDp ha.le hy, hTt y hy]
    have hT_nhds : uB D r '' Ico 0 a ∈ 𝓝 (uB D r t) := by
      have himg : uB D r '' Ico 0 a = Ico 0 (uB D r a) := by
        have := (uB_continuous hd hDp hΛ ha.le).image_Ico_of_strictMonoOn ha.le hm_uB
        rwa [hz_uB] at this
      rw [himg]
      exact Ico_mem_nhds (by rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨ht.1.le, htI0.2.le⟩ ht.1)
        (hm_uB ⟨ht.1.le, htI0.2.le⟩ ⟨ha.le, le_rfl⟩ htI0.2)
    have hT_at : HasDerivAt T (2 * partialV D r (t, t))⁻¹ (uB D r t) :=
      hT_deriv.hasDerivAt hT_nhds
    have hv_at : HasDerivAt (vCut r a r₀)
        (-partialU D r (t, vCut r a r₀ t) / partialV D r (t, vCut r a r₀ t)) (T (uB D r t)) := by
      rw [hTt t ⟨ht.1.le, (ht.2.trans hua).le⟩]
      exact vCut_hasDerivAt hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht
    have hcomp1 := hv_at.comp (uB D r t) hT_at
    -- Derivative of `v ↦ r (0, v)` at `vCut r a r₀ t`
    have hv_spec := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ htI
    have hvu := (vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩).1.2
    have hvt_lt_a : vCut r a r₀ t < a :=
      (vCut_strictMono hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ htI ⟨hu_pos.le, le_rfl⟩ ht.2).trans_le hvu
    have h0v_int : (0, vCut r a r₀ t) ∈ D :=
      slice_mem hDp hu0 ⟨ht.1.le.trans hv_spec.1.1.le, hv_spec.1.2⟩
    have hmem_0 : ∀ v ∈ Icc (vCut r a r₀ t / 2) ((vCut r a r₀ t + a) / 2), ((0 : ℝ), v) ∈ D := by
      intro v hv'
      have hv_pos : 0 < vCut r a r₀ t := ht.1.trans hv_spec.1.1
      exact slice_mem hDp hu0 ⟨by linarith [hv'.1], by linarith [hv'.2, hvt_lt_a]⟩
    have hr0_deriv : HasDerivWithinAt (fun v => r (0, v)) (partialV D r (0, vCut r a r₀ t))
        (Icc (vCut r a r₀ t / 2) ((vCut r a r₀ t + a) / 2)) (vCut r a r₀ t) :=
      MassGap194.line_deriv (r_differentiable hd hΛ hDp hv hu0 h0v_int) hmem_0
    have hr0_at : HasDerivAt (fun v => r (0, v)) (partialV D r (0, vCut r a r₀ t))
        ((vCut r a r₀ ∘ T) (uB D r t)) := by
      have hv_pos : 0 < vCut r a r₀ t := ht.1.trans hv_spec.1.1
      have hcomp_eq : (vCut r a r₀ ∘ T) (uB D r t) = vCut r a r₀ t := by
        simp only [Function.comp_apply, hTt t ⟨ht.1.le, (ht.2.trans hua).le⟩]
      rw [hcomp_eq]
      exact hr0_deriv.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    have hcomp2 := hr0_at.comp (uB D r t) hcomp1
    have hvol_eq : volumeForm hd hDp hv hu0 (uB D r t) (xCut D r a r₀ (uB D r t)) =
        partialV D r (t, vCut r a r₀ t) / partialV D r (0, vCut r a r₀ t) := by
      have hx_mem : xCut D r a r₀ (uB D r t) ∈ Icc (r (0, t)) (r (0, a)) := by
        rw [hx_eq t htI]
        exact ⟨(radius_slice_strictMono hd hDp hv hu0).monotoneOn
          ⟨ht.1.le, htI0.2.le⟩ ⟨ht.1.le.trans hv_spec.1.1.le, hv_spec.1.2⟩ hv_spec.1.1.le,
          (radius_slice_strictMono hd hDp hv hu0).monotoneOn
          ⟨ht.1.le.trans hv_spec.1.1.le, hv_spec.1.2⟩ ⟨ha.le, le_rfl⟩ hv_spec.1.2⟩
      have hsi : sliceInverse r 0 a (xCut D r a r₀ (uB D r t)) = vCut r a r₀ t := by
        have h1 := sliceInverse_spec hd hDp hv hu0
          ⟨(slice_radius_nonneg hd hΛ hDp hv hu0 ⟨le_rfl, ha.le⟩ ha ⟨ht.1.le, htI0.2.le⟩).trans hx_mem.1,
            hx_mem.2⟩
        refine (radius_slice_strictMono hd hDp hv hu0).injOn h1.1
          ⟨ht.1.le.trans hv_spec.1.1.le, hv_spec.1.2⟩ ?_
        rw [h1.2, hx_eq t htI]
      rw [volumeForm_eq hd hΛ hDp hv hu0 htI0 hx_mem, hsi]
    have hgb_eq : bondiGamBar D r a (uB D r t, r₀) =
        -2 * partialU D r (t, vCut r a r₀ t) / bondiC D r (t, vCut r a r₀ t) := by
      have hp_mem : (t, vCut r a r₀ t) ∈ deltaP a :=
        mem_deltaP_iff.mpr ⟨ht.1.le, hv_spec.1.1.le, hv_spec.1.2, htI0.2⟩
      have hch : chartMap (uB D r) r (t, vCut r a r₀ t) = (uB D r t, r₀) := by
        simp [chartMap, hv_spec.2]
      obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ hd ha hDp hv
      rw [← hch, val_gb hΛ hd ha hDp hv hp_mem, (hAS _ hp_mem).2.1]
    have hvol_pos : 0 < volumeForm hd hDp hv hu0 (uB D r t) (xCut D r a r₀ (uB D r t)) := by
      rw [hvol_eq]
      exact div_pos (hv (t, vCut r a r₀ t) (mem_deltaP_iff.mpr ⟨ht.1.le, hv_spec.1.1.le, hv_spec.1.2, htI0.2⟩))
        (hv (0, vCut r a r₀ t) (mem_deltaP_iff.mpr ⟨le_rfl, ht.1.le.trans hv_spec.1.1.le, hv_spec.1.2, ha⟩))
    have hc_ne : 2 * partialV D r (t, t) ≠ 0 := by
      have := hv (t, t) (diag_mem_deltaP htI0); positivity
    have hdv_ne : partialV D r (t, vCut r a r₀ t) ≠ 0 :=
      (hv (t, vCut r a r₀ t) (mem_deltaP_iff.mpr ⟨ht.1.le, hv_spec.1.1.le, hv_spec.1.2, htI0.2⟩)).ne'
    have hdv0_ne : partialV D r (0, vCut r a r₀ t) ≠ 0 :=
      (hv (0, vCut r a r₀ t) (mem_deltaP_iff.mpr ⟨le_rfl, ht.1.le.trans hv_spec.1.1.le, hv_spec.1.2, ha⟩)).ne'
    have hderiv_eq : partialV D r (0, vCut r a r₀ t) *
        (-partialU D r (t, vCut r a r₀ t) / partialV D r (t, vCut r a r₀ t) *
          (2 * partialV D r (t, t))⁻¹) =
        (1 / 2) * bondiGamBar D r a (uB D r t, r₀) /
          volumeForm hd hDp hv ⟨le_rfl, hu_pos.trans hua⟩ (uB D r t) (xCut D r a r₀ (uB D r t)) := by
      rw [hvol_eq, hgb_eq]
      unfold bondiC
      field_simp
    rw [← hderiv_eq]
    exact hcomp2

end CutoffGeometry

section WeightedGeneratorTransport

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
  {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hd hρ₀ hm hDp hv ha2

/-- Null cutoff truncation `Δ_p(a) ∩ {u' ≤ u} ∩ {r ≥ r₀}`. -/
def cutoffNull (r : ℝ × ℝ → ℝ) (a u r₀ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ deltaP a | p.1 ≤ u ∧ r₀ ≤ r p}

/-- Bondi cutoff region `𝒟^{r₀}(u)` = `{(u_B(t), y) | t ∈ [0, u], y ∈ [r₀, r(t, a)]}`. -/
def cutoffBondi (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u r₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ t ∈ Icc 0 u, q.1 = uB D r t ∧ q.2 ∈ Icc r₀ (r (t, a))}

omit hΛ hρ₀ hm ha2 in
lemma cutoffBondi_eq_image {u r₀ : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (hr₀ : 0 < r₀) :
    cutoffBondi D r a u r₀ = chartMap (uB D r) r '' cutoffNull r a u r₀ := by
  have ha : 0 < a := hu0.trans_lt hua
  ext q
  constructor
  · rintro ⟨t, ht, hq1, hq2⟩
    have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
    have hz : r (t, t) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp htI ⟨le_rfl, htI.2.le⟩)).2.mpr rfl
    have hq_img : q.2 ∈ r '' (fun v => (t, v)) '' Icc t a := by
      rw [← image_comp]
      change q.2 ∈ (fun v => r (t, v)) '' Icc t a
      rw [radius_slice_image hd hDp hv htI]
      exact ⟨by linarith [hq2.1, hz], hq2.2⟩
    rcases hq_img with ⟨_, ⟨v, hvI, rfl⟩, hrv⟩
    refine ⟨(t, v), ⟨mem_deltaP_iff.mpr ⟨ht.1, hvI.1, hvI.2, htI.2⟩, ht.2, by linarith [hq2.1, hrv]⟩,
      Prod.ext hq1.symm hrv⟩
  · rintro ⟨⟨t, v⟩, ⟨hp, htu, hrv⟩, rfl⟩
    obtain ⟨ht0, htv, hva, hta⟩ := mem_deltaP_iff.mp hp
    have hmax : r (t, v) ≤ r (t, a) :=
      (radius_slice_strictMono hd hDp hv ⟨ht0, hta⟩).monotoneOn
        ⟨htv, hva⟩ ⟨hta.le, le_rfl⟩ hva
    exact ⟨t, ⟨ht0, htu⟩, rfl, ⟨hrv, hmax⟩⟩

omit hρ₀ hm ha2 in
lemma cutoffBondi_isCompact {u r₀ : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (hr₀ : 0 < r₀) :
    IsCompact (cutoffBondi D r a u r₀) := by
  have ha : 0 < a := hu0.trans_lt hua
  have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
  have hdp_compact : IsCompact (cutoffNull r a u r₀) := by
    let B0 : Set (ℝ × ℝ) := (Icc 0 u ×ˢ Icc 0 a) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
    have hB0_sub : B0 ⊆ deltaP a := by
      rintro ⟨t, v⟩ ⟨⟨ht, hvI⟩, htv⟩
      exact mem_deltaP_iff.mpr ⟨ht.1, htv, hvI.2, ht.2.trans_lt hua⟩
    have hB0_comp : IsCompact B0 :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
    have hrc_B0 : ContinuousOn r B0 := hrc.mono (hB0_sub.trans hDp)
    have hcn_eq : cutoffNull r a u r₀ = B0 ∩ r ⁻¹' Ici r₀ := by
      ext ⟨t, v⟩
      simp only [B0, cutoffNull, mem_deltaP_iff, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc,
        mem_preimage, mem_Ici]
      constructor
      · rintro ⟨⟨h1, h2, h3, _⟩, htu, hrv⟩
        exact ⟨⟨⟨⟨h1, htu⟩, ⟨h1.trans h2, h3⟩⟩, h2⟩, hrv⟩
      · rintro ⟨⟨⟨⟨h1, htu⟩, ⟨_, h3⟩⟩, h2⟩, hrv⟩
        exact ⟨⟨h1, h2, h3, htu.trans_lt hua⟩, htu, hrv⟩
    have hcl : IsClosed (cutoffNull r a u r₀) := by
      rw [hcn_eq]
      exact hrc_B0.preimage_isClosed_of_isClosed hB0_comp.isClosed isClosed_Ici
    exact hB0_comp.of_isClosed_subset hcl (hcn_eq ▸ inter_subset_left)
  have hsub_cn : cutoffNull r a u r₀ ⊆ deltaP a := fun _ hp => hp.1
  have hch_cont : ContinuousOn (chartMap (uB D r) r) (cutoffNull r a u r₀) := by
    have huBc : ContinuousOn (fun p : ℝ × ℝ => uB D r p.1) (cutoffNull r a u r₀) :=
      (uB_continuous hd hDp hΛ ha.le).comp continuousOn_fst fun p hp =>
        ⟨(mem_deltaP_iff.mp hp.1).1, (mem_deltaP_iff.mp hp.1).2.2.2.le⟩
    have hrc' : ContinuousOn r (cutoffNull r a u r₀) := hrc.mono (hsub_cn.trans hDp)
    exact huBc.prodMk hrc'
  rw [cutoffBondi_eq_image hd hDp hv hu0 hua hr₀]
  exact hdp_compact.image_of_continuousOn hch_cont

omit hΛ hρ₀ hm ha2 in
lemma cutoffBondi_subset_sdiff {u r₀ : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (hr₀ : 0 < r₀) :
    cutoffBondi D r a u r₀ ⊆ BondiS210.bondiImage D r (deltaP a \ centerLine) := by
  rw [cutoffBondi_eq_image hd hDp hv hu0 hua hr₀]
  rintro _ ⟨p, hp, rfl⟩
  refine mem_image_of_mem _ ⟨hp.1, ?_⟩
  intro hcl
  have hz : r p = 0 := (hd.2.2.2.2.2.2.1 p (hDp hp.1)).2.mpr hcl
  linarith [hp.2.2]

omit hΛ hρ₀ hm hDp hv ha2 in
/-- Inverse of `xCut`: time `sCut(x) ∈ [0, u_B(u)]` when the generator from `(0, x)` hits `r = r₀`. -/
noncomputable def sCut (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u r₀ x : ℝ) : ℝ :=
  Function.invFunOn (xCut D r a r₀) (Icc 0 (uB D r u)) x

omit hΛ hρ₀ hm hDp hv ha2 in
/-- Cutoff stopping time along a generator: `sCut(x)` if `x ≤ xCut(u_B(u))`, else `u_B(u)`. -/
noncomputable def stopTime (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u r₀ x : ℝ) : ℝ :=
  if x ≤ xCut D r a r₀ (uB D r u) then sCut D r a u r₀ x else uB D r u

lemma sCut_spec {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    let hu0 : 0 ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
    let sU := uB D r u
    let rCrit := xCut D r a r₀ sU
    xCut D r a r₀ '' Icc 0 sU = Icc r₀ rCrit ∧
    (∀ x ∈ Icc r₀ rCrit,
      sCut D r a u r₀ x ∈ Icc 0 sU ∧
      xCut D r a r₀ (sCut D r a u r₀ x) = x ∧
      generatorRadius hd hDp hv hu0 (sCut D r a u r₀ x) x = r₀) ∧
    (∀ x ∈ Ioc r₀ rCrit, 0 < sCut D r a u r₀ x) ∧
    (∀ x ∈ Ioo r₀ rCrit, sCut D r a u r₀ x < sU) ∧
    StrictMonoOn (sCut D r a u r₀) (Icc r₀ rCrit) ∧
    ContinuousOn (sCut D r a u r₀) (Icc r₀ rCrit) ∧
    (∀ s ∈ Icc 0 sU, sCut D r a u r₀ (xCut D r a r₀ s) = s) := by
  intro hu0 sU rCrit
  have ha : 0 < a := hu_pos.trans hua
  obtain ⟨hx0, hrc_mem, -, hmono_x, hcont_x, hx_eq, -⟩ :=
    xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hsU_pos : 0 < sU := by
    have hz : uB D r 0 = 0 := by simp [uB]
    rw [← hz]
    exact uB_strictMono hd hDp hΛ ha.le ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have himg : xCut D r a r₀ '' Icc 0 sU = Icc r₀ rCrit := by
    have := hcont_x.image_Icc_of_monotoneOn hsU_pos.le hmono_x.monotoneOn
    simpa only [hx0] using this
  have hleft : ∀ s ∈ Icc 0 sU, sCut D r a u r₀ (xCut D r a r₀ s) = s := fun s hs =>
    hmono_x.injOn.leftInvOn_invFunOn hs
  have hcont_s : ContinuousOn (sCut D r a u r₀) (Icc r₀ rCrit) := by
    rw [← himg]
    exact Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc hcont_x hmono_x.injOn
  have hs_mem : ∀ x ∈ Icc r₀ rCrit, sCut D r a u r₀ x ∈ Icc 0 sU := fun x hx => by
    rw [← himg] at hx
    exact Function.invFunOn_mem hx
  have hs_eq : ∀ x ∈ Icc r₀ rCrit, xCut D r a r₀ (sCut D r a u r₀ x) = x := fun x hx => by
    rw [← himg] at hx
    exact Function.invFunOn_eq hx
  have hs_rad : ∀ x ∈ Icc r₀ rCrit,
      generatorRadius hd hDp hv hu0 (sCut D r a u r₀ x) x = r₀ := by
    intro x hx
    have hs := hs_mem x hx
    have hz : uB D r 0 = 0 := by simp [uB]
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua (by rwa [hz])
    have hxt : x = r (0, vCut r a r₀ t) := by
      rw [← hs_eq x hx, ← hts, hx_eq t ht]
    have hv_spec := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ht
    have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
    have hx_sub : x ∈ Icc (r (0, t)) (r (0, a)) := by
      rw [hxt]
      exact ⟨(radius_slice_strictMono hd hDp hv hu0).monotoneOn
        ⟨ht.1, htI.2.le⟩ ⟨ht.1.trans hv_spec.1.1.le, hv_spec.1.2⟩ hv_spec.1.1.le,
        (radius_slice_strictMono hd hDp hv hu0).monotoneOn
        ⟨ht.1.trans hv_spec.1.1.le, hv_spec.1.2⟩ ⟨ha.le, le_rfl⟩ hv_spec.1.2⟩
    have hsi : sliceInverse r 0 a x = vCut r a r₀ t := by
      have h1 := sliceInverse_spec hd hDp hv hu0
        ⟨(slice_radius_nonneg hd hΛ hDp hv hu0 ⟨le_rfl, ha.le⟩ ha (Ico_subset_Icc_self htI)).trans hx_sub.1,
          hx_sub.2⟩
      refine (radius_slice_strictMono hd hDp hv hu0).injOn h1.1
        ⟨ht.1.trans hv_spec.1.1.le, hv_spec.1.2⟩ ?_
      rw [h1.2, hxt]
    rw [← hts, generatorRadius_eq hd hΛ hDp hv hu0 htI hx_sub, hsi, hv_spec.2]
  have hs_mono : StrictMonoOn (sCut D r a u r₀) (Icc r₀ rCrit) := by
    intro x₁ hx1 x₂ hx2 hlt
    by_contra hge
    have hle := not_lt.mp hge
    have hmx := hmono_x.monotoneOn (hs_mem x₂ hx2) (hs_mem x₁ hx1) hle
    rw [hs_eq x₂ hx2, hs_eq x₁ hx1] at hmx
    linarith
  have hs_pos : ∀ x ∈ Ioc r₀ rCrit, 0 < sCut D r a u r₀ x := fun x hx => by
    apply lt_of_le_of_ne (hs_mem x ⟨hx.1.le, hx.2⟩).1
    intro h0
    have := hs_eq x ⟨hx.1.le, hx.2⟩
    rw [← h0, hx0] at this
    exact hx.1.ne this
  have hs_lt : ∀ x ∈ Ioo r₀ rCrit, sCut D r a u r₀ x < sU := fun x hx => by
    apply lt_of_le_of_ne (hs_mem x ⟨hx.1.le, hx.2.le⟩).2
    intro h1
    have := hs_eq x ⟨hx.1.le, hx.2.le⟩
    rw [h1] at this
    exact hx.2.ne this.symm
  exact ⟨himg, fun x hx => ⟨hs_mem x hx, hs_eq x hx, hs_rad x hx⟩,
    hs_pos, hs_lt, hs_mono, hcont_s, hleft⟩

lemma stopTime_continuousOn {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    ContinuousOn (stopTime D r a u r₀) (Icc r₀ (r (0, a))) := by
  have ha : 0 < a := hu_pos.trans hua
  set sU := uB D r u
  set rCrit := xCut D r a r₀ sU
  obtain ⟨hrc_mem, -⟩ := (xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).2
  have hrc_gt : r₀ < rCrit := by
    rcases hrc_mem with ⟨h, _⟩ | h
    · exact h
    · rw [mem_singleton_iff] at h
      have hru_lt : r (u, a) < r (0, a) :=
        radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 le_rfl hu_pos hua.le le_rfl hua
      calc r₀ ≤ r (u, a) := hr₀.2
        _ < r (0, a) := hru_lt
        _ = rCrit := h.symm
  have hrc_le : rCrit ≤ r (0, a) := by
    rcases hrc_mem with ⟨_, h⟩ | h
    · exact h.le
    · rw [mem_singleton_iff] at h; exact h.le
  obtain ⟨-, -, -, -, -, hs_cont, hs_left⟩ := sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hsU_mem : sU ∈ Icc 0 sU := ⟨by
    have hz : uB D r 0 = 0 := by simp [uB]
    rw [← hz]; exact (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos.le,
    le_rfl⟩
  have hc1 : ContinuousOn (stopTime D r a u r₀) (Icc r₀ rCrit) :=
    hs_cont.congr fun x hx => by simp [stopTime, hx.2]
  have hc2 : ContinuousOn (stopTime D r a u r₀) (Icc rCrit (r (0, a))) := by
    refine (continuousOn_const (c := sU)).congr fun x hx => ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · rw [← hs_left sU hsU_mem]; dsimp only [stopTime]; rw [ite_eq_left_iff]; exact fun h => False.elim (h le_rfl)
    · dsimp only [stopTime]; rw [ite_eq_right_iff]; exact fun h => False.elim (hgt.not_ge h)
  rw [← Icc_union_Icc_eq_Icc hrc_gt.le hrc_le]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc

lemma stopTime_cutoff_facts {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    let hu0 : 0 ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
    let sU := uB D r u
    (∀ x ∈ Ioc 0 r₀, ∀ s ∈ Ioc 0 (min (generatorEndTime D r 0 a x) sU),
      (s, generatorRadius hd hDp hv hu0 s x) ∉ cutoffBondi D r a u r₀) ∧
    (∀ x ∈ Ioc r₀ (r (0, a)),
      stopTime D r a u r₀ x ∈ Ioc 0 sU ∧
      stopTime D r a u r₀ x ≤ generatorEndTime D r 0 a x ∧
      (x < r (0, a) → stopTime D r a u r₀ x < generatorEndTime D r 0 a x) ∧
      (∀ s ∈ Icc 0 (stopTime D r a u r₀ x),
        (s, generatorRadius hd hDp hv hu0 s x) ∈ cutoffBondi D r a u r₀) ∧
      (∀ s ∈ Ioc (stopTime D r a u r₀ x) (min (generatorEndTime D r 0 a x) sU),
        (s, generatorRadius hd hDp hv hu0 s x) ∉ cutoffBondi D r a u r₀)) := by
  intro hu0 sU
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hrc0 : r (0, a) > 0 := outer_radius_pos hd hDp hv hu0
  obtain ⟨hx0, hrc_mem, -, -, -, hx_eq, -⟩ := xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  set rCrit := xCut D r a r₀ sU
  have hrc_gt : r₀ < rCrit := by
    rcases hrc_mem with ⟨h, _⟩ | h
    · exact h
    · rw [mem_singleton_iff] at h
      have hru_lt : r (u, a) < r (0, a) :=
        radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 le_rfl hu_pos hua.le le_rfl hua
      linarith [hr₀.2, hru_lt, h]
  have hrc_le : rCrit ≤ r (0, a) := by
    rcases hrc_mem with ⟨_, h⟩ | h
    · exact h.le
    · rw [mem_singleton_iff] at h; exact h.le
  obtain ⟨-, hs_mem, hs_pos, -, -, -, hs_left⟩ := sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hr₀_le_0a : r₀ ≤ r (0, a) := hrc_gt.le.trans hrc_le
  -- Helper: monotonicity of generatorRadius in `t` at `x ∈ Icc 0 (r (0, a))`
  have hgen_anti : ∀ {t₁ t₂ x : ℝ}, 0 ≤ t₁ → t₁ < t₂ → x ∈ Icc 0 (r (0, a)) →
      t₂ ≤ sliceInverse r 0 a x → t₂ < a →
      generatorRadius hd hDp hv hu0 (uB D r t₂) x <
        generatorRadius hd hDp hv hu0 (uB D r t₁) x := by
    intro t₁ t₂ x ht1 ht12 hx ht2v ht2a
    have hV := sliceInverse_spec hd hDp hv hu0 hx
    have h0a := slice_radius_nonneg hd hΛ hDp hv hu0 ⟨le_rfl, ha.le⟩ ha ⟨ht1, (ht12.trans ht2a).le⟩
    have h0a2 := slice_radius_nonneg hd hΛ hDp hv hu0 ⟨le_rfl, ha.le⟩ ha ⟨ht1.trans ht12.le, ht2a.le⟩
    have ht1x : x ∈ Icc (r (0, t₁)) (r (0, a)) := by
      refine ⟨?_, hx.2⟩
      rw [← hV.2]
      exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn
        ⟨ht1, (ht12.trans ht2a).le⟩ hV.1 (ht12.le.trans ht2v)
    have ht2x : x ∈ Icc (r (0, t₂)) (r (0, a)) := by
      refine ⟨?_, hx.2⟩
      rw [← hV.2]
      exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn
        ⟨ht1.trans ht12.le, ht2a.le⟩ hV.1 ht2v
    rw [generatorRadius_eq hd hΛ hDp hv hu0 ⟨ht1, ht12.trans ht2a⟩ ht1x,
      generatorRadius_eq hd hΛ hDp hv hu0 ⟨ht1.trans ht12.le, ht2a⟩ ht2x]
    exact radius_strictAnti_u hΛ hd hρ₀ hm hDp ha2 ht1 ht12 ht2v hV.1.2 ht2a
  refine ⟨?_, ?_⟩
  · intro x hx s hs hmem
    have hxI : x ∈ Icc 0 (r (0, a)) := ⟨hx.1.le, hx.2.trans hr₀_le_0a⟩
    have hV := sliceInverse_spec hd hDp hv hu0 hxI
    have hend : generatorEndTime D r 0 a x = uB D r (sliceInverse r 0 a x) := rfl
    have hmin_lt : min (generatorEndTime D r 0 a x) sU ≤ sU := min_le_right _ _
    have hz_uB : uB D r 0 = 0 := by simp [uB]
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
      (by rw [hz_uB]; exact ⟨hs.1.le, hs.2.trans hmin_lt⟩)
    have ht_pos : 0 < t := by
      apply lt_of_le_of_ne ht.1
      intro h0
      have hz : uB D r 0 = 0 := by simp [uB]
      rw [← h0, hz] at hts
      exact hs.1.ne hts
    have ht_le_v : t ≤ sliceInverse r 0 a x := by
      have hs_end : s ≤ uB D r (sliceInverse r 0 a x) := hs.2.trans (min_le_left _ _)
      rw [← hts] at hs_end
      by_contra hlt
      have := hm_uB hV.1 ⟨ht.1, (ht.2.trans_lt hua).le⟩ (not_le.mp hlt)
      linarith
    have hrho_lt : generatorRadius hd hDp hv hu0 s x < r₀ := by
      have hx0I : x ∈ Icc (r (0, 0)) (r (0, a)) := by
        have hz : r (0, 0) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu0 ⟨le_rfl, ha.le⟩)).2.mpr rfl
        rwa [hz]
      have h0x : generatorRadius hd hDp hv hu0 (uB D r 0) x = x := by
        rw [generatorRadius_eq hd hΛ hDp hv hu0 hu0 hx0I, hV.2]
      rw [← hts]
      exact (hgen_anti le_rfl ht_pos hxI ht_le_v (ht.2.trans_lt hua)).trans_le (by linarith [h0x, hx.2])
    rcases hmem with ⟨t', ht', hst', hr'⟩
    have ht'_eq : t' = t :=
      hm_uB.injOn ⟨ht'.1, ht'.2.trans_lt hua |>.le⟩ ⟨ht.1, ht.2.trans_lt hua |>.le⟩
        (by rw [← hst', hts])
    linarith [hr'.1]
  · intro x hx
    have hxI : x ∈ Icc 0 (r (0, a)) := ⟨hr₀.1.le.trans hx.1.le, hx.2⟩
    have hV := sliceInverse_spec hd hDp hv hu0 hxI
    have hv_pos : 0 < sliceInverse r 0 a x := by
      apply lt_of_le_of_ne hV.1.1
      intro h0
      have hz : r (0, 0) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu0 ⟨le_rfl, ha.le⟩)).2.mpr rfl
      rw [← h0, hz] at hV
      linarith [hr₀.1, hx.1, hV.2]
    set b := stopTime D r a u r₀ x
    have hstop_le : ∀ {x}, x ≤ rCrit → stopTime D r a u r₀ x = sCut D r a u r₀ x := fun h => by
      dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h' => False.elim (h' h)
    have hstop_gt : ∀ {x}, rCrit < x → stopTime D r a u r₀ x = sU := fun h => by
      dsimp only [stopTime]; exact ite_eq_right_iff.mpr fun h' => False.elim (h.not_ge h')
    have hb_mem : b ∈ Ioc 0 sU := by
      by_cases hle : x ≤ rCrit
      · rw [show b = sCut D r a u r₀ x from hstop_le hle]
        exact ⟨hs_pos x ⟨hx.1, hle⟩, (hs_mem x ⟨hx.1.le, hle⟩).1.2⟩
      · rw [show b = sU from hstop_gt (lt_of_not_ge hle)]
        have hz : uB D r 0 = 0 := by simp [uB]
        exact ⟨by rw [← hz]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos, le_rfl⟩
    have hz_uB : uB D r 0 = 0 := by simp [uB]
    obtain ⟨tb, htb, htb_s⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
      (by rw [hz_uB]; exact ⟨hb_mem.1.le, hb_mem.2⟩)
    have htb_pos : 0 < tb := by
      apply lt_of_le_of_ne htb.1
      intro h0
      rw [← h0, hz_uB] at htb_s
      exact hb_mem.1.ne htb_s
    have htb_lt_v : tb < sliceInverse r 0 a x := by
      by_cases hle : x ≤ rCrit
      · have hbs : b = sCut D r a u r₀ x := hstop_le hle
        have hx_eq_b : xCut D r a r₀ b = x := by rw [hbs]; exact (hs_mem x ⟨hx.1.le, hle⟩).2.1
        have hv_cut := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ htb
        have hvc_eq : sliceInverse r 0 a x = vCut r a r₀ tb := by
          refine (radius_slice_strictMono hd hDp hv hu0).injOn hV.1
            ⟨htb.1.trans hv_cut.1.1.le, hv_cut.1.2⟩ ?_
          rw [hV.2, ← hx_eq_b, ← htb_s, hx_eq tb htb]
        rw [hvc_eq]
        exact hv_cut.1.1
      · have hgt : rCrit < x := lt_of_not_ge hle
        have hbs : b = sU := hstop_gt hgt
        have htb_u : tb = u :=
          hm_uB.injOn ⟨htb.1, (htb.2.trans_lt hua).le⟩ ⟨hu_pos.le, hua.le⟩ (htb_s.trans hbs)
        rw [htb_u]
        have hvu := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩
        have hx_gt : r (0, vCut r a r₀ u) < r (0, sliceInverse r 0 a x) := by
          rw [hV.2, ← hx_eq u ⟨hu_pos.le, le_rfl⟩]; exact hgt
        have hv_lt : vCut r a r₀ u < sliceInverse r 0 a x := by
          by_contra hge
          have := (radius_slice_strictMono hd hDp hv hu0).monotoneOn
            hV.1 ⟨hu_pos.le.trans hvu.1.1.le, hvu.1.2⟩ (not_lt.mp hge)
          linarith
        exact hvu.1.1.trans hv_lt
    have hb_lt_end : b < generatorEndTime D r 0 a x := by
      rw [← htb_s]
      exact hm_uB ⟨htb.1, (htb.2.trans_lt hua).le⟩ hV.1 htb_lt_v
    have hrho_b_ge : r₀ ≤ generatorRadius hd hDp hv hu0 b x := by
      by_cases hle : x ≤ rCrit
      · rw [show b = sCut D r a u r₀ x from hstop_le hle, (hs_mem x ⟨hx.1.le, hle⟩).2.2]
      · have hgt : rCrit < x := lt_of_not_ge hle
        have hbs : b = sU := hstop_gt hgt
        have htb_u : tb = u :=
          hm_uB.injOn ⟨htb.1, (htb.2.trans_lt hua).le⟩ ⟨hu_pos.le, hua.le⟩ (htb_s.trans hbs)
        have hbx : x ∈ Icc (r (0, u)) (r (0, a)) := by
          refine ⟨?_, hx.2⟩
          rw [← hV.2]
          exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨hu_pos.le, hua.le⟩ hV.1
            (htb_u ▸ htb_lt_v.le)
        rw [hbs, generatorRadius_eq hd hΛ hDp hv hu0 ⟨hu_pos.le, hua⟩ hbx]
        have hvu := vCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ ⟨hu_pos.le, le_rfl⟩
        have hv_lt : vCut r a r₀ u < sliceInverse r 0 a x := by
          by_contra hge
          have h1 : x ≤ rCrit := by
            change x ≤ xCut D r a r₀ (uB D r u)
            rw [hx_eq u ⟨hu_pos.le, le_rfl⟩, ← hV.2]
            exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn
              hV.1 ⟨hu_pos.le.trans hvu.1.1.le, hvu.1.2⟩ (not_lt.mp hge)
          exact (not_lt.mpr h1) hgt
        exact (hvu.2 ▸ (radius_slice_strictMono hd hDp hv ⟨hu_pos.le, hua⟩
          ⟨hvu.1.1.le, hvu.1.2⟩ ⟨(htb_u ▸ htb_lt_v).le, hV.1.2⟩ hv_lt).le)
    refine ⟨hb_mem, hb_lt_end.le, fun _ => hb_lt_end, ?_, ?_⟩
    · intro s hs
      have hs_sU : s ≤ sU := hs.2.trans hb_mem.2
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
        (by rw [hz_uB]; exact ⟨hs.1, hs_sU⟩)
      have ht_le_tb : t ≤ tb := by
        by_contra hgt
        have := hm_uB ⟨htb.1, (htb.2.trans_lt hua).le⟩ ⟨ht.1, (ht.2.trans_lt hua).le⟩ (not_le.mp hgt)
        linarith [hs.2, hts, htb_s]
      have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
      have hx_t : x ∈ Icc (r (0, t)) (r (0, a)) := by
        refine ⟨?_, hx.2⟩
        rw [← hV.2]
        exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn
          ⟨htI.1, htI.2.le⟩ hV.1 (ht_le_tb.trans htb_lt_v.le)
      have hr_ge : r₀ ≤ generatorRadius hd hDp hv hu0 s x := by
        rcases eq_or_lt_of_le ht_le_tb with rfl | hlt
        · rw [← hts, htb_s]; exact hrho_b_ge
        · rw [← hts]
          exact hrho_b_ge.trans (htb_s ▸ (hgen_anti ht.1 hlt hxI htb_lt_v.le (htb.2.trans_lt hua)).le)
      have hr_le : generatorRadius hd hDp hv hu0 s x ≤ r (t, a) := by
        rw [← hts, generatorRadius_eq hd hΛ hDp hv hu0 htI hx_t]
        exact (radius_slice_strictMono hd hDp hv htI).monotoneOn
          ⟨ht_le_tb.trans htb_lt_v.le, hV.1.2⟩ ⟨htI.2.le, le_rfl⟩ hV.1.2
      exact ⟨t, ht, hts.symm, ⟨hr_ge, hr_le⟩⟩
    · intro s hs hmem
      have hmin_le : min (generatorEndTime D r 0 a x) sU ≤ sU := min_le_right _ _
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
        (by rw [hz_uB]; exact ⟨(hb_mem.1.trans hs.1).le, hs.2.trans hmin_le⟩)
      have hle_crit : x ≤ rCrit := by
        by_contra hgt
        have hbu : b = sU := hstop_gt (lt_of_not_ge hgt)
        linarith [hs.1, hs.2, min_le_right (generatorEndTime D r 0 a x) sU, hbu]
      have hbs : b = sCut D r a u r₀ x := hstop_le hle_crit
      have hrho_b_eq : generatorRadius hd hDp hv hu0 b x = r₀ := by
        rw [hbs]; exact (hs_mem x ⟨hx.1.le, hle_crit⟩).2.2
      have htb_lt_t : tb < t := by
        by_contra hge
        have := hm_uB.monotoneOn ⟨ht.1, (ht.2.trans_lt hua).le⟩ ⟨htb.1, (htb.2.trans_lt hua).le⟩ (not_lt.mp hge)
        linarith [hs.1, hts, htb_s]
      have ht_le_v : t ≤ sliceInverse r 0 a x := by
        have hse : s ≤ uB D r (sliceInverse r 0 a x) := hs.2.trans (min_le_left _ _)
        rw [← hts] at hse
        by_contra hgt
        have := hm_uB hV.1 ⟨ht.1, (ht.2.trans_lt hua).le⟩ (not_le.mp hgt)
        linarith
      have hlt_r₀ : generatorRadius hd hDp hv hu0 s x < r₀ := by
        rw [← hts, ← hrho_b_eq, ← htb_s]
        exact hgen_anti htb.1 htb_lt_t hxI ht_le_v (ht.2.trans_lt hua)
      rcases hmem with ⟨t', ht', hst', hr'⟩
      have ht'_eq : t' = t :=
        hm_uB.injOn ⟨ht'.1, (ht'.2.trans_lt hua).le⟩ ⟨ht.1, (ht.2.trans_lt hua).le⟩
          (by rw [← hst', hts])
      linarith [hr'.1]

end WeightedGeneratorTransport

end CriticalCollapse.Mgh1o297
