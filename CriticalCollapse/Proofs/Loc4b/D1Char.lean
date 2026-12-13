module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.AvgR

/-!
# Characteristic integrals for GT-CT-D1

`P_c(ρ,t) := ∫₀^ρ H(σ, t + c(ρ−σ)) dσ = ρ ∫₀¹ H(sρ, t + c(1−s)ρ) ds` (`c = ±1`), the integrals of
`H` along the two characteristics through `(ρ,t)`. Within-set differentiation under the integral
sign for the weighted averages `∫₀¹ κ s^a (1−s)^b g(sρ, t + c(1−s)ρ) ds`, and the transport
identity `(∂_ρ − c ∂_t) P_c = H`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Filter Topology Loc4

variable {D : Set (ℝ × ℝ)}

/-- The characteristic map `(ρ,t) ↦ (sρ, t + c(1−s)ρ)`. -/
def charMap (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (s * p.1, p.2 + c * (1 - s) * p.1)

/-- `D` contains the characteristic segments `σ ↦ (σ, t + c(ρ−σ))`, `0 ≤ σ ≤ ρ`. -/
def CharStar (c : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, charMap c s p ∈ D

/-- Weight `κ s^a (1−s)^b`. -/
def chW (κ : ℝ) (a b : ℕ) (s : ℝ) : ℝ := κ * s ^ a * (1 - s) ^ b

/-- Weighted characteristic average `∫₀¹ κ s^a (1−s)^b g(charMap c s p) ds`. -/
noncomputable def chI (c κ : ℝ) (a b : ℕ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, chW κ a b s * g (charMap c s p)

theorem abs_chW_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (κ : ℝ) (a b : ℕ) : |chW κ a b s| ≤ |κ| := by
  unfold chW
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (hs.1 : (0 : ℝ) ≤ s),
    abs_of_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [hs.2])]
  have h1 : s ^ a ≤ 1 := pow_le_one₀ hs.1 hs.2
  have h2 : (1 - s) ^ b ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
  have h3 : 0 ≤ s ^ a := pow_nonneg hs.1 _
  have h4 : 0 ≤ (1 - s) ^ b := pow_nonneg (by linarith [hs.2]) _
  calc |κ| * s ^ a * (1 - s) ^ b ≤ |κ| * 1 * 1 := by gcongr
    _ = |κ| := by ring

theorem continuous_chW (κ : ℝ) (a b : ℕ) : Continuous (chW κ a b) := by
  unfold chW; fun_prop

theorem norm_charMap_sub {c : ℝ} (hc : |c| ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p q : ℝ × ℝ) :
    ‖charMap c s q - charMap c s p‖ ≤ 2 * ‖q - p‖ := by
  have h1 : |(q - p).1| ≤ ‖q - p‖ := by
    have := norm_fst_le (q - p); rwa [Real.norm_eq_abs] at this
  have h2 : |(q - p).2| ≤ ‖q - p‖ := by
    have := norm_snd_le (q - p); rwa [Real.norm_eq_abs] at this
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hs2 : |1 - s| ≤ 1 := by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
  have hn : 0 ≤ ‖q - p‖ := norm_nonneg _
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · simp only [charMap, Prod.fst_sub, Real.norm_eq_abs]
    rw [← mul_sub, abs_mul]
    have : |q.1 - p.1| ≤ ‖q - p‖ := h1
    nlinarith [abs_nonneg s, abs_nonneg (q.1 - p.1)]
  · simp only [charMap, Prod.snd_sub, Real.norm_eq_abs]
    have e : q.2 + c * (1 - s) * q.1 - (p.2 + c * (1 - s) * p.1) =
        (q.2 - p.2) + c * (1 - s) * (q.1 - p.1) := by ring
    rw [e]
    have h1' : |q.1 - p.1| ≤ ‖q - p‖ := h1
    have h2' : |q.2 - p.2| ≤ ‖q - p‖ := h2
    have hcs : |c * (1 - s)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg (1 - s)]
    calc |q.2 - p.2 + c * (1 - s) * (q.1 - p.1)|
        ≤ |q.2 - p.2| + |c * (1 - s)| * |q.1 - p.1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖q - p‖ + 1 * ‖q - p‖ := by
          gcongr
      _ = 2 * ‖q - p‖ := by ring

theorem continuousOn_comp_charMap {c : ℝ} (hstar : CharStar c D) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ContinuousOn (fun s => g (charMap c s p)) (Icc 0 1) :=
  hg.comp (by unfold charMap; fun_prop : Continuous fun s : ℝ => charMap c s p).continuousOn
    (fun s hs => hstar p hp s hs)

theorem intChI {c : ℝ} (hstar : CharStar c D) (κ : ℝ) (a b : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    IntervalIntegrable (fun s => chW κ a b s * g (charMap c s p)) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (continuous_chW κ a b).continuousOn.mul (continuousOn_comp_charMap hstar hg hp)

theorem abs_chI_le {c : ℝ} (hstar : CharStar c D) (κ : ℝ) (a b : ℕ) {h : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : ∀ z ∈ D, |h z| ≤ M) {p : ℝ × ℝ} (hp : p ∈ D) : |chI c κ a b h p| ≤ |κ| * M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := |κ| * M)
    (f := fun s => chW κ a b s * h (charMap c s p)) fun s hs => by
      have hs' := mem_Icc_of_mem_uIoc hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (abs_chW_le hs' κ a b) (hM _ (hstar p hp s hs')) (abs_nonneg _)
        (abs_nonneg _)
  simpa [chI] using this

theorem continuousOn_chI (hD : IsCompact D) {c : ℝ} (hc : |c| ≤ 1) (hstar : CharStar c D)
    (κ : ℝ) (a b : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g D) :
    ContinuousOn (chI c κ a b g) D := by
  intro p hp
  have huc := hD.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK : 0 < |κ| + 1 := by positivity
  obtain ⟨η, hη, h⟩ := huc (ε / (2 * (|κ| + 1))) (by positivity)
  refine ⟨η / 2, by positivity, fun q hq hqp => ?_⟩
  rw [Real.dist_eq, chI, chI, ← intervalIntegral.integral_sub (intChI hstar κ a b hg hq)
    (intChI hstar κ a b hg hp)]
  have hb : ‖∫ s in (0 : ℝ)..1,
      (chW κ a b s * g (charMap c s q) - chW κ a b s * g (charMap c s p))‖ ≤
      (|κ| * (ε / (2 * (|κ| + 1)))) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs' := mem_Icc_of_mem_uIoc hs
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    have h2 : ‖g (charMap c s q) - g (charMap c s p)‖ ≤ ε / (2 * (|κ| + 1)) := by
      have := h _ (hstar q hq s hs') _ (hstar p hp s hs') (by
        rw [dist_eq_norm]
        refine (norm_charMap_sub hc hs' p q).trans_lt ?_
        rw [← dist_eq_norm]; linarith)
      rw [← dist_eq_norm]; exact this.le
    exact mul_le_mul (abs_chW_le hs' κ a b) h2 (norm_nonneg _) (abs_nonneg _)
  rw [Real.norm_eq_abs] at hb
  simp only [sub_zero, abs_one, mul_one] at hb
  have : |κ| * (ε / (2 * (|κ| + 1))) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg κ]
  linarith

/-- Differentiation under the integral sign, within `D`. -/
theorem hasFDerivWithinAt_chI (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) (κ : ℝ) (a b : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    HasFDerivWithinAt (chI c κ a b g)
      ((chI c κ (a + 1) b (partialU D g) p + chI c (κ * c) a (b + 1) (partialV D g) p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        chI c κ a b (partialV D g) p • ContinuousLinearMap.snd ℝ ℝ ℝ) D p := by
  have hg'c : ContinuousOn (fderivWithin ℝ g D) D := hg.continuousOn_fderivWithin hs le_rfl
  have hderiv : ∀ z ∈ D, HasFDerivWithinAt g (fderivWithin ℝ g D z) D z :=
    fun z hz => ((hg.differentiableOn one_ne_zero) z hz).hasFDerivWithinAt
  have hgc : ContinuousOn g D := hg.continuousOn
  have hUc : ContinuousOn (partialU D g) D := fun z hz =>
    (hg'c z hz).clm_apply continuousWithinAt_const
  have hVc : ContinuousOn (partialV D g) D := fun z hz =>
    (hg'c z hz).clm_apply continuousWithinAt_const
  have huc := hD.uniformContinuousOn_of_continuous hg'c
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hK : 0 < |κ| + 1 := by positivity
  set ε' := ε / (2 * (|κ| + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨η, hη, h⟩ := huc ε' hε'0
  filter_upwards [inter_mem_nhdsWithin D (Metric.ball_mem_nhds p (half_pos hη))] with q hq
  obtain ⟨hqD, hqball⟩ := hq
  have hqp : ‖q - p‖ < η / 2 := by rw [← dist_eq_norm]; exact hqball
  have hpt : ∀ s : ℝ, chW κ a b s * (g (charMap c s q) - g (charMap c s p) -
      fderivWithin ℝ g D (charMap c s p) (charMap c s q - charMap c s p)) =
      chW κ a b s * g (charMap c s q) - chW κ a b s * g (charMap c s p) -
        ((chW κ (a + 1) b s * partialU D g (charMap c s p) +
            chW (κ * c) a (b + 1) s * partialV D g (charMap c s p)) * (q - p).1 +
          chW κ a b s * partialV D g (charMap c s p) * (q - p).2) := by
    intro s
    have hv : charMap c s q - charMap c s p =
        (s * (q - p).1) • ((1 : ℝ), (0 : ℝ)) +
          ((q - p).2 + c * (1 - s) * (q - p).1) • ((0 : ℝ), (1 : ℝ)) := by
      ext
      · simp [charMap]; ring
      · simp [charMap]; ring
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [partialU, partialV, chW]
    ring
  have I1 := intChI hstar κ (a + 1) b hUc hp
  have I2 := intChI hstar (κ * c) a (b + 1) hVc hp
  have I3 := intChI hstar κ a b hVc hp
  have hid : chI c κ a b g q - chI c κ a b g p -
      ((chI c κ (a + 1) b (partialU D g) p + chI c (κ * c) a (b + 1) (partialV D g) p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        chI c κ a b (partialV D g) p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      ∫ s in (0 : ℝ)..1, chW κ a b s * (g (charMap c s q) - g (charMap c s p) -
        fderivWithin ℝ g D (charMap c s p) (charMap c s q - charMap c s p)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
        ((intChI hstar κ a b hgc hqD).sub (intChI hstar κ a b hgc hp))
        (((I1.add I2).mul_const _).add (I3.mul_const _)),
      intervalIntegral.integral_sub (intChI hstar κ a b hgc hqD) (intChI hstar κ a b hgc hp),
      intervalIntegral.integral_add ((I1.add I2).mul_const _) (I3.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add I1 I2]
    simp only [chI, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [hid]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖q - p‖)
    fun s hs => ?_).trans (by simp)
  have hs' := mem_Icc_of_mem_uIoc hs
  set sp := charMap c s p
  set sq := charMap c s q
  have hspD : sp ∈ D := hstar p hp s hs'
  have hsqD : sq ∈ D := hstar q hqD s hs'
  have hdist : ‖sq - sp‖ ≤ 2 * ‖q - p‖ := norm_charMap_sub hc hs' p q
  have hS : Convex ℝ (D ∩ Metric.ball sp η) := hconv.inter (convex_ball _ _)
  have hspS : sp ∈ D ∩ Metric.ball sp η := ⟨hspD, Metric.mem_ball_self hη⟩
  have hsqS : sq ∈ D ∩ Metric.ball sp η :=
    ⟨hsqD, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g)
    (f' := fderivWithin ℝ g D) (φ := fderivWithin ℝ g D sp) (C := ε')
    (fun z hz => (hderiv z hz.1).mono inter_subset_left)
    (fun z hz => by
      have := h z hz.1 sp hspD hz.2
      rw [dist_eq_norm] at this; exact this.le) hspS hsqS
  rw [norm_mul, Real.norm_eq_abs]
  have hn : 0 ≤ ‖q - p‖ := norm_nonneg _
  have hfin : |κ| * (ε' * (2 * ‖q - p‖)) ≤ ε * ‖q - p‖ := by
    have : |κ| * (ε' * 2) ≤ ε := by
      rw [hε', mul_comm (ε / _) 2, ← mul_assoc, mul_comm |κ| 2, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg κ]
    nlinarith
  calc _ ≤ |κ| * (ε' * (2 * ‖q - p‖)) := by
        refine mul_le_mul (abs_chW_le hs' κ a b) ?_ (norm_nonneg _) (abs_nonneg _)
        exact hmv.trans (mul_le_mul_of_nonneg_left hdist hε'0.le)
    _ ≤ _ := hfin

theorem partialU_chI (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) (κ : ℝ) (a b : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g D) :
    EqOn (partialU D (chI c κ a b g))
      (fun p => chI c κ (a + 1) b (partialU D g) p + chI c (κ * c) a (b + 1) (partialV D g) p) D := by
  intro p hp
  rw [partialU, (hasFDerivWithinAt_chI hD hconv hc hstar hs κ a b hg hp).fderivWithin (hs p hp)]
  simp

theorem partialV_chI (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) (κ : ℝ) (a b : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g D) :
    EqOn (partialV D (chI c κ a b g)) (chI c κ a b (partialV D g)) D := by
  intro p hp
  rw [partialV, (hasFDerivWithinAt_chI hD hconv hc hstar hs κ a b hg hp).fderivWithin (hs p hp)]
  simp

theorem contDiffOn_chI (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) : ∀ (n : ℕ) (κ : ℝ) (a b : ℕ)
    {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n g D → ContDiffOn ℝ n (chI c κ a b g) D := by
  intro n
  induction n with
  | zero =>
    intro κ a b g hg
    exact contDiffOn_zero.2 (continuousOn_chI hD hc hstar κ a b hg.continuousOn)
  | succ n ih =>
    intro κ a b g hg
    have hg1 : ContDiffOn ℝ 1 g D := hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderivWithin hs]
    refine ⟨fun p hp =>
      (hasFDerivWithinAt_chI hD hconv hc hstar hs κ a b hg1 hp).differentiableWithinAt,
      by simp, ?_⟩
    have hU : ContDiffOn ℝ n (partialU D g) D := contDiffOn_dirD (e := (1, 0)) hs hg
    have hV : ContDiffOn ℝ n (partialV D g) D := contDiffOn_dirD (e := (0, 1)) hs hg
    have hrhs : ContDiffOn ℝ n (fun p =>
        (chI c κ (a + 1) b (partialU D g) p + chI c (κ * c) a (b + 1) (partialV D g) p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        chI c κ a b (partialV D g) p • ContinuousLinearMap.snd ℝ ℝ ℝ) D :=
      (((ih κ (a + 1) b hU).add (ih (κ * c) a (b + 1) hV)).smul contDiffOn_const).add
        ((ih κ a b hV).smul contDiffOn_const)
    refine hrhs.congr fun p hp => ?_
    exact (hasFDerivWithinAt_chI hD hconv hc hstar hs κ a b hg1 hp).fderivWithin (hs p hp)

end Loc4b
end CriticalCollapse
