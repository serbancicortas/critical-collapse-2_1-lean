module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4.Leibniz
public import CriticalCollapse.Proofs.Loc4b.ProdExp

/-!
# LOC4-PROD, part (P2): from `r` to `R`

`R(ρ,t) := ∫₀¹ ∂_ρ r(sρ,t) ds r ∈ C^{n+1}(Δ_J)` then `R ∈ C^n(Δ_J)` and
`|R|_j ≤ |r|_{j+1}` for `j ≤ n`; reason (L.315): `∂_ρ^a ∂_t^b R = ∫₀¹ s^a (∂_ρ^{a+1} ∂_t^b r)(sρ,t) ds`.

Differentiation under the integral sign is proved here directly for the within-set derivatives
(`partialU`, `partialV` on `D`): `D` compact, convex and star-shaped along `ρ`, using the mean
value inequality on `D ∩ ball` and uniform continuity of `fderivWithin` on the compact `D`.
The ordering `∂_t ∂_ρ r = ∂_ρ ∂_t r` (needed to write `∂_ρ^a∂_t^b ∂_ρ r` as `∂_ρ^{a+1}∂_t^b r`)
comes from Mathlib's symmetry of second within-derivatives on sets with dense interior.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Filter Topology Loc4

variable {D : Set (ℝ × ℝ)}

/-- The `ρ`-scaling `(ρ,t) ↦ (sρ,t)`. -/
def scaleRho (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (s * p.1, p.2)

/-- `D` is star-shaped along `ρ (ρ,t) ∈ Δ_J`, `s ∈ [0,1]` ⇒ `(sρ,t) ∈ Δ_J`). -/
def RhoStar (D : Set (ℝ × ℝ)) : Prop := ∀ p ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, scaleRho s p ∈ D

/-- Weighted ρ-average `I_a[g](ρ,t) := ∫₀¹ s^a g(sρ,t) ds`. -/
noncomputable def avgI (a : ℕ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ a * g (scaleRho s p)

theorem norm_scaleRho_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p q : ℝ × ℝ) :
    ‖scaleRho s q - scaleRho s p‖ ≤ ‖q - p‖ := by
  simp only [scaleRho, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]
  refine max_le_max ?_ le_rfl
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

theorem continuousOn_comp_scale (hstar : RhoStar D) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g D)
    {p : ℝ × ℝ} (hp : p ∈ D) : ContinuousOn (fun s => g (scaleRho s p)) (Icc 0 1) :=
  hg.comp (by unfold scaleRho; fun_prop : Continuous fun s : ℝ => scaleRho s p).continuousOn
    (fun s hs => hstar p hp s hs)

theorem intI (hstar : RhoStar D) (a : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g D) {p : ℝ × ℝ}
    (hp : p ∈ D) : IntervalIntegrable (fun s => s ^ a * g (scaleRho s p)) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (continuous_pow a).continuousOn.mul (continuousOn_comp_scale hstar hg hp)

theorem mem_Icc_of_mem_uIoc {s : ℝ} (hs : s ∈ uIoc (0 : ℝ) 1) : s ∈ Icc (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one] at hs
  exact ⟨hs.1.le, hs.2⟩

theorem norm_pow_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : ℕ) : ‖s ^ a‖ ≤ 1 := by
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact pow_le_one₀ hs.1 hs.2

/-- `|I_a[h]| ≤ M` if `|h| ≤ M` on `D`. -/
theorem abs_avgI_le (hstar : RhoStar D) (a : ℕ) {h : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : ∀ z ∈ D, |h z| ≤ M) {p : ℝ × ℝ} (hp : p ∈ D) : |avgI a h p| ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
    (f := fun s => s ^ a * h (scaleRho s p)) fun s hs => by
      have hs' := mem_Icc_of_mem_uIoc hs
      rw [norm_mul]
      have h2 : ‖h (scaleRho s p)‖ ≤ M := hM _ (hstar p hp s hs')
      calc _ ≤ 1 * M := mul_le_mul (norm_pow_le_one hs' a) h2 (norm_nonneg _) zero_le_one
        _ = M := one_mul _
  simpa [avgI] using this

theorem continuousOn_avgI (hD : IsCompact D) (hstar : RhoStar D) (a : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g D) : ContinuousOn (avgI a g) D := by
  intro p hp
  have huc := hD.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := huc (ε / 2) (by positivity)
  refine ⟨η, hη, fun q hq hqp => ?_⟩
  rw [Real.dist_eq, avgI, avgI, ← intervalIntegral.integral_sub (intI hstar a hg hq)
    (intI hstar a hg hp)]
  have hb : ‖∫ s in (0 : ℝ)..1, (s ^ a * g (scaleRho s q) - s ^ a * g (scaleRho s p))‖ ≤
      (ε / 2) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs' := mem_Icc_of_mem_uIoc hs
    rw [← mul_sub, norm_mul]
    have h2 : ‖g (scaleRho s q) - g (scaleRho s p)‖ ≤ ε / 2 := by
      have := h _ (hstar q hq s hs') _ (hstar p hp s hs') (by
        rw [dist_eq_norm]
        exact (norm_scaleRho_sub hs' p q).trans_lt (by rwa [← dist_eq_norm]))
      rw [← dist_eq_norm]; exact this.le
    calc _ ≤ 1 * (ε / 2) := mul_le_mul (norm_pow_le_one hs' a) h2 (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  rw [Real.norm_eq_abs] at hb
  simp only [sub_zero, abs_one, mul_one] at hb
  linarith

/-- Differentiation under the integral sign, within `D`:
`d I_a[g] = I_{a+1}[∂_ρ g] dρ + I_a[∂_t g] dt`. -/
theorem hasFDerivWithinAt_avgI (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) (a : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ}
    (hp : p ∈ D) :
    HasFDerivWithinAt (avgI a g)
      (avgI (a + 1) (partialU D g) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        avgI a (partialV D g) p • ContinuousLinearMap.snd ℝ ℝ ℝ) D p := by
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
  obtain ⟨η, hη, h⟩ := huc ε hε
  filter_upwards [inter_mem_nhdsWithin D (Metric.ball_mem_nhds p hη)] with q hq
  obtain ⟨hqD, hqball⟩ := hq
  have hqp : ‖q - p‖ < η := by rw [← dist_eq_norm]; exact hqball
  have hpt : ∀ s : ℝ, s ^ a * (g (scaleRho s q) - g (scaleRho s p) -
      fderivWithin ℝ g D (scaleRho s p) (scaleRho s q - scaleRho s p)) =
      s ^ a * g (scaleRho s q) - s ^ a * g (scaleRho s p) -
        (s ^ (a + 1) * partialU D g (scaleRho s p) * (q - p).1 +
          s ^ a * partialV D g (scaleRho s p) * (q - p).2) := by
    intro s
    have hv : scaleRho s q - scaleRho s p =
        (s * (q - p).1) • ((1 : ℝ), (0 : ℝ)) + (q - p).2 • ((0 : ℝ), (1 : ℝ)) := by
      ext
      · simp [scaleRho]; ring
      · simp [scaleRho]
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [partialU, partialV]
    ring
  have I3 := intI hstar (a + 1) hUc hp
  have I4 := intI hstar a hVc hp
  have hid : avgI a g q - avgI a g p -
      (avgI (a + 1) (partialU D g) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        avgI a (partialV D g) p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      ∫ s in (0 : ℝ)..1, s ^ a * (g (scaleRho s q) - g (scaleRho s p) -
        fderivWithin ℝ g D (scaleRho s p) (scaleRho s q - scaleRho s p)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub ((intI hstar a hgc hqD).sub (intI hstar a hgc hp))
        ((I3.mul_const _).add (I4.mul_const _)),
      intervalIntegral.integral_sub (intI hstar a hgc hqD) (intI hstar a hgc hp),
      intervalIntegral.integral_add (I3.mul_const _) (I4.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp only [avgI, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [hid]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖q - p‖)
    fun s hs => ?_).trans (by simp)
  have hs' := mem_Icc_of_mem_uIoc hs
  set sp := scaleRho s p
  set sq := scaleRho s q
  have hspD : sp ∈ D := hstar p hp s hs'
  have hsqD : sq ∈ D := hstar q hqD s hs'
  have hdist : ‖sq - sp‖ ≤ ‖q - p‖ := norm_scaleRho_sub hs' p q
  have hS : Convex ℝ (D ∩ Metric.ball sp η) := hconv.inter (convex_ball _ _)
  have hspS : sp ∈ D ∩ Metric.ball sp η := ⟨hspD, Metric.mem_ball_self hη⟩
  have hsqS : sq ∈ D ∩ Metric.ball sp η :=
    ⟨hsqD, by rw [Metric.mem_ball, dist_eq_norm]; exact hdist.trans_lt hqp⟩
  have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g)
    (f' := fderivWithin ℝ g D) (φ := fderivWithin ℝ g D sp) (C := ε)
    (fun z hz => (hderiv z hz.1).mono inter_subset_left)
    (fun z hz => by
      have := h z hz.1 sp hspD hz.2
      rw [dist_eq_norm] at this; exact this.le) hspS hsqS
  rw [norm_mul]
  calc _ ≤ 1 * (ε * ‖q - p‖) := by
        refine mul_le_mul (norm_pow_le_one hs' a) ?_ (norm_nonneg _) zero_le_one
        exact hmv.trans (mul_le_mul_of_nonneg_left hdist hε.le)
    _ = _ := one_mul _

theorem partialU_avgI (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) (a : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) :
    EqOn (partialU D (avgI a g)) (avgI (a + 1) (partialU D g)) D := by
  intro p hp
  rw [partialU, (hasFDerivWithinAt_avgI hD hconv hstar hs a hg hp).fderivWithin (hs p hp)]
  simp

theorem partialV_avgI (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) (a : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) :
    EqOn (partialV D (avgI a g)) (avgI a (partialV D g)) D := by
  intro p hp
  rw [partialV, (hasFDerivWithinAt_avgI hD hconv hstar hs a hg hp).fderivWithin (hs p hp)]
  simp

/-- `I_a[g] ∈ C^n(D)` for `g ∈ C^n(D)`. -/
theorem contDiffOn_avgI (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) : ∀ (n a : ℕ) {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n g D →
      ContDiffOn ℝ n (avgI a g) D := by
  intro n
  induction n with
  | zero =>
    intro a g hg
    exact contDiffOn_zero.2 (continuousOn_avgI hD hstar a hg.continuousOn)
  | succ n ih =>
    intro a g hg
    have hg1 : ContDiffOn ℝ 1 g D := hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderivWithin hs]
    refine ⟨fun p hp => (hasFDerivWithinAt_avgI hD hconv hstar hs a hg1 hp).differentiableWithinAt,
      by simp, ?_⟩
    have hU : ContDiffOn ℝ n (partialU D g) D := contDiffOn_dirD (e := (1, 0)) hs hg
    have hV : ContDiffOn ℝ n (partialV D g) D := contDiffOn_dirD (e := (0, 1)) hs hg
    have hrhs : ContDiffOn ℝ n (fun p => avgI (a + 1) (partialU D g) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        avgI a (partialV D g) p • ContinuousLinearMap.snd ℝ ℝ ℝ) D :=
      ((ih (a + 1) hU).smul contDiffOn_const).add ((ih a hV).smul contDiffOn_const)
    refine hrhs.congr fun p hp => ?_
    exact (hasFDerivWithinAt_avgI hD hconv hstar hs a hg1 hp).fderivWithin (hs p hp)

theorem partialV_congr {u v : ℝ × ℝ → ℝ} (h : EqOn u v D) : EqOn (partialV D u) (partialV D v) D :=
  fun p hp => by simp only [partialV, fderivWithin_congr' h hp]

theorem partialU_congr {u v : ℝ × ℝ → ℝ} (h : EqOn u v D) : EqOn (partialU D u) (partialU D v) D :=
  fun p hp => by simp only [partialU, fderivWithin_congr' h hp]

theorem iterU_congr (a : ℕ) {u v : ℝ × ℝ → ℝ} (h : EqOn u v D) :
    EqOn ((partialU D)^[a] u) ((partialU D)^[a] v) D :=
  iterate_dirD_congr (e := (1, 0)) a h

theorem iterV_avgI (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) (a : ℕ) : ∀ (β n : ℕ) {g : ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + β : ℕ) g D →
      EqOn ((partialV D)^[β] (avgI a g)) (avgI a ((partialV D)^[β] g)) D := by
  intro β
  induction β with
  | zero => intro n g _; simp [EqOn]
  | succ β ih =>
    intro n g hg
    have hg' : ContDiffOn ℝ ((n + 1) + β : ℕ) g D := by
      rw [show n + 1 + β = n + (β + 1) by omega]; exact hg
    have hVb : ContDiffOn ℝ (n + 1 : ℕ) ((partialV D)^[β] g) D := by
      rw [partialV_eq_dirD]; exact contDiffOn_iterate_dirD hs β (n + 1) hg'
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialV_congr (ih (n + 1) hg') hp]
    exact partialV_avgI hD hconv hstar hs a (hVb.of_le (by exact_mod_cast Nat.le_add_left 1 n)) hp

theorem iterU_avgI (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) : ∀ (α n a : ℕ) {g : ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + α : ℕ) g D →
      EqOn ((partialU D)^[α] (avgI a g)) (avgI (a + α) ((partialU D)^[α] g)) D := by
  intro α
  induction α with
  | zero => intro n a g _; simp [EqOn]
  | succ α ih =>
    intro n a g hg
    have hg' : ContDiffOn ℝ ((n + 1) + α : ℕ) g D := by
      rw [show n + 1 + α = n + (α + 1) by omega]; exact hg
    have hUa : ContDiffOn ℝ (n + 1 : ℕ) ((partialU D)^[α] g) D := by
      rw [partialU_eq_dirD]; exact contDiffOn_iterate_dirD hs α (n + 1) hg'
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialU_congr (ih (n + 1) a hg') hp,
      partialU_avgI hD hconv hstar hs (a + α) (hUa.of_le (by exact_mod_cast Nat.le_add_left 1 n)) hp,
      show a + α + 1 = a + (α + 1) by omega]

/-- Symmetry of the mixed within-derivatives: `∂_t ∂_ρ f = ∂_ρ ∂_t f` on `D` for `f ∈ C²(D)`. -/
theorem partialV_partialU_comm (hs : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D f) p = partialU D (partialV D f) p := by
  have hsym := (hf p hp).isSymmSndFDerivWithinAt (by simp) hs (hcl hp) hp
  have hd : DifferentiableOn ℝ (fderivWithin ℝ f D) D :=
    (hf.fderivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have e1 : fderivWithin ℝ (fun q => fderivWithin ℝ f D q (1, 0)) D p =
      (fderivWithin ℝ (fderivWithin ℝ f D) D p).flip (1, 0) := by
    rw [fderivWithin_clm_apply (hs p hp) (hd p hp) (differentiableWithinAt_const _)]
    simp
  have e2 : fderivWithin ℝ (fun q => fderivWithin ℝ f D q (0, 1)) D p =
      (fderivWithin ℝ (fderivWithin ℝ f D) D p).flip (0, 1) := by
    rw [fderivWithin_clm_apply (hs p hp) (hd p hp) (differentiableWithinAt_const _)]
    simp
  have hU : partialU D f = fun q => fderivWithin ℝ f D q (1, 0) := rfl
  have hV : partialV D f = fun q => fderivWithin ℝ f D q (0, 1) := rfl
  rw [hU, hV, partialV, partialU, e1, e2]
  simp only [ContinuousLinearMap.flip_apply]
  exact hsym _ _

theorem iterV_partialU_comm (hs : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {r : ℝ × ℝ → ℝ} : ∀ b : ℕ, ContDiffOn ℝ (b + 1 : ℕ) r D →
      EqOn ((partialV D)^[b] (partialU D r)) (partialU D ((partialV D)^[b] r)) D := by
  intro b
  induction b with
  | zero => intro _; simp [EqOn]
  | succ b ih =>
    intro hr p hp
    have hVb : ContDiffOn ℝ (2 : ℕ) ((partialV D)^[b] r) D := by
      rw [partialV_eq_dirD]
      exact contDiffOn_iterate_dirD hs b 2 (by rw [show 2 + b = b + 1 + 1 by omega]; exact hr)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialV_congr (ih (hr.of_le (by exact_mod_cast Nat.le_succ _))) hp]
    exact partialV_partialU_comm hs hcl hVb hp

/-- (P2) on a general compact convex `ρ`-star-shaped `D` with dense interior. -/
theorem avgR_regularity_bound (hD : IsCompact D) (hconv : Convex ℝ D) (hstar : RhoStar D)
    (hs : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (n : ℕ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (n + 1 : ℕ) r D) :
    ContDiffOn ℝ n (avgI 0 (partialU D r)) D ∧
      ∀ j ≤ n, ∀ B : ℝ, (∀ a b : ℕ, a + b = j + 1 → ∀ q ∈ D,
        |(partialU D)^[a] ((partialV D)^[b] r) q| ≤ B) →
      ∀ a b : ℕ, a + b = j → ∀ p ∈ D,
        |(partialU D)^[a] ((partialV D)^[b] (avgI 0 (partialU D r))) p| ≤ B := by
  have hUr : ContDiffOn ℝ n (partialU D r) D := contDiffOn_dirD (e := (1, 0)) hs hr
  refine ⟨contDiffOn_avgI hD hconv hstar hs n 0 hUr, ?_⟩
  intro j hj B hB a b hab p hp
  have hUr' : ContDiffOn ℝ (0 + a + b : ℕ) (partialU D r) D :=
    hUr.of_le (by exact_mod_cast (by omega : 0 + a + b ≤ n))
  -- `∂_t^b I_0[∂_ρ r] = I_0[∂_t^b ∂_ρ r]`
  have h1 : EqOn ((partialV D)^[b] (avgI 0 (partialU D r))) (avgI 0 ((partialV D)^[b] (partialU D r))) D :=
    iterV_avgI hD hconv hstar hs 0 b (0 + a) hUr'
  have hVbU : ContDiffOn ℝ (0 + a : ℕ) ((partialV D)^[b] (partialU D r)) D := by
    rw [partialV_eq_dirD]; exact contDiffOn_iterate_dirD hs b (0 + a) hUr'
  have h2 := iterU_avgI hD hconv hstar hs a 0 0 hVbU
  have h3 : EqOn ((partialV D)^[b] (partialU D r)) (partialU D ((partialV D)^[b] r)) D :=
    iterV_partialU_comm hs hcl b (hr.of_le (by exact_mod_cast (by omega : b + 1 ≤ n + 1)))
  rw [iterU_congr a h1 hp, h2 hp]
  refine abs_avgI_le hstar (0 + a) (fun z hz => ?_) hp
  rw [iterU_congr a h3 hz]
  have := hB (a + 1) b (by omega) z hz
  rwa [Function.iterate_succ_apply] at this

/-! ### The triangle `Δ_J` -/

theorem isCompact_deltaJ (t₀ δ : ℝ) : IsCompact (deltaJ t₀ δ) := by
  have hcl : IsClosed (deltaJ t₀ δ) := by
    have : deltaJ t₀ δ = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | p.1 ≤ δ / 2} ∩
        ({p | t₀ + p.1 ≤ p.2} ∩ {p | p.2 ≤ t₀ + δ - p.1})) := by
      ext p; simp [deltaJ]
    rw [this]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (continuous_const.add continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd (continuous_const.sub continuous_fst))))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := δ / 2)).prod
    (isCompact_Icc (a := t₀) (b := t₀ + δ))).of_isClosed_subset hcl ?_
  intro p hp
  simp only [deltaJ, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

theorem rhoStar_deltaJ (t₀ δ : ℝ) : RhoStar (deltaJ t₀ δ) := by
  intro p hp s hs
  simp only [deltaJ, mem_ofPred_eq, scaleRho] at hp ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hsr : s * p.1 ≤ p.1 := mul_le_of_le_one_left h1 hs.2
  have hsr0 : 0 ≤ s * p.1 := mul_nonneg hs.1 h1
  exact ⟨hsr0, hsr.trans h2, by linarith, by linarith⟩

theorem subset_closure_interior_deltaJ (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    deltaJ t₀ δ ⊆ closure (interior (deltaJ t₀ δ)) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1} ∩ {p | p.1 < δ / 2} ∩ {p | t₀ + p.1 < p.2} ∩
    {p | p.2 < t₀ + δ - p.1}
  have hU : IsOpen U := by
    refine (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt (continuous_const.add continuous_fst) continuous_snd)).inter
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))
  have hsub : U ⊆ deltaJ t₀ δ := by
    intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hq : ((δ / 8, t₀ + δ / 2) : ℝ × ℝ) ∈ U := by
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨⟨⟨by positivity, by linarith⟩, by linarith⟩, by linarith⟩
  have hint : (interior (deltaJ t₀ δ)).Nonempty :=
    ⟨_, interior_mono hsub (by rw [hU.interior_eq]; exact hq)⟩
  rw [(convex_deltaJ t₀ δ).closure_interior_eq_closure_of_nonempty_interior hint]
  exact subset_closure

/-- `R(ρ,t) := ∫₀¹ ∂_ρ r(sρ,t) ds` on `Δ_J ∂_ρ` = within-`Δ_J` partial. -/
noncomputable def loc4R (t₀ δ : ℝ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, partialU (deltaJ t₀ δ) r (s * p.1, p.2)

theorem loc4R_eq_avgI (t₀ δ : ℝ) (r : ℝ × ℝ → ℝ) :
    loc4R t₀ δ r = avgI 0 (partialU (deltaJ t₀ δ) r) := by
  funext p; simp [loc4R, avgI, scaleRho]

/-- Graph node LOC4-PROD, part (P2): if `r ∈ C^{n+1}(Δ_J)` (`0 < δ`), then
`R = ∫₀¹ ∂_ρ r(sρ,t) ds ∈ C^n(Δ_J)` and `|R|_j ≤ |r|_{j+1}` for `j ≤ n`: whenever `B` bounds every
`∂_ρ^a ∂_t^b r` with `a+b = j+1` on `Δ_J`, it bounds every `∂_ρ^a ∂_t^b R` with `a+b = j`. -/
theorem loc4Prod_R (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (n + 1 : ℕ) r (deltaJ t₀ δ)) :
    ContDiffOn ℝ n (loc4R t₀ δ r) (deltaJ t₀ δ) ∧
      ∀ j ≤ n, ∀ B : ℝ, (∀ a b : ℕ, a + b = j + 1 → ∀ q ∈ deltaJ t₀ δ,
        |(partialU (deltaJ t₀ δ))^[a] ((partialV (deltaJ t₀ δ))^[b] r) q| ≤ B) →
      ∀ a b : ℕ, a + b = j → ∀ p ∈ deltaJ t₀ δ,
        |(partialU (deltaJ t₀ δ))^[a] ((partialV (deltaJ t₀ δ))^[b] (loc4R t₀ δ r)) p| ≤ B := by
  rw [loc4R_eq_avgI]
  exact avgR_regularity_bound (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ) (rhoStar_deltaJ t₀ δ)
    (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ) n hr

end Loc4b
end CriticalCollapse
