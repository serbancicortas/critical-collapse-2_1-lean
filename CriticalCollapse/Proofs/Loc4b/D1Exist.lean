module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.D1Char
public import CriticalCollapse.Proofs.Loc4b.D1Unique

/-!
# GT-CT-D1, existence and regularity ( clauses `k ≥ 1`)

With the characteristic integrals `P_c(ρ,t) = ∫₀^ρ H(σ, t + c(ρ−σ)) dσ` (`c = ±1`),
`F := P₊ + P₋`, `G := P₊ − P₋` and `W(ρ,t) := ½∫₀^ρ F(r,t) dr`:
`∂_ρW = ½F`, `∂_tW = ½G`, `(∂_ρ − c∂_t)P_c = H`, hence `W ∈ C^{k+1}` solves `W_ρρ − W_tt = H`
with `W = W_ρ = 0` and `W_ρρ = H` on `Γ`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Filter Topology Loc4 Abel

variable {D : Set (ℝ × ℝ)}

/-- FTC along a segment `s ↦ x + s v` in `D`, with a `C¹` weight `w`. -/
theorem ftc_seg (hs : UniqueDiffOn ℝ D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D)
    (x v : ℝ × ℝ) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ D) {w w' : ℝ → ℝ}
    (hw : ∀ s, HasDerivAt w (w' s) s) (hw'c : Continuous w') :
    ∫ s in (0 : ℝ)..1, (w' s * g (x + s • v) + w s * fderivWithin ℝ g D (x + s • v) v) =
      w 1 * g (x + v) - w 0 * g x := by
  have hg'c : ContinuousOn (fderivWithin ℝ g D) D := hg.continuousOn_fderivWithin hs le_rfl
  have hderiv : ∀ z ∈ D, HasFDerivWithinAt g (fderivWithin ℝ g D z) D z :=
    fun z hz => ((hg.differentiableOn one_ne_zero) z hz).hasFDerivWithinAt
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcomp : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => w s * g (x + s • v))
      (w' s * g (x + s • v) + w s * fderivWithin ℝ g D (x + s • v) v) (Icc 0 1) s := by
    intro s hs'
    have h1 := (hderiv _ (hseg s hs')).comp_hasDerivWithinAt s (hline s).hasDerivWithinAt
      (fun s hs => hseg s hs)
    have := (hw s).hasDerivWithinAt.fun_mul h1
    simpa [Function.comp_def] using this
  have hcont : ContinuousOn (fun s => w s * g (x + s • v)) (Icc 0 1) :=
    fun s hs' => (hcomp s hs').continuousWithinAt
  have hint : IntervalIntegrable
      (fun s => w' s * g (x + s • v) + w s * fderivWithin ℝ g D (x + s • v) v)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hlc : Continuous fun s : ℝ => x + s • v := by fun_prop
    have hgc : ContinuousOn (fun s : ℝ => g (x + s • v)) (Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp hlc.continuousOn (fun (s : ℝ) hs => hseg s hs)
    have hg'c' : ContinuousOn (fun s : ℝ => fderivWithin ℝ g D (x + s • v) v) (Icc (0 : ℝ) 1) :=
      fun s hs => ((hg'c.comp hlc.continuousOn (fun (s : ℝ) hs => hseg s hs)) s hs).clm_apply
        continuousWithinAt_const
    exact (hw'c.continuousOn.mul hgc).add
      ((continuous_iff_continuousAt.2 fun s => (hw s).continuousAt).continuousOn.mul hg'c')
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
    (fun s hs => ((hcomp s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt) hint
  rw [this]
  simp

/-! ### Characteristic integrals -/

/-- `P_c(ρ,t) = ρ ∫₀¹ H(sρ, t + c(1−s)ρ) ds = ∫₀^ρ H(σ, t + c(ρ−σ)) dσ`. -/
noncomputable def charP (c : ℝ) (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.1 * chI c 1 0 0 H p

theorem hasFDerivWithinAt_charP (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    HasFDerivWithinAt (charP c H)
      (p.1 • ((chI c 1 1 0 (partialU D H) p + chI c (1 * c) 0 1 (partialV D H) p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        chI c 1 0 0 (partialV D H) p • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        chI c 1 0 0 H p • ContinuousLinearMap.fst ℝ ℝ ℝ) D p := by
  have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    hasFDerivWithinAt_fst
  exact h1.mul (hasFDerivWithinAt_chI hD hconv hc hstar hs 1 0 0 hH hp)

theorem partialU_charP (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (charP c H) p = p.1 * (chI c 1 1 0 (partialU D H) p +
      chI c (1 * c) 0 1 (partialV D H) p) + chI c 1 0 0 H p := by
  rw [partialU, (hasFDerivWithinAt_charP hD hconv hc hstar hs hH hp).fderivWithin (hs p hp)]
  simp

theorem partialV_charP (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (charP c H) p = p.1 * chI c 1 0 0 (partialV D H) p := by
  rw [partialV, (hasFDerivWithinAt_charP hD hconv hc hstar hs hH hp).fderivWithin (hs p hp)]
  simp

theorem charMap_eq (c s : ℝ) (p : ℝ × ℝ) :
    charMap c s p = ((0 : ℝ), p.2 + c * p.1) + s • (p.1, -c * p.1) := by
  ext
  · simp [charMap]
  · simp [charMap]; ring

/-- Transport identity `(∂_ρ − c ∂_t) P_c = H` on `D`. -/
theorem charP_transport (hD : IsCompact D) (hconv : Convex ℝ D) {c : ℝ} (hc : |c| ≤ 1)
    (hstar : CharStar c D) (hs : UniqueDiffOn ℝ D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (charP c H) p - c * partialV D (charP c H) p = H p := by
  rw [partialU_charP hD hconv hc hstar hs hH hp, partialV_charP hD hconv hc hstar hs hH hp]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℝ), p.2 + c * p.1) + s • (p.1, -c * p.1) ∈ D :=
    fun s hs' => by rw [← charMap_eq]; exact hstar p hp s hs'
  have hftc := ftc_seg hs hH _ _ hseg (w := fun s => s) (w' := fun _ => 1)
    (fun s => hasDerivAt_id s) continuous_const
  have hend : ((0 : ℝ), p.2 + c * p.1) + (p.1, -c * p.1) = p := by
    ext <;> simp
  simp only [one_mul, zero_mul, sub_zero, hend] at hftc
  rw [← hftc]
  have hgc : ContinuousOn H D := hH.continuousOn
  have hg'c : ContinuousOn (fderivWithin ℝ H D) D := hH.continuousOn_fderivWithin hs le_rfl
  have hUc : ContinuousOn (partialU D H) D := fun z hz =>
    (hg'c z hz).clm_apply continuousWithinAt_const
  have hVc : ContinuousOn (partialV D H) D := fun z hz =>
    (hg'c z hz).clm_apply continuousWithinAt_const
  have I0 := intChI hstar 1 0 0 hgc hp
  have I1 := intChI hstar 1 1 0 hUc hp
  have I2 := intChI hstar (1 * c) 0 1 hVc hp
  have I3 := intChI hstar 1 0 0 hVc hp
  have hpt : ∀ s : ℝ, H (((0 : ℝ), p.2 + c * p.1) + s • (p.1, -c * p.1)) +
      s * fderivWithin ℝ H D (((0 : ℝ), p.2 + c * p.1) + s • (p.1, -c * p.1)) (p.1, -c * p.1) =
      chW 1 0 0 s * H (charMap c s p) + p.1 * (chW 1 1 0 s * partialU D H (charMap c s p)) +
        p.1 * (chW (1 * c) 0 1 s * partialV D H (charMap c s p)) -
        c * p.1 * (chW 1 0 0 s * partialV D H (charMap c s p)) := by
    intro s
    rw [← charMap_eq, fderivWithin_apply_eq]
    simp only [chW]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub ((I0.add (I1.const_mul _)).add (I2.const_mul _))
      (I3.const_mul _),
    intervalIntegral.integral_add (I0.add (I1.const_mul _)) (I2.const_mul _),
    intervalIntegral.integral_add I0 (I1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [chI]
  ring

/-! ### The triangle -/

theorem charStar_sideTriangle (t₀ δ : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    CharStar c (sideTriangle t₀ δ) := by
  intro p hp s hs
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have hm : 0 ≤ (1 - s) * p.1 := mul_nonneg hs1 h1
  have hA : c * (1 - s) * p.1 ≤ (1 - s) * p.1 := by nlinarith
  have hB : -((1 - s) * p.1) ≤ c * (1 - s) * p.1 := by nlinarith
  have hsr : s * p.1 ≤ p.1 := mul_le_of_le_one_left h1 hs.2
  refine ⟨mul_nonneg hs.1 h1, hsr.trans h2, ?_, ?_⟩
  · simp only [charMap]; nlinarith
  · simp only [charMap]; nlinarith

theorem sideTriangle_facts (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (sideTriangle t₀ δ) ∧ Convex ℝ (sideTriangle t₀ δ) ∧
      UniqueDiffOn ℝ (sideTriangle t₀ δ) ∧ RhoStar (sideTriangle t₀ δ) ∧
      sideTriangle t₀ δ ⊆ closure (interior (sideTriangle t₀ δ)) :=
  ⟨isCompact_deltaJ t₀ δ, convex_deltaJ t₀ δ, uniqueDiffOn_deltaJ t₀ hδ, rhoStar_deltaJ t₀ δ,
    subset_closure_interior_deltaJ t₀ hδ⟩

/-! ### The solution `W` -/

/-- `F = P₊ + P₋`. -/
noncomputable def charF (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := charP 1 H p + charP (-1) H p

/-- `G = P₊ − P₋`. -/
noncomputable def charG (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := charP 1 H p - charP (-1) H p

/-- `W(ρ,t) = ½ ρ ∫₀¹ F(sρ,t) ds = ½ ∫₀^ρ F(r,t) dr`. -/
noncomputable def solW (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (1 / 2) * (p.1 * avgI 0 (charF H) p)

end Loc4b
end CriticalCollapse
