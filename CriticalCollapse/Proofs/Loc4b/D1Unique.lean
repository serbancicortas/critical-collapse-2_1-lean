module

public import Mathlib
public import CriticalCollapse.Proofs.Abel.DAlembert
public import CriticalCollapse.Proofs.Loc4b.AvgR

/-!
# GT-CT-D1, uniqueness clause (k ≥ 1): uniqueness of `C²(Δ_J)` solutions of
`X_ρρ − X_tt = H` with `X = X_ρ = 0` at `ρ = 0`

Proof (characteristics, equivalent to the energy argument): for `W = X − Y`, the null derivatives
`a = (∂_ρ + ∂_t)W` and `b = (∂_ρ − ∂_t)W` satisfy `(∂_ρ − ∂_t)a = 0`, `(∂_ρ + ∂_t)b = 0`
(the equation and symmetry of mixed within-derivatives), vanish on `Γ` (since `W = ∂_ρW = 0`
there), and every point of `Δ_J` is joined to `Γ` inside `Δ_J` by both characteristics. Hence
`dW = 0` on the convex `Δ_J` and `W ≡ W(0,t₀) = 0`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Loc4 Abel

variable {D : Set (ℝ × ℝ)}

/-- Constancy along a direction: if `f' x v = 0` on the convex `D`, then `f (x + v) = f x`. -/
theorem dir_const (hconv : Convex ℝ D) {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hf : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x) (v : ℝ × ℝ) (hv : ∀ x ∈ D, f' x v = 0)
    {x : ℝ × ℝ} (hx : x ∈ D) (hxv : x + v ∈ D) : f (x + v) = f x := by
  set g : ℝ → ℝ := fun s => f (x + s • v)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ D := by
    intro s hs
    have := hconv hx hxv (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert this using 1
    simp only [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (f' (x + s • v) v) (Icc 0 1) s := by
    intro s hs
    have hline : HasDerivWithinAt (fun s : ℝ => x + s • v) v (Icc 0 1) s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x |>.hasDerivWithinAt
    exact (hf _ (hmaps s hs)).comp_hasDerivWithinAt s hline (fun s hs => hmaps s hs)
  have hc := constant_of_derivWithin_zero (f := g) (a := 0) (b := 1)
    (fun s hs => (hg s hs).differentiableWithinAt)
    (fun s hs => by
      rw [(hg s (Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s (Ico_subset_Icc_self hs))]
      exact hv _ (hmaps s (Ico_subset_Icc_self hs))) 1 ⟨zero_le_one, le_rfl⟩
  simpa [g] using hc

theorem partialU_sub (hs : UniqueDiffOn ℝ D) {u v : ℝ × ℝ → ℝ} (hu : DifferentiableOn ℝ u D)
    (hv : DifferentiableOn ℝ v D) :
    EqOn (partialU D (fun q => u q - v q)) (fun q => partialU D u q - partialU D v q) D := by
  intro p hp
  simp [partialU, fderivWithin_fun_sub (hs p hp) (hu p hp) (hv p hp)]

theorem partialV_sub (hs : UniqueDiffOn ℝ D) {u v : ℝ × ℝ → ℝ} (hu : DifferentiableOn ℝ u D)
    (hv : DifferentiableOn ℝ v D) :
    EqOn (partialV D (fun q => u q - v q)) (fun q => partialV D u q - partialV D v q) D := by
  intro p hp
  simp [partialV, fderivWithin_fun_sub (hs p hp) (hu p hp) (hv p hp)]

/-- `fderivWithin` of a function on `ℝ × ℝ` in terms of the two partials. -/
theorem fderivWithin_apply_eq (f : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    fderivWithin ℝ f D p v = v.1 * partialU D f p + v.2 * partialV D f p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

/-- Homogeneous uniqueness on `Δ_J`. -/
theorem wave_homogeneous_zero {t₀ δ : ℝ} (hδ : 0 < δ) {W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (sideTriangle t₀ δ))
    (heq : ∀ p ∈ sideTriangle t₀ δ, partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) W) p -
      partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) W) p = 0)
    (h0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
      W (0, t) = 0 ∧ partialU (sideTriangle t₀ δ) W (0, t) = 0) :
    ∀ p ∈ sideTriangle t₀ δ, W p = 0 := by
  set D := sideTriangle t₀ δ with hDdef
  have hDJ : D = deltaJ t₀ δ := rfl
  have hs : UniqueDiffOn ℝ D := hDJ ▸ uniqueDiffOn_deltaJ t₀ hδ
  have hconv : Convex ℝ D := hDJ ▸ convex_deltaJ t₀ δ
  have hcl : D ⊆ closure (interior D) := hDJ ▸ subset_closure_interior_deltaJ t₀ hδ
  have hW1 : ContDiffOn ℝ 1 (partialU D W) D :=
    contDiffOn_dirD (e := (1, 0)) (n := 1) hs (by simpa using hW)
  have hW1' : ContDiffOn ℝ 1 (partialV D W) D :=
    contDiffOn_dirD (e := (0, 1)) (n := 1) hs (by simpa using hW)
  have dU : DifferentiableOn ℝ (partialU D W) D := hW1.differentiableOn one_ne_zero
  have dV : DifferentiableOn ℝ (partialV D W) D := hW1'.differentiableOn one_ne_zero
  have dW : DifferentiableOn ℝ W D := hW.differentiableOn two_ne_zero
  have hcomm : ∀ p ∈ D, partialV D (partialU D W) p = partialU D (partialV D W) p :=
    fun p hp => partialV_partialU_comm hs hcl hW hp
  -- `∂_t W = 0` on `Γ`
  have hVΓ : ∀ t : ℝ, ((0 : ℝ), t) ∈ D → partialV D W (0, t) = 0 := by
    intro t ht
    have ht1 : t ∈ Icc t₀ (t₀ + δ) := by
      obtain ⟨_, _, h3, h4⟩ := ht; constructor <;> simp at h3 h4 <;> linarith
    have hmaps : ∀ t' ∈ Icc t₀ (t₀ + δ), ((0 : ℝ), t') ∈ D := by
      intro t' ht'
      exact ⟨le_rfl, by linarith, by simp; linarith [ht'.1], by simp; linarith [ht'.2]⟩
    have hline : HasDerivWithinAt (fun t' : ℝ => ((0 : ℝ), t')) ((0 : ℝ), (1 : ℝ))
        (Icc t₀ (t₀ + δ)) t :=
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    have h1 := ((dW _ ht).hasFDerivWithinAt).comp_hasDerivWithinAt t hline hmaps
    have h2 : HasDerivWithinAt (fun t' : ℝ => W ((0 : ℝ), t')) 0 (Icc t₀ (t₀ + δ)) t :=
      (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun t' ht' => (h0 t' (hmaps t' ht')).1)
        (h0 t ht).1
    have huniq := uniqueDiffOn_Icc (by linarith : t₀ < t₀ + δ) t ht1
    have := huniq.eq_deriv _ h1 h2
    simpa [partialV] using this
  -- the null derivatives
  set a : ℝ × ℝ → ℝ := fun q => partialU D W q + partialV D W q with ha
  set b : ℝ × ℝ → ℝ := fun q => partialU D W q - partialV D W q with hb
  have da : DifferentiableOn ℝ a D := dU.add dV
  have db : DifferentiableOn ℝ b D := dU.sub dV
  have ha' : ∀ x ∈ D, fderivWithin ℝ a D x ((-1 : ℝ), (1 : ℝ)) = 0 := by
    intro x hx
    rw [fderivWithin_apply_eq]
    have e1 : partialU D a x = partialU D (partialU D W) x + partialU D (partialV D W) x := by
      show fderivWithin ℝ (fun q => partialU D W q + partialV D W q) D x (1, 0) = _
      rw [fderivWithin_fun_add (hs x hx) (dU x hx) (dV x hx)]; rfl
    have e2 : partialV D a x = partialV D (partialU D W) x + partialV D (partialV D W) x := by
      show fderivWithin ℝ (fun q => partialU D W q + partialV D W q) D x (0, 1) = _
      rw [fderivWithin_fun_add (hs x hx) (dU x hx) (dV x hx)]; rfl
    rw [e1, e2, hcomm x hx]
    have := heq x hx
    simp only
    linarith
  have hb' : ∀ x ∈ D, fderivWithin ℝ b D x ((-1 : ℝ), (-1 : ℝ)) = 0 := by
    intro x hx
    rw [fderivWithin_apply_eq]
    have e1 : partialU D b x = partialU D (partialU D W) x - partialU D (partialV D W) x := by
      show fderivWithin ℝ (fun q => partialU D W q - partialV D W q) D x (1, 0) = _
      rw [fderivWithin_fun_sub (hs x hx) (dU x hx) (dV x hx)]; rfl
    have e2 : partialV D b x = partialV D (partialU D W) x - partialV D (partialV D W) x := by
      show fderivWithin ℝ (fun q => partialU D W q - partialV D W q) D x (0, 1) = _
      rw [fderivWithin_fun_sub (hs x hx) (dU x hx) (dV x hx)]; rfl
    rw [e1, e2, hcomm x hx]
    have := heq x hx
    simp only
    linarith
  have hazero : ∀ p ∈ D, a p = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hpD : p ∈ D := ⟨h1, h2, h3, h4⟩
    have hend : p + p.1 • ((-1 : ℝ), (1 : ℝ)) = ((0 : ℝ), p.2 + p.1) := by
      ext <;> simp
    have hendD : p + p.1 • ((-1 : ℝ), (1 : ℝ)) ∈ D := by
      rw [hend]; exact ⟨le_rfl, by linarith, by simp; linarith, by simp; linarith⟩
    have := dir_const hconv (fun x hx => (da x hx).hasFDerivWithinAt) _
      (fun x hx => by rw [map_smul, ha' x hx, smul_zero]) hpD hendD
    rw [← this, hend]
    have hΓ : ((0 : ℝ), p.2 + p.1) ∈ D := hend ▸ hendD
    simp only [ha, (h0 _ hΓ).2, hVΓ _ hΓ, add_zero]
  have hbzero : ∀ p ∈ D, b p = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hpD : p ∈ D := ⟨h1, h2, h3, h4⟩
    have hend : p + p.1 • ((-1 : ℝ), (-1 : ℝ)) = ((0 : ℝ), p.2 - p.1) := by
      ext <;> simp; ring
    have hendD : p + p.1 • ((-1 : ℝ), (-1 : ℝ)) ∈ D := by
      rw [hend]; exact ⟨le_rfl, by linarith, by simp; linarith, by simp; linarith⟩
    have := dir_const hconv (fun x hx => (db x hx).hasFDerivWithinAt) _
      (fun x hx => by rw [map_smul, hb' x hx, smul_zero]) hpD hendD
    rw [← this, hend]
    have hΓ : ((0 : ℝ), p.2 - p.1) ∈ D := hend ▸ hendD
    simp only [hb, (h0 _ hΓ).2, hVΓ _ hΓ, sub_zero]
  have hdW : ∀ x ∈ D, fderivWithin ℝ W D x = 0 := by
    intro x hx
    ext
    · have h1 := hazero x hx; have h2 := hbzero x hx
      simp only [ha, hb] at h1 h2
      simp [partialU] at h1 h2 ⊢; linarith
    · have h1 := hazero x hx; have h2 := hbzero x hx
      simp only [ha, hb] at h1 h2
      simp [partialV, partialU] at h1 h2 ⊢; linarith
  intro p hp
  have hbase : ((0 : ℝ), t₀) ∈ D := ⟨le_rfl, by linarith, by simp, by simp; linarith⟩
  rw [hconv.is_const_of_fderivWithin_eq_zero dW hdW hp hbase]
  exact (h0 t₀ hbase).1

/-- Graph node GT-CT-D1 ( clause `k ≥ 1`), uniqueness part:
on `Δ_J` (`0 < δ`), any two `C²(Δ_J)` solutions `X`, `Y` of `X_ρρ − X_tt = H` with
`X = X_ρ = 0` at `ρ = 0` (derivatives within `Δ_J`) coincide on `Δ_J`. In particular
`D[H]` is the unique such solution once it is one. -/
theorem gtCtD1_uniqueness {t₀ δ : ℝ} (hδ : 0 < δ) {H X Y : ℝ × ℝ → ℝ}
    (hX : ContDiffOn ℝ 2 X (sideTriangle t₀ δ)) (hY : ContDiffOn ℝ 2 Y (sideTriangle t₀ δ))
    (hXeq : ∀ p ∈ sideTriangle t₀ δ,
      partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) X) p -
        partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) X) p = H p)
    (hYeq : ∀ p ∈ sideTriangle t₀ δ,
      partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) Y) p -
        partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) Y) p = H p)
    (hX0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
      X (0, t) = 0 ∧ partialU (sideTriangle t₀ δ) X (0, t) = 0)
    (hY0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
      Y (0, t) = 0 ∧ partialU (sideTriangle t₀ δ) Y (0, t) = 0) :
    EqOn X Y (sideTriangle t₀ δ) := by
  set D := sideTriangle t₀ δ with hDdef
  have hDJ : D = deltaJ t₀ δ := rfl
  have hs : UniqueDiffOn ℝ D := hDJ ▸ uniqueDiffOn_deltaJ t₀ hδ
  have dX : DifferentiableOn ℝ X D := hX.differentiableOn two_ne_zero
  have dY : DifferentiableOn ℝ Y D := hY.differentiableOn two_ne_zero
  have dUX : DifferentiableOn ℝ (partialU D X) D :=
    (contDiffOn_dirD (e := (1, 0)) (n := 1) hs (by simpa using hX)).differentiableOn one_ne_zero
  have dUY : DifferentiableOn ℝ (partialU D Y) D :=
    (contDiffOn_dirD (e := (1, 0)) (n := 1) hs (by simpa using hY)).differentiableOn one_ne_zero
  have dVX : DifferentiableOn ℝ (partialV D X) D :=
    (contDiffOn_dirD (e := (0, 1)) (n := 1) hs (by simpa using hX)).differentiableOn one_ne_zero
  have dVY : DifferentiableOn ℝ (partialV D Y) D :=
    (contDiffOn_dirD (e := (0, 1)) (n := 1) hs (by simpa using hY)).differentiableOn one_ne_zero
  have hU := partialU_sub hs dX dY
  have hV := partialV_sub hs dX dY
  have hUU : EqOn (partialU D (partialU D (fun q => X q - Y q)))
      (fun q => partialU D (partialU D X) q - partialU D (partialU D Y) q) D := by
    intro p hp
    rw [partialU_congr hU hp]
    exact partialU_sub hs dUX dUY hp
  have hVV : EqOn (partialV D (partialV D (fun q => X q - Y q)))
      (fun q => partialV D (partialV D X) q - partialV D (partialV D Y) q) D := by
    intro p hp
    rw [partialV_congr hV hp]
    exact partialV_sub hs dVX dVY hp
  have key := wave_homogeneous_zero hδ (W := fun q => X q - Y q) (hX.sub hY)
    (fun p hp => by
      rw [hUU hp, hVV hp]
      have h1 := hXeq p hp; have h2 := hYeq p hp
      simp only at h1 h2 ⊢
      linarith)
    (fun t ht => by
      refine ⟨by simp [(hX0 t ht).1, (hY0 t ht).1], ?_⟩
      rw [hU ht]
      simp [(hX0 t ht).2, (hY0 t ht).2])
  intro p hp
  have := key p hp
  linarith

end Loc4b
end CriticalCollapse
