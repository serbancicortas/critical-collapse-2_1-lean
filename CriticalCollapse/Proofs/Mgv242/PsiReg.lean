module

public import CriticalCollapse.Proofs.Mgv242.QuarticMain

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd ha hDp hv

/-- `∂_r X` is continuous on the Bondi image (`X` is `C¹` up to the centre for a `C²`
development): `∂_r X = ∂_v(∂_vφ/∂_v r)/∂_v r ∘ Φ⁻¹`. -/
lemma bondiX_partialV_continuousOn :
    ContinuousOn (partialV (bondiImage D r a) (bondiX D r φ a)) (bondiImage D r a) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ hd ha hDp hv
  set Ψ := Function.invFunOn (chartMap (uB D r) r) (deltaP a) with hΨdef
  have hmapsΨ : MapsTo Ψ (bondiImage D r a) (deltaP a) :=
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
  set G : ℝ × ℝ → ℝ := fun p' => partialV (deltaP a) φ p' / partialV (deltaP a) r p' with hG
  have hk : 2 ≤ k := hs.1
  have hφ2 : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) φ (deltaP a) :=
    hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
  have hr2 : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) r (deltaP a) :=
    hs.2.2.2.1.of_le (by
      have : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega)
      exact_mod_cast this)
  have hφv : ContDiffOn ℝ 1 (partialV (deltaP a) φ) (deltaP a) :=
    Calc.contDiffOn_partialV hSU hφ2
  have hrv : ContDiffOn ℝ 1 (partialV (deltaP a) r) (deltaP a) :=
    Calc.contDiffOn_partialV hSU hr2
  have hG1 : ContDiffOn ℝ 1 G (deltaP a) :=
    hφv.div hrv (fun p hp => (hAS p hp).2.2.ne')
  have hGv : ContinuousOn (partialV (deltaP a) G) (deltaP a) :=
    (Calc.contDiffOn_partialV (n := 0) hSU (by simpa using hG1)).continuousOn
  have hH : ContinuousOn (fun p' => partialV (deltaP a) G p' / partialV (deltaP a) r p')
      (deltaP a) :=
    hGv.div (hrv.continuousOn) (fun p hp => (hAS p hp).2.2.ne')
  have hXeq : EqOn (bondiX D r φ a) (bondiPullback D r a G) (bondiImage D r a) := by
    rintro _ ⟨p', hp', rfl⟩
    simp only [bondiPullback, left_inv hΛ hd ha hDp hv hp']
    exact val_X hΛ hd ha hDp hv hp'
  have hEq : EqOn (partialV (bondiImage D r a) (bondiX D r φ a))
      (fun q => partialV (deltaP a) G (Ψ q) / partialV (deltaP a) r (Ψ q)) (bondiImage D r a) := by
    rintro _ ⟨p', hp', rfl⟩
    rw [Calc.partialV_congr hXeq (mem_image_of_mem _ hp')]
    have hGd : DifferentiableWithinAt ℝ G (deltaP a) p' :=
      (hG1.differentiableOn (by norm_num)) p' hp'
    rw [(pull_at hΛ hd ha hDp hv hp' hGd).1]
    simp only [hΨdef, left_inv hΛ hd ha hDp hv hp']
  exact (hH.comp hΨ.continuousOn hmapsΨ).congr hEq


/-- `∂_r ψ = (3/2) r^{1/2} X + r^{3/2} ∂_r X` on the Bondi image (MASS-GAP L381-383). -/
lemma bondiPsi_partialV_eq {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) :
    partialV (bondiImage D r a) (bondiPsi D r φ a) q =
      3 / 2 * q.2 ^ (1 / 2 : ℝ) * bondiX D r φ a q +
        q.2 ^ (3 / 2 : ℝ) * partialV (bondiImage D r a) (bondiX D r φ a) q := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hUD := bondiImage_uniqueDiffWithinAt hΛ hd ha hDp hv hp
  have hmem : chartMap (uB D r) r p ∈ bondiImage D r a := mem_image_of_mem _ hp
  have hX := bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hmem
  have hsnd : DifferentiableWithinAt ℝ (fun q' : ℝ × ℝ => q'.2) (bondiImage D r a)
      (chartMap (uB D r) r p) := differentiableWithinAt_snd
  have hrp : DifferentiableWithinAt ℝ (fun q' : ℝ × ℝ => q'.2 ^ (3 / 2 : ℝ))
      (bondiImage D r a) (chartMap (uB D r) r p) :=
    hsnd.rpow_const (Or.inr (by norm_num))
  have e1 : partialV (bondiImage D r a) (fun q' : ℝ × ℝ => q'.2) (chartMap (uB D r) r p) = 1 := by
    rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt (L := ContinuousLinearMap.snd ℝ ℝ ℝ)
      (hasFDerivWithinAt_snd) hUD]
    simp
  have hder : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ))
      (3 / 2 * (chartMap (uB D r) r p).2 ^ (3 / 2 - 1 : ℝ)) (chartMap (uB D r) r p).2 :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have e2 : partialV (bondiImage D r a) (fun q' : ℝ × ℝ => q'.2 ^ (3 / 2 : ℝ))
      (chartMap (uB D r) r p) = 3 / 2 * (chartMap (uB D r) r p).2 ^ (1 / 2 : ℝ) := by
    have := partialV_comp_real (h := fun x : ℝ => x ^ (3 / 2 : ℝ)) (f := fun q' : ℝ × ℝ => q'.2)
      hUD hder hsnd
    rw [e1] at this
    norm_num at this
    exact this
  have := DoubleNull.partialV_mul hUD hrp hX
  unfold bondiPsi
  rw [this, e2]

/-- `∂_r ψ` is continuous on the Bondi image. -/
lemma bondiPsi_partialV_continuousOn :
    ContinuousOn (partialV (bondiImage D r a) (bondiPsi D r φ a)) (bondiImage D r a) := by
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hX' := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have c1 : Continuous fun q : ℝ × ℝ => q.2 ^ (1 / 2 : ℝ) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_snd
  have c2 : Continuous fun q : ℝ × ℝ => q.2 ^ (3 / 2 : ℝ) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_snd
  have hc : ContinuousOn (fun q : ℝ × ℝ => 3 / 2 * q.2 ^ (1 / 2 : ℝ) * bondiX D r φ a q +
      q.2 ^ (3 / 2 : ℝ) * partialV (bondiImage D r a) (bondiX D r φ a) q) (bondiImage D r a) :=
    ((continuousOn_const.mul c1.continuousOn).mul hXc).add (c2.continuousOn.mul hX')
  exact hc.congr (fun q hq => bondiPsi_partialV_eq hΛ hd ha hDp hv hq)

end
end CriticalCollapse.Mgv242
