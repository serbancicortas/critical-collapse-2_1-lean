module

public import CriticalCollapse.Proofs.RiiEps.BackgroundIdentification

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Source L.896-898: the actual Bondi scalar on one fixed-u cone segment,
using the inverse of its area radius. This is the one-dimensional restriction
of the source Bondi coordinate change, with the original physical endpoints. -/
noncomputable def radialSliceData (r phi : ℝ × ℝ → ℝ)
    (u a b rho : ℝ) : ℝ :=
  phi (u,Function.invFunOn (fun V => r (u,V)) (Icc a b) rho)

/-- Graph nodes RIIE1-CIN and RIIE2-CIN (source L.896-898),
domain helper: restricting a classical Ck radial field to a smaller closed
interval preserves every derivative through order k, including endpoints. -/
theorem radial_restriction_jets {a b c d : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hab : a < b) (hcd : c < d) (hsub : Icc a b ⊆ Icc c d)
    (hf : ContDiffOn ℝ k f (Icc c d)) :
    ∀ i : ℕ, i ≤ k → ∀ rho ∈ Icc a b,
      iteratedDerivWithin i f (Icc a b) rho =
        iteratedDerivWithin i f (Icc c d) rho := by
  intro i hi rho hrho
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab)
    (uniqueDiffOn_Icc hcd) (hf.of_le (by exact_mod_cast hi)) hrho]

/-- Graph nodes RIIE1-BGREG and RIIE1-CIN (review C-BG), source inverse
helper: the radial pullback on a restricted coordinate segment agrees with
the whole-cone source datum throughout its physical radial image. -/
theorem radialSliceData_eq_background
    {n : ℕ} {u V0 a b : ℝ} {r phi : ℝ × ℝ → ℝ}
    (hinc : StrictMonoOn (fun V => r (u,V)) (Icc (B0.b0VGamma n u) V0))
    (hsub : Icc a b ⊆ Icc (B0.b0VGamma n u) V0) :
    EqOn (radialSliceData r phi u a b) (backgroundConeData n u V0 r phi)
      ((fun V => r (u,V)) '' Icc a b) := by
  rintro rho ⟨V,hV,rfl⟩
  have hinj : InjOn (fun W => r (u,W)) (Icc a b) := hinc.injOn.mono hsub
  unfold radialSliceData
  rw [hinj.leftInvOn_invFunOn hV,backgroundConeData_at_radius hinc (hsub hV)]

/-- Graph nodes RIIE1-BGREG and RIIE1-CIN (review C-BG), physical-jet
helper: the canonical inverse datum on every smaller cone segment has
exactly the same within-domain jets as the fixed background. Both inverse
functions and both closed radial domains are kept explicit. -/
theorem background_restricted_slice_jets
    {n : ℕ} {u V0 a b : ℝ} {r phi : ℝ × ℝ → ℝ}
    (hab : a < b)
    (hinc : StrictMonoOn (fun V => r (u,V)) (Icc (B0.b0VGamma n u) V0))
    (hsub : Icc a b ⊆ Icc (B0.b0VGamma n u) V0)
    (hcont : ContinuousOn (fun V => r (u,V)) (Icc a b))
    (hrange : (fun V => r (u,V)) '' Icc a b ⊆ Icc 0 (r (u,V0)))
    (hend : 0 < r (u,V0))
    (hf : ContDiffOn ℝ 3 (backgroundConeData n u V0 r phi) (Icc 0 (r (u,V0)))) :
    ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ (fun V => r (u,V)) '' Icc a b,
      iteratedDerivWithin i (radialSliceData r phi u a b)
        ((fun V => r (u,V)) '' Icc a b) rho =
      iteratedDerivWithin i (backgroundConeData n u V0 r phi) (Icc 0 (r (u,V0))) rho := by
  have hmono : StrictMonoOn (fun V => r (u,V)) (Icc a b) := hinc.mono hsub
  have he := hcont.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  have hends : r (u,a) < r (u,b) :=
    hmono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  intro i hi rho hrho
  have heq := iteratedDerivWithin_congr (n := i) (radialSliceData_eq_background (phi := phi) hinc hsub) hrho
  refine heq.trans ?_
  rw [he] at hrho ⊢
  exact radial_restriction_jets hends hend (by rwa [← he]) hf i hi rho hrho

/-- Graph nodes RIIE1-BGREG / RIIE1-CIN / RIIE2-CIN (review C-BG),
seam helper: the two closed radial subintervals have identical jets at
their common seam because each is the restriction of the same C3 field. -/
theorem adjacent_radial_jets {a c b : ℝ} {f : ℝ → ℝ}
    (hac : a < c) (hcb : c < b) (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    ∀ i : ℕ, i ≤ 3 →
      iteratedDerivWithin i f (Icc a c) c = iteratedDerivWithin i f (Icc a b) c ∧
      iteratedDerivWithin i f (Icc c b) c = iteratedDerivWithin i f (Icc a b) c := by
  intro i hi
  exact ⟨radial_restriction_jets hac (hac.trans hcb)
      (fun _ h => ⟨h.1,h.2.trans hcb.le⟩) hf i hi c ⟨hac.le,le_rfl⟩,
    radial_restriction_jets hcb (hac.trans hcb)
      (fun _ h => ⟨hac.le.trans h.1,h.2⟩) hf i hi c ⟨le_rfl,hcb.le⟩⟩

end CriticalCollapse.RiiEps
