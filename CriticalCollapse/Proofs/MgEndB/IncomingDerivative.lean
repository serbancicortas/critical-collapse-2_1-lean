module

public import CriticalCollapse.Proofs.Mgi284.H2FullGeometry

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgv242 Mgh2292

/-- MASS-GAP L709: differentiation of a Bondi field along the actual
incoming model-coordinate generator, including its gauge factor. All
Fréchet derivatives are within the full Bondi image. -/
theorem incoming_bondi_derivative {k : ℕ} {Λ R a l b t : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ F : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hl : 0 ≤ l) (hba : b < a) (ht : t ∈ Icc l b)
    (hF : DifferentiableWithinAt ℝ F (bondiImage D r a) (chartMap (uB D r) r (t,b))) :
    HasDerivWithinAt (fun s => F (chartMap (uB D r) r (s,b)))
      (bondiC D r (t,b) * partialU (bondiImage D r a) F (chartMap (uB D r) r (t,b)) +
        partialU D r (t,b) * partialV (bondiImage D r a) F (chartMap (uB D r) r (t,b)))
      (Icc l b) t := by
  have hmem : ∀ s ∈ Icc l b, (s,b) ∈ deltaP a := fun s hs =>
    mem_deltaP_iff.mpr ⟨hl.trans hs.1,hs.2,hba.le,hs.2.trans_lt hba⟩
  have hmap : MapsTo (fun s => chartMap (uB D r) r (s,b)) (Icc l b) (bondiImage D r a) :=
    fun s hs => ⟨(s,b),hmem s hs,rfl⟩
  have ht0 : t ∈ Ico 0 a := ⟨hl.trans ht.1,ht.2.trans_lt hba⟩
  have hc := ((mgBondiGauge hΛ hd ha hDp hv).1 t ht0).1.mono
    (fun s hs => ⟨hl.trans hs.1,hs.2.trans_lt hba⟩ : Icc l b ⊆ Ico 0 a)
  have hr := line_deriv_u (dn_dr hd.2.2.2.2.2.1 (hDp (hmem t ht))) (fun s hs => hDp (hmem s hs))
  have hcurve := hc.prodMk hr
  have hh := hF.hasFDerivWithinAt.comp_hasDerivWithinAt t hcurve hmap
  have he : (2 * partialV D r (t,t),partialU D r (t,b)) =
      (2 * partialV D r (t,t)) • ((1,0) : ℝ × ℝ) + partialU D r (t,b) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [he,map_add,map_smul,map_smul] at hh
  simpa only [partialU,partialV,bondiC,smul_eq_mul,chartMap,Function.comp_def] using hh

end CriticalCollapse.MgEndB
