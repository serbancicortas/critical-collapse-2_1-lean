module

public import CriticalCollapse.Proofs.RiiEps.RadialRestrictions
public import CriticalCollapse.Proofs.Gt36.BondiInverse
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph nodes RIIE1-CIN and RIIE2-CIN (source L.862--864), exact
domain identification: a fixed-u slice of the Bondi image is precisely
the physical radius image of that same slice of the original domain. -/
theorem fixed_u_bondi_image {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} (u : ℝ) :
    fixedUSlice (bondiMap r '' D) u = (fun v => r (u,v)) '' fixedUSlice D u := by
  ext rho
  constructor
  · rintro ⟨⟨x,v⟩,hp,he⟩
    have hx : x = u := congrArg Prod.fst he
    subst x
    exact ⟨v,hp,congrArg Prod.snd he⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(u,v),hv,rfl⟩

/-- Graph nodes RIIE1-CIN and RIIE2-CIN (source L.862--864 and
L.896--898), canonical inverse identification: restricting the actual
2-dimensional Bondi scalar to a closed cone segment gives exactly the
1-dimensional source radius inverse datum. -/
theorem bondi_scalar_slice_eq_radial {D : Set (ℝ × ℝ)}
    {r phi : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hslice : fixedUSlice D u = Icc a b) (hinj : InjOn (bondiMap r) D) :
    EqOn (fun rho => phi (Function.invFunOn (bondiMap r) D (u,rho)))
      (radialSliceData r phi u a b) ((fun v => r (u,v)) '' Icc a b) := by
  have hmem : ∀ v ∈ Icc a b, (u,v) ∈ D := by
    intro v hv
    change v ∈ fixedUSlice D u
    rwa [hslice]
  have hrad : InjOn (fun v => r (u,v)) (Icc a b) := by
    intro x hx y hy he
    exact congrArg Prod.snd (hinj (hmem x hx) (hmem y hy) (Prod.ext rfl he))
  rintro rho ⟨v,hv,rfl⟩
  have hinverse := hinj.leftInvOn_invFunOn (hmem v hv)
  change phi (Function.invFunOn (bondiMap r) D (bondiMap r (u,v))) = _
  rw [hinverse]
  simp only [radialSliceData,hrad.leftInvOn_invFunOn hv]

/-- Graph nodes RIIE1-CIN and RIIE2-CIN. All radial jets
of the actual Bondi scalar coincide with the canonical cone datum on
its actual radius image, including both endpoints. No ambient derivative
or separate derivative matching premise is used. -/
theorem bondi_scalar_slice_radial_jets {D : Set (ℝ × ℝ)}
    {r phi : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hslice : fixedUSlice D u = Icc a b) (hinj : InjOn (bondiMap r) D) :
    ∀ i : ℕ, ∀ rho ∈ (fun v => r (u,v)) '' Icc a b,
      iteratedDerivWithin i (fun s => phi (Function.invFunOn (bondiMap r) D (u,s)))
        (fixedUSlice (bondiMap r '' D) u) rho =
      iteratedDerivWithin i (radialSliceData r phi u a b)
        ((fun v => r (u,v)) '' Icc a b) rho := by
  intro i rho hrho
  rw [fixed_u_bondi_image,hslice]
  exact iteratedDerivWithin_congr (n := i) (bondi_scalar_slice_eq_radial hslice hinj) hrho

end CriticalCollapse.RiiEps
