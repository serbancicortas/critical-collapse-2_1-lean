module

public import CriticalCollapse.Proofs.CtxGs187.GcCone
public import CriticalCollapse.Proofs.CtxSmall.Levels
public import CriticalCollapse.Proofs.Loc4Tame157.Norms

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall CentreExt CextO2 Loc4 Loc4b
open scoped ENNReal

/--,694-700: the diagonal image of the model centre
triangle in local centre-normalised null coordinates. -/
noncomputable def cnNullDomain (r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : Set (ℝ × ℝ) :=
  (fun p => (coneGauge r u₁ ℓ p.1,coneGauge r u₁ ℓ p.2)) ''
    centreTriangle u₁ (u₁+ℓ)

/--,698: the normalised lapse squared transforms by
division by the two first gauge derivatives. It is used on cnNullDomain. -/
noncomputable def cnLapseSquared (Ω r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ × ℝ → ℝ :=
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  let χ := Function.invFunOn Ψ I
  fun p => Ω (χ p.1,χ p.2) /
    (derivWithin Ψ I (χ p.1)*derivWithin Ψ I (χ p.2))

/--,667,698: the barred radius, logarithmic lapse
and scalar in (rho-bar,t-bar) coordinates, exactly the step-0 fields. -/
noncomputable def cnTriple (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (pullbackRhoT (cnField r u₁ ℓ r),
    pullbackRhoT (fun p => Real.log (cnLapseSquared Ω r u₁ ℓ p)),
    pullbackRhoT (cnField r u₁ ℓ φ))

/--,688: Z1 in the centre-normalised gauge, with
within-image derivatives and the barred radial weight. -/
noncomputable def zOneCn (α : ℝ) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ≥0∞ :=
  levelOneSize α (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ)

/--,689: Z2 in the centre-normalised gauge, with
within-image derivatives and the barred radial weight. -/
noncomputable def zTwoCn (α : ℝ) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ≥0∞ :=
  levelTwoSize α (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ)

/--,689: T in the centre-normalised gauge is the
sum of the exact third-radius and second-lapse/scalar sup norms. -/
noncomputable def topCn (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ :=
  Loc4Tame157.topTripleNorm 2 (rhoTDomain (cnNullDomain r u₁ ℓ))
    (cnTriple Ω r φ u₁ ℓ)

/--: the model vertex-cone datum, translated
so x is its distance from the vertex. -/
def modelConeData (φ : ℝ × ℝ → ℝ) (u₁ : ℝ) : ℝ → ℝ :=
  fun x => φ (u₁,u₁+x)

/--,706: d-cn = d composed with the inverse
gauge, translated to vertex zero. Only x in [0,cnConeLength] is used. -/
noncomputable def cnConeData (r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ → ℝ :=
  fun x => φ (u₁,Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x))

/--,690-691: length of the normalised cone interval;
Psi fixes u1, so its other endpoint is Psi(u1+ell). -/
noncomputable def cnConeLength (r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ :=
  coneGauge r u₁ ℓ (u₁+ℓ)-u₁

/--,690-691: the extended weighted quotient
supremum for order n of a cone datum. Infinite seminorms are retained. -/
noncomputable def coneWeightedSize (n : ℕ) (α ℓ : ℝ) (d : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Ioc (0:ℝ) ℓ, ⨆ y ∈ Icc (0:ℝ) ℓ,
    ⨆ (_ : 0 < |x-y| ∧ |x-y| ≤ x/2),
      ENNReal.ofReal (x^(1/2:ℝ)*
        |iteratedDerivWithin n d (Icc 0 ℓ) x-iteratedDerivWithin n d (Icc 0 ℓ) y|/|x-y|^α)

/--,690: the source sum Y1 size on the cone,
using within-interval derivatives and extended suprema. -/
noncomputable def coneYOneSize (α ℓ : ℝ) (d : ℝ → ℝ) : ℝ≥0∞ :=
  ZClass.supNorm1 (Icc 0 ℓ) d +
    ZClass.supNorm1 (Icc 0 ℓ) (derivWithin d (Icc 0 ℓ)) + coneWeightedSize 1 α ℓ d

/--,691:
the Y size is the C2 maximum plus the weighted second-derivative
seminorm. No finiteness-dependent case distinction is used. -/
noncomputable def coneYSize (α ℓ : ℝ) (d : ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ j : Fin 3, ZClass.supNorm1 (Icc 0 ℓ)
    (iteratedDerivWithin j d (Icc 0 ℓ))) + coneWeightedSize 2 α ℓ d

/-- Graph node CTX-GC: the radius and scalar
pullback has the exact source chain identity on the image domain. -/
theorem ctxGc_field_chain {r F : ℝ × ℝ → ℝ} {u₁ ℓ : ℝ}
    (hinj : InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle u₁ (u₁+ℓ)) :
    cnField r u₁ ℓ F (coneGauge r u₁ ℓ p.1,coneGauge r u₁ ℓ p.2) = F p := by
  have h1 : p.1 ∈ Icc u₁ (u₁+ℓ) := ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have h2 : p.2 ∈ Icc u₁ (u₁+ℓ) := ⟨hp.1.trans hp.2.1,hp.2.2⟩
  simp only [cnField,cnInv_coneGauge hinj h1,cnInv_coneGauge hinj h2,Prod.mk.eta]

/-- Graph node CTX-GC (706): d-cn is exactly
the model cone datum at the inverse image; the inverse choice cancels on
Psi(I), including both endpoints. -/
theorem ctxGc_datum_chain {r φ : ℝ × ℝ → ℝ} {u₁ ℓ : ℝ}
    (hinj : InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    cnConeData r φ u₁ ℓ (coneGauge r u₁ ℓ (u₁+x)-u₁) = modelConeData φ u₁ x := by
  have hv : u₁+x ∈ Icc u₁ (u₁+ℓ) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simp only [cnConeData,modelConeData,add_sub_cancel,cnInv_coneGauge hinj hv]

/--: the centre trace in the barred interval,
F-cn(t-bar) = phi-bar(t-bar,t-bar), for the qualitative norm equivalence. -/
noncomputable def cnCentreTrace (r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) : ℝ → ℝ :=
  fun t => cnField r u₁ ℓ φ (t,t)

/-- Graph node CTX-GC(d): the centre trace is
transported by precisely the same inverse gauge as the triangle fields. -/
theorem ctxGc_centre_trace_chain {r φ : ℝ × ℝ → ℝ} {u₁ ℓ : ℝ}
    (hinj : InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
    {t : ℝ} (ht : t ∈ Icc u₁ (u₁+ℓ)) :
    cnCentreTrace r φ u₁ ℓ (coneGauge r u₁ ℓ t) = φ (t,t) := by
  exact ctxGc_field_chain (F := φ) (p := (t,t)) hinj ⟨ht.1,le_rfl,ht.2⟩

end CriticalCollapse.Ctx202
