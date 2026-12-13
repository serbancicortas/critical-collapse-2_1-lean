module

public import CriticalCollapse.Proofs.BnChainB.ConeDatumIdentification
public import CriticalCollapse.Proofs.LocPos.DataMass
public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.Ident.DvMass

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set DoubleNull

private theorem coneMass_contDiffOn {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R d D Ω r φ) :
    ContDiffOn ℝ 1 (hawkingMass Λ D Ω r) D := by
  have hs := h.2.2.2.2.2.1
  have hk := hs.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hΩ : ContDiffOn ℝ 1 Ω D := hs.2.2.1.of_le (by norm_cast; omega)
  have hΩi : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹) D :=
    hΩ.inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hu : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU hr2 hs.2.1
  have hv : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV hr2 hs.2.1
  unfold hawkingMass
  fun_prop

/-- Graph node BN-04/route-mgthm (148–149):
the inverses defining the forward datum and the physical BN-03 datum
are taken on the same closed source cone. One inverts the radius and
the other inverts twice the radius. They give the same scalar data on
the full closed area interval. -/
theorem bn04_forwardDatum_eqOn_scaledInitialScalar
    {n : ℕ} {V₀ ε : ℝ} {r φ : ℝ × ℝ → ℝ} (hV₀ : 0 < V₀)
    (hr : ContinuousOn (fun V => r (Elem.uEps ε,V)) (CextO.forwardConeInterval n V₀ ε))
    (hzero : r (Elem.uEps ε,B0.b0VGamma n (Elem.uEps ε)) = 0)
    (hinj : InjOn (fun V => r (Elem.uEps ε,V)) (CextO.forwardConeInterval n V₀ ε)) :
    EqOn (CextO.forwardDatum n r φ V₀ ε)
      (fun ρ => (1-ε)*B0ChainB.initialScalar n (Elem.uEps ε) V₀ r φ ρ)
      (Icc 0 (CextO.forwardRadius r V₀ ε)) := by
  apply bn04_forwardDatum_eqOn hV₀ hr hzero
  let I := CextO.forwardConeInterval n V₀ ε
  have hscaled : InjOn (B0x287.gaugeF (Elem.uEps ε) r) I := by
    intro V hV W hW heq
    apply hinj hV hW
    change 2 * r (Elem.uEps ε,V) = 2 * r (Elem.uEps ε,W) at heq
    linarith
  intro V hV
  unfold B0ChainB.initialScalar
  have hinverse := hscaled.leftInvOn_invFunOn hV
  change Function.invFunOn (B0x287.gaugeF (Elem.uEps ε) r) I
    (B0x287.gaugeF (Elem.uEps ε) r V) = V at hinverse
  change (1-ε)*φ (Elem.uEps ε,Function.invFunOn (B0x287.gaugeF (Elem.uEps ε) r) I
    (B0x287.gaugeF (Elem.uEps ε) r V)) = (1-ε)*φ (Elem.uEps ε,V)
  rw [hinverse]


/-- Graph node BN-04/route-mgthm (148–149):
two developments of the same area data on the closed interval have the same
physical cone mass and outgoing partial there, including both endpoints.
Their data functions may differ outside the cone's radial interval. -/
theorem bn04_coneMass_transfer {j k : ℕ} {Λ R : ℝ} {d₁ d₂ : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd₁ : ContDiffOn ℝ 3 d₁ (Icc 0 R))
    (hdata : EqOn d₁ d₂ (Icc 0 R))
    (h₁ : IsDevelopment j Λ R d₁ D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k Λ R d₂ D₂ Ω₂ r₂ φ₂) :
    EqOn (fun v => hawkingMass Λ D₁ Ω₁ r₁ (0,v))
      (fun v => hawkingMass Λ D₂ Ω₂ r₂ (0,v)) (Icc 0 (2*R)) ∧
    EqOn (fun v => partialV D₁ (hawkingMass Λ D₁ Ω₁ r₁) (0,v))
      (fun v => partialV D₂ (hawkingMass Λ D₂ Ω₂ r₂) (0,v)) (Icc 0 (2*R)) := by
  have hd₂ := hd₁.congr (fun x hx => (hdata hx).symm)
  have hmass : EqOn (fun v => hawkingMass Λ D₁ Ω₁ r₁ (0,v))
      (fun v => hawkingMass Λ D₂ Ω₂ r₂ (0,v)) (Icc 0 (2*R)) := by
    intro v hv
    have hρ : v/2 ∈ Icc 0 R := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact (LocPos.mgDataMass hΛ hd₁ h₁ hv).2.2.trans
      (((bn04_dataMass_eqOn hdata (v/2) hρ).2.2).trans
        (LocPos.mgDataMass hΛ hd₂ h₂ hv).2.2.symm)
  refine ⟨hmass, ?_⟩
  intro v hv
  have hI := uniqueDiffOn_Icc (show (0:ℝ) < 2*R by linarith [h₁.1]) v hv
  have htrace₁ := Gt06b.gt06_partialV_eq_derivWithin_trace hI
    (coneMass_contDiffOn h₁) hv (fun s hs => h₁.2.2.2.2.1 ⟨rfl,hs⟩)
  have htrace₂ := Gt06b.gt06_partialV_eq_derivWithin_trace hI
    (coneMass_contDiffOn h₂) hv (fun s hs => h₂.2.2.2.2.1 ⟨rfl,hs⟩)
  dsimp only
  rw [htrace₁, htrace₂]
  exact derivWithin_congr hmass (hmass hv)

/-- Graph node BN-04/route-mgthm (148–149):
the closed initial cone mass is nondecreasing for every classical C2
development. The sign of the incoming radius derivative follows from the
landed cone formula. -/
theorem bn04_coneMass_monotone {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R d D Ω r φ) :
    (∀ v ∈ Icc 0 (2*R), 0 ≤ partialV D (hawkingMass Λ D Ω r) (0,v)) ∧
    MonotoneOn (fun v => hawkingMass Λ D Ω r (0,v)) (Icc 0 (2*R)) := by
  have hs := h.2.2.2.2.2.1
  have hseg : MapsTo (fun v : ℝ => ((0:ℝ),v)) (Icc 0 (2*R)) D :=
    fun _ hv => h.2.2.2.2.1 ⟨rfl,hv⟩
  have hΩdata (ρ : ℝ) : 0 ≤ Elem.dataOmega2 R d ρ := Real.exp_nonneg _
  have hsign : ∀ v ∈ Icc 0 (2*R), 0 ≤ partialV D (hawkingMass Λ D Ω r) (0,v) := by
    intro v hv
    have hp := hseg hv
    rw [Ident.gt01_hawkingMass_dv hs hp (mem_closure_interior_of_isDevelopment h hp)]
    have hI : 0 ≤ ∫ s in (0:ℝ)..(v/2), Elem.dataOmega2 R d s * s := by
      apply intervalIntegral.integral_nonneg (by linarith [hv.1])
      intro s hs'
      exact mul_nonneg (hΩdata s) hs'.1
    have hu : partialU D r (0,v) ≤ 0 := by
      rw [LocPos.mgDataMass_conePartialU hΛ h hv]
      linarith only [mul_nonneg (abs_nonneg Λ) hI]
    have hΩ := inv_nonneg.mpr (hs.2.2.2.2.2.1 _ hp).le
    have hfirst : 0 ≤ -4 * (Ω (0,v))⁻¹ * partialU D r (0,v) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hΩ) hu
    exact mul_nonneg (mul_nonneg hfirst (h.2.2.2.2.2.2.1 _ hp).1) (sq_nonneg _)
  refine ⟨hsign, ?_⟩
  have hm := coneMass_contDiffOn h
  have hc := hm.comp (contDiffOn_const.prodMk contDiffOn_id) hseg
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
    (fun v hv => (((hc v (interior_subset hv)).differentiableWithinAt
      (by norm_num)).hasDerivWithinAt).mono interior_subset)
    (fun v hv => by
      change 0 ≤ derivWithin (fun s => hawkingMass Λ D Ω r (0,s)) (Icc 0 (2*R)) v
      rw [← Gt06b.gt06_partialV_eq_derivWithin_trace
        (uniqueDiffOn_Icc (by linarith [h.1]) v (interior_subset hv))
        hm (interior_subset hv) hseg]
      exact hsign v (interior_subset hv))

/-- Graph node BN-04/route-mgthm (148–149):
transfer all BN-03 clauses from a reference development to another
development of the same cone data. The parameterization is the original
background V-coordinate on the exterior segment; its range lies in
the area-gauge cone. The physical and original-coordinate derivatives
are interpreted on their respective closed domains. -/
theorem bn04_fullConeMass_transfer
    {j k n : ℕ} {Λ R V₀ ε C : ℝ} {d₁ d₂ trace : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd₁ : ContDiffOn ℝ 3 d₁ (Icc 0 R))
    (hdata : EqOn d₁ d₂ (Icc 0 R))
    (h₁ : IsDevelopment j Λ R d₁ D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k Λ R d₂ D₂ Ω₂ r₂ φ₂)
    (htrace : MapsTo trace (Icc 0 V₀) (Icc 0 (2*R))) :
    let m₁ := fun v => hawkingMass Λ D₁ Ω₁ r₁ (0,v)
    let m₂ := fun v => hawkingMass Λ D₂ Ω₂ r₂ (0,v)
    ((∀ V ∈ Icc 0 V₀, ∃ e : ℝ, |e| ≤ C*ε ∧
      m₁ (trace V)-1 =
        |Λ| * |Elem.uEps ε|^2*(-8/(Elem.b0c n^2+2)+1/4+e) ∧ m₁ (trace V) < 1) ∧
     (∀ v ∈ Icc 0 (2*R), 0 ≤ partialV D₁ (hawkingMass Λ D₁ Ω₁ r₁) (0,v)) ∧
     MonotoneOn m₁ (Icc 0 (2*R)) ∧
     (∀ p ∈ initialCone R, hawkingMass Λ D₁ Ω₁ r₁ p < 1) ∧
     MonotoneOn (m₁ ∘ trace) (Icc 0 V₀) ∧
     (∀ V ∈ Icc 0 V₀, 0 ≤ derivWithin (m₁ ∘ trace) (Icc 0 V₀) V)) →
    (∀ V ∈ Icc 0 V₀, ∃ e : ℝ, |e| ≤ C*ε ∧
      m₂ (trace V)-1 =
        |Λ| * |Elem.uEps ε|^2*(-8/(Elem.b0c n^2+2)+1/4+e) ∧ m₂ (trace V) < 1) ∧
    (∀ v ∈ Icc 0 (2*R), 0 ≤ partialV D₂ (hawkingMass Λ D₂ Ω₂ r₂) (0,v)) ∧
    MonotoneOn m₂ (Icc 0 (2*R)) ∧
    (∀ p ∈ initialCone R, hawkingMass Λ D₂ Ω₂ r₂ p < 1) ∧
    MonotoneOn (m₂ ∘ trace) (Icc 0 V₀) ∧
    (∀ V ∈ Icc 0 V₀, 0 ≤ derivWithin (m₂ ∘ trace) (Icc 0 V₀) V) := by
  intro m₁ m₂ hReference
  obtain ⟨hm, hpartial⟩ := bn04_coneMass_transfer hΛ hd₁ hdata h₁ h₂
  obtain ⟨hexp, hsign, hmono, hgap, horig, hdorig⟩ := hReference
  have heq : EqOn m₁ m₂ (Icc 0 (2*R)) := hm
  have heqOrig : EqOn (m₁ ∘ trace) (m₂ ∘ trace) (Icc 0 V₀) :=
    fun _ hV => heq (htrace hV)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    rw [← heq (htrace hV)]
    exact hexp V hV
  · intro v hv
    have he := hpartial hv
    dsimp only at he
    rw [← he]
    exact hsign v hv
  · intro v hv w hw hvw
    rw [← heq hv, ← heq hw]
    exact hmono hv hw hvw
  · intro p hp
    obtain ⟨x,v⟩ := p
    change x = 0 ∧ v ∈ Icc 0 (2*R) at hp
    obtain ⟨rfl,hv⟩ := hp
    change m₂ v < 1
    rw [← heq hv]
    exact hgap (0,v) ⟨rfl,hv⟩
  · intro V hV W hW hVW
    rw [← heqOrig hV, ← heqOrig hW]
    exact horig hV hW hVW
  · intro V hV
    rw [← derivWithin_congr heqOrig (heqOrig hV)]
    exact hdorig V hV

/-- Graph node BN-04/route-mgthm (148–149):
an expansion computed for the intrinsic area-data mass gives the physical
mass clauses on every development of those data. Model-cone monotonicity
comes from the field equations, and monotonicity and the within-interval
derivative on the original exterior segment follow by composition. -/
theorem bn04_coneMass_of_dataExpansion
    {k n : ℕ} {Λ R V₀ ε C : ℝ} {d trace : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hV₀ : 0 ≤ V₀)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (h : IsDevelopment k Λ R d D Ω r φ)
    (htrace : MapsTo trace (Icc 0 V₀) (Icc 0 (2*R)))
    (htraceMono : MonotoneOn trace (Icc 0 V₀))
    (hendpoint : trace V₀ = 2*R)
    (hexpansion : ∀ V ∈ Icc 0 V₀, ∃ e : ℝ, |e| ≤ C*ε ∧
      Elem.dataMass Λ R d (trace V/2)-1 =
        |Λ| * |Elem.uEps ε|^2*(-8/(Elem.b0c n^2+2)+1/4+e) ∧
      Elem.dataMass Λ R d (trace V/2) < 1) :
    let m := fun v => hawkingMass Λ D Ω r (0,v)
    (∀ V ∈ Icc 0 V₀, ∃ e : ℝ, |e| ≤ C*ε ∧
      m (trace V)-1 =
        |Λ| * |Elem.uEps ε|^2*(-8/(Elem.b0c n^2+2)+1/4+e) ∧ m (trace V) < 1) ∧
    (∀ v ∈ Icc 0 (2*R), 0 ≤ partialV D (hawkingMass Λ D Ω r) (0,v)) ∧
    MonotoneOn m (Icc 0 (2*R)) ∧
    (∀ p ∈ initialCone R, hawkingMass Λ D Ω r p < 1) ∧
    MonotoneOn (m ∘ trace) (Icc 0 V₀) ∧
    ∀ V ∈ Icc 0 V₀, 0 ≤ derivWithin (m ∘ trace) (Icc 0 V₀) V := by
  intro m
  have hcalc : ∀ V ∈ Icc 0 V₀, ∃ e : ℝ, |e| ≤ C*ε ∧
      m (trace V)-1 =
        |Λ| * |Elem.uEps ε|^2*(-8/(Elem.b0c n^2+2)+1/4+e) ∧ m (trace V) < 1 := by
    intro V hV
    change ∃ e : ℝ, |e| ≤ C*ε ∧ hawkingMass Λ D Ω r (0,trace V)-1 =
      |Λ| * |Elem.uEps ε|^2*(-8/(Elem.b0c n^2+2)+1/4+e) ∧
      hawkingMass Λ D Ω r (0,trace V) < 1
    rw [(LocPos.mgDataMass hΛ hd h (htrace hV)).2.2]
    exact hexpansion V hV
  obtain ⟨hsign, hmono⟩ := bn04_coneMass_monotone hΛ h
  have horig := hmono.comp htraceMono htrace
  obtain ⟨e, he, hformula, hbound⟩ := hcalc V₀ ⟨hV₀,le_rfl⟩
  rw [hendpoint] at hbound
  refine ⟨hcalc, hsign, hmono, ?_, horig, fun _ _ => horig.derivWithin_nonneg⟩
  intro p hp
  obtain ⟨x,v⟩ := p
  change x = 0 ∧ v ∈ Icc 0 (2*R) at hp
  obtain ⟨rfl,hv⟩ := hp
  exact (hmono hv ⟨by linarith [h.1],le_rfl⟩ hv.2).trans_lt hbound

end CriticalCollapse.BnChainB
