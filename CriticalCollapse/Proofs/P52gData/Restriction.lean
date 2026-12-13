module

public import CriticalCollapse.Proofs.Model2.BNC03
public import CriticalCollapse.Proofs.Model2.Restrict
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace CriticalCollapse.P52gData

open Set Filter Topology DoubleNull

/-- (K1–K3): C² fields, positive squared lapse,
and the five equations on the indicated set. The derivatives are the frozen
within-domain operators. No unique-differentiability assumption is included. -/
structure ClassicalSystem (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) : Prop where
  lapseRegular : ContDiffOn ℝ 2 Ω D
  radiusRegular : ContDiffOn ℝ 2 r D
  scalarRegular : ContDiffOn ℝ 2 φ D
  lapsePositive : ∀ p ∈ D, 0 < Ω p
  equations : ∀ p ∈ D,
    2 * r p * partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p ∧
    2 * partialU D (partialV D r) p = Λ * Ω p * r p ∧
    2 * partialU D (partialV D (fun q => Real.log (Ω q))) p =
      -2 * partialU D φ p * partialV D φ p + Λ * Ω p ∧
    partialU D (fun q => (Ω q)⁻¹ * partialU D r q) p =
      -((Ω p)⁻¹ * r p * partialU D φ p ^ 2) ∧
    partialV D (fun q => (Ω q)⁻¹ * partialV D r q) p =
      -((Ω p)⁻¹ * r p * partialV D φ p ^ 2)

/-- Graph node STRIP-UNIQ, restriction helper:
within-domain derivatives on two neighbourhoods agree, including derivatives
of functions that agree on a neighbourhood. No regularity is needed here. -/
theorem stripUniq_partial_germ {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : D ∈ 𝓝 p) (hE : E ∈ 𝓝 p) {f g : ℝ × ℝ → ℝ}
    (hfg : f =ᶠ[𝓝 p] g) :
    partialU D f p = partialU E g p ∧ partialV D f p = partialV E g p := by
  have he : fderivWithin ℝ f D p = fderivWithin ℝ g E p := by
    rw [fderivWithin_of_mem_nhds hD, fderivWithin_of_mem_nhds hE]
    exact hfg.fderiv_eq
  exact ⟨congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) he,
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) he⟩

/-- Graph node STRIP-UNIQ, restriction helper:
the first partials on D and E agree near every interior point of E ⊆ D. -/
theorem stripUniq_first_germs {D E : Set (ℝ × ℝ)} (hsub : E ⊆ D)
    {p : ℝ × ℝ} (hp : p ∈ interior E) (f : ℝ × ℝ → ℝ) :
    partialU D f =ᶠ[𝓝 p] partialU E f ∧
      partialV D f =ᶠ[𝓝 p] partialV E f := by
  have he : ∀ᶠ q in 𝓝 p, q ∈ interior E := isOpen_interior.mem_nhds hp
  constructor <;> filter_upwards [he] with q hq
  · exact (stripUniq_partial_germ
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hq) hsub)
      (mem_interior_iff_mem_nhds.mp hq) (Filter.EventuallyEq.rfl (f := f))).1
  · exact (stripUniq_partial_germ
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hq) hsub)
      (mem_interior_iff_mem_nhds.mp hq) (Filter.EventuallyEq.rfl (f := f))).2

/-- Graph node STRIP-UNIQ: classical C² solutions
restrict to any uniquely differentiable subset E that is contained in the
closure of its interior. Equations are first restricted in the interior,
then extended by continuity, so D needs no geometric premise. -/
theorem ClassicalSystem.restrict {Λ : ℝ} {D E : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (h : ClassicalSystem Λ D Ω r φ)
    (hsub : E ⊆ D) (hE : UniqueDiffOn ℝ E) (hdense : E ⊆ closure (interior E)) :
    ClassicalSystem Λ E Ω r φ := by
  have hΩ := h.lapseRegular.mono hsub
  have hr := h.radiusRegular.mono hsub
  have hφ := h.scalarRegular.mono hsub
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) E :=
    hΩ.log (fun p hp => (h.lapsePositive p (hsub hp)).ne')
  have hinv : ContDiffOn ℝ 2 (fun p => (Ω p)⁻¹) E :=
    hΩ.inv (fun p hp => (h.lapsePositive p (hsub hp)).ne')
  have hU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f E →
      ContDiffOn ℝ 1 (partialU E f) E := fun hf => contDiffOn_partialU (n := 1) hf hE
  have hV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f E →
      ContDiffOn ℝ 1 (partialV E f) E := fun hf => contDiffOn_partialV (n := 1) hf hE
  have hU0 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f E → ContinuousOn (partialU E f) E :=
    fun hf => (contDiffOn_partialU (n := 0) hf hE).continuousOn
  have hV0 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f E → ContinuousOn (partialV E f) E :=
    fun hf => (contDiffOn_partialV (n := 0) hf hE).continuousOn
  let L : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun p =>
    (2*r p*partialU E (partialV E φ) p,
      2*partialU E (partialV E r) p,
      2*partialU E (partialV E (fun q => Real.log (Ω q))) p,
      partialU E (fun q => (Ω q)⁻¹*partialU E r q) p,
      partialV E (fun q => (Ω q)⁻¹*partialV E r q) p)
  let R : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun p =>
    (-(partialU E r p*partialV E φ p)-partialV E r p*partialU E φ p,
      Λ*Ω p*r p,
      -2*partialU E φ p*partialV E φ p+Λ*Ω p,
      -((Ω p)⁻¹*r p*partialU E φ p^2),
      -((Ω p)⁻¹*r p*partialV E φ p^2))
  have hLc : ContinuousOn L E := by
    exact ((continuousOn_const.mul hr.continuousOn).mul (hU0 (hV hφ))).prodMk
      ((continuousOn_const.mul (hU0 (hV hr))).prodMk
        ((continuousOn_const.mul (hU0 (hV hlog))).prodMk
          ((hU0 ((hinv.of_le (by norm_num)).mul (hU hr))).prodMk
            (hV0 ((hinv.of_le (by norm_num)).mul (hV hr))))))
  have hRc : ContinuousOn R E := by
    exact (((hU hr).continuousOn.mul (hV hφ).continuousOn).neg.sub
      ((hV hr).continuousOn.mul (hU hφ).continuousOn)).prodMk
      (((continuousOn_const.mul hΩ.continuousOn).mul hr.continuousOn).prodMk
        ((((continuousOn_const.mul (hU hφ).continuousOn).mul (hV hφ).continuousOn).add
          (continuousOn_const.mul hΩ.continuousOn)).prodMk
          (((hinv.continuousOn.mul hr.continuousOn).mul ((hU hφ).continuousOn.pow 2)).neg.prodMk
            ((hinv.continuousOn.mul hr.continuousOn).mul ((hV hφ).continuousOn.pow 2)).neg)))
  have he : EqOn L R (interior E) := by
    intro p hp
    have hnE : E ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
    have hnD : D ∈ 𝓝 p := mem_of_superset hnE hsub
    have first (f : ℝ × ℝ → ℝ) := stripUniq_first_germs hsub hp f
    have mixed (f : ℝ × ℝ → ℝ) :
        partialU D (partialV D f) p = partialU E (partialV E f) p :=
      (stripUniq_partial_germ hnD hnE (first f).2).1
    have fluxU :
        partialU D (fun q => (Ω q)⁻¹*partialU D r q) p =
          partialU E (fun q => (Ω q)⁻¹*partialU E r q) p := by
      apply (stripUniq_partial_germ hnD hnE ?_).1
      filter_upwards [(first r).1] with q hq
      rw [hq]
    have fluxV :
        partialV D (fun q => (Ω q)⁻¹*partialV D r q) p =
          partialV E (fun q => (Ω q)⁻¹*partialV E r q) p := by
      apply (stripUniq_partial_germ hnD hnE ?_).2
      filter_upwards [(first r).2] with q hq
      rw [hq]
    have hu (f : ℝ × ℝ → ℝ) := (first f).1.self_of_nhds
    have hv (f : ℝ × ℝ → ℝ) := (first f).2.self_of_nhds
    rcases h.equations p (hsub (interior_subset hp)) with ⟨e1,e2,e3,e4,e5⟩
    rw [mixed φ, hu r, hv φ, hv r, hu φ] at e1
    rw [mixed r] at e2
    rw [mixed (fun q => Real.log (Ω q)), hu φ, hv φ] at e3
    rw [fluxU, hu φ] at e4
    rw [fluxV, hv φ] at e5
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 e5)))
  have he' := he.of_subset_closure hLc hRc interior_subset hdense
  refine ⟨hΩ,hr,hφ,fun p hp => h.lapsePositive p (hsub hp),?_⟩
  intro p hp
  have heq := he' hp
  exact ⟨congrArg Prod.fst heq, congrArg (fun z => z.2.1) heq,
    congrArg (fun z => z.2.2.1) heq, congrArg (fun z => z.2.2.2.1) heq,
    congrArg (fun z => z.2.2.2.2) heq⟩

end CriticalCollapse.P52gData
