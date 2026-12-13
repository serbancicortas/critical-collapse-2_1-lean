module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# GT-02: divergence form, null energy identities, sideways energy identity

Graph node GT-02, stated for the frozen
within-domain partials `partialU D`, `partialV D`.
-/

namespace CriticalCollapse
namespace DoubleNull

open Set

/-- The time derivative `∂_t = ∂_u + ∂_v` for `t = (u+v)/2`
(arXiv v1 L.893), built from the frozen within-domain partials. -/
noncomputable def partialT (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU D f p + partialV D f p

/-- The radial derivative `∂_ρ = ∂_v − ∂_u` for `ρ = (v−u)/2`
(arXiv v1 L.893), built from the frozen within-domain partials. -/
noncomputable def partialRho (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV D f p - partialU D f p

/-- The degenerate wave operator `L_r φ := 2r ∂_u∂_vφ + ∂_u r ∂_vφ + ∂_v r ∂_uφ`
(paper (wave φ) L.765). -/
noncomputable def degWaveOp (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * r p * partialU D (partialV D φ) p + partialU D r p * partialV D φ p +
    partialV D r p * partialU D φ p

/-- The operator `L̃φ := φ_ρρ − φ_tt + (r_ρ/r) φ_ρ − (r_t/r) φ_t`
( GT-02(a), L.131; its vanishing is paper (rho t 1), L.836).
It is meaningful where `r ≠ 0`. -/
noncomputable def tildeWaveOp (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho D (partialRho D φ) p - partialT D (partialT D φ) p +
    partialRho D r p / r p * partialRho D φ p - partialT D r p / r p * partialT D φ p

lemma partialT_def (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    partialT D f = fun q => partialU D f q + partialV D f q := rfl

lemma partialRho_def (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    partialRho D f = fun q => partialV D f q - partialU D f q := rfl

/-- The frozen form of the wave equation for `φ` in `IsDoubleNullSolution` is `L_r φ = 0`
. -/
lemma waveEqPhi_iff_degWaveOp (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (2 * r p * partialU D (partialV D φ) p =
        -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) ↔
      degWaveOp D r φ p = 0 := by
  unfold degWaveOp
  constructor <;> intro h <;> linarith

section Identities

variable {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- Expansion of the second `t`/`ρ` derivatives in null partials, for a `C^2` function. -/
private lemma second_expansions (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hφ : ContDiffOn ℝ 2 φ D) :
    partialT D (partialT D φ) p =
        partialU D (partialU D φ) p + partialU D (partialV D φ) p +
          (partialV D (partialU D φ) p + partialV D (partialV D φ) p) ∧
    partialRho D (partialRho D φ) p =
        partialV D (partialV D φ) p - partialV D (partialU D φ) p -
          (partialU D (partialV D φ) p - partialU D (partialU D φ) p) ∧
    partialRho D (partialT D φ) p =
        partialV D (partialU D φ) p + partialV D (partialV D φ) p -
          (partialU D (partialU D φ) p + partialU D (partialV D φ) p) ∧
    partialT D (partialRho D φ) p =
        partialU D (partialV D φ) p - partialU D (partialU D φ) p +
          (partialV D (partialV D φ) p - partialV D (partialU D φ) p) := by
  have hu := differentiableWithinAt_partialU hφ hD hp
  have hv := differentiableWithinAt_partialV hφ hD hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialT, partialT_def, partialU_add (hD p hp) hu hv, partialV_add (hD p hp) hu hv]
  · rw [partialRho, partialRho_def, partialU_sub (hD p hp) hv hu, partialV_sub (hD p hp) hv hu]
  · rw [partialRho, partialT_def, partialU_add (hD p hp) hu hv, partialV_add (hD p hp) hu hv]
  · rw [partialT, partialRho_def, partialU_sub (hD p hp) hv hu, partialV_sub (hD p hp) hv hu]

/-- GT-02(a), first identity: `L_r φ = ∂_u(r ∂_vφ) + ∂_v(r ∂_uφ)`. -/
lemma degWaveOp_eq_divergence (hD : UniqueDiffOn ℝ D) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    degWaveOp D r φ p =
      partialU D (fun q => r q * partialV D φ q) p + partialV D (fun q => r q * partialU D φ q) p := by
  have hr1 := differentiableWithinAt_of_contDiffOn hr (by norm_num) hp
  have hu := differentiableWithinAt_partialU hφ hD hp
  have hv := differentiableWithinAt_partialV hφ hD hp
  rw [partialU_mul (hD p hp) hr1 hv, partialV_mul (hD p hp) hr1 hu,
    ← partialU_partialV_comm hφ hD hp hpi, degWaveOp]
  ring

/-- `∂_t(r φ_t) − ∂_ρ(r φ_ρ) = 2 L_r φ` (the computation behind GT-02(a), third clause). -/
lemma partialT_sub_partialRho_eq (hD : UniqueDiffOn ℝ D) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    partialT D (fun q => r q * partialT D φ q) p - partialRho D (fun q => r q * partialRho D φ q) p
      = 2 * degWaveOp D r φ p := by
  have hr1 := differentiableWithinAt_of_contDiffOn hr (by norm_num) hp
  have hu := differentiableWithinAt_partialU hφ hD hp
  have hv := differentiableWithinAt_partialV hφ hD hp
  have ht : DifferentiableWithinAt ℝ (partialT D φ) D p := hu.add hv
  have hρ : DifferentiableWithinAt ℝ (partialRho D φ) D p := hv.sub hu
  have hc := partialU_partialV_comm hφ hD hp hpi
  rw [partialT, partialRho]
  rw [partialU_mul (hD p hp) hr1 ht, partialV_mul (hD p hp) hr1 ht,
    partialU_mul (hD p hp) hr1 hρ, partialV_mul (hD p hp) hr1 hρ, partialT_def, partialRho_def,
    partialU_add (hD p hp) hu hv, partialV_add (hD p hp) hu hv,
    partialU_sub (hD p hp) hv hu, partialV_sub (hD p hp) hv hu, degWaveOp, hc]
  ring

/-- GT-02(a), second identity: `L_r φ = −(r/2) L̃φ` where `r ≠ 0`. -/
lemma degWaveOp_eq_tilde (hD : UniqueDiffOn ℝ D) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (hφ : ContDiffOn ℝ 2 φ D) (hr0 : r p ≠ 0) :
    degWaveOp D r φ p = -(r p / 2) * tildeWaveOp D r φ p := by
  obtain ⟨h1, h2, -, -⟩ := second_expansions hD hp hφ
  have hc := partialU_partialV_comm hφ hD hp hpi
  rw [tildeWaveOp, h1, h2, degWaveOp, hc]
  simp only [partialT, partialRho]
  field_simp
  ring

/-- GT-02(b), first null energy identity:
`∂_u(r(∂_vφ)²) = −∂_v r ∂_uφ ∂_vφ + ∂_vφ · L_rφ`. -/
lemma nullEnergy_u (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hr : ContDiffOn ℝ 2 r D)
    (hφ : ContDiffOn ℝ 2 φ D) :
    partialU D (fun q => r q * partialV D φ q ^ 2) p =
      -(partialV D r p * partialU D φ p * partialV D φ p) +
        partialV D φ p * degWaveOp D r φ p := by
  have hr1 := differentiableWithinAt_of_contDiffOn hr (by norm_num) hp
  have hv := differentiableWithinAt_partialV hφ hD hp
  have hv2 : DifferentiableWithinAt ℝ (fun q => partialV D φ q ^ 2) D p := by fun_prop
  rw [partialU_mul (hD p hp) hr1 hv2, partialU_sq (hD p hp) hv, degWaveOp]
  ring

/-- GT-02(b), second null energy identity:
`∂_v(r(∂_uφ)²) = −∂_u r ∂_uφ ∂_vφ + ∂_uφ · L_rφ`. -/
lemma nullEnergy_v (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    partialV D (fun q => r q * partialU D φ q ^ 2) p =
      -(partialU D r p * partialU D φ p * partialV D φ p) +
        partialU D φ p * degWaveOp D r φ p := by
  have hr1 := differentiableWithinAt_of_contDiffOn hr (by norm_num) hp
  have hu := differentiableWithinAt_partialU hφ hD hp
  have hu2 : DifferentiableWithinAt ℝ (fun q => partialU D φ q ^ 2) D p := by fun_prop
  rw [partialV_mul (hD p hp) hr1 hu2, partialV_sq (hD p hp) hu, degWaveOp,
    partialU_partialV_comm hφ hD hp hpi]
  ring

/-- GT-02(c), sideways energy identity:
`∂_ρ(φ_ρ² + φ_t²) − 2∂_t(φ_tφ_ρ) + 2(r_ρ/r)φ_ρ² − 2(r_t/r)φ_tφ_ρ = 2φ_ρ L̃φ`. -/
lemma sidewaysEnergy (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hφ : ContDiffOn ℝ 2 φ D) :
    partialRho D (fun q => partialRho D φ q ^ 2 + partialT D φ q ^ 2) p
        - 2 * partialT D (fun q => partialT D φ q * partialRho D φ q) p
        + 2 * (partialRho D r p / r p) * partialRho D φ p ^ 2
        - 2 * (partialT D r p / r p) * partialT D φ p * partialRho D φ p =
      2 * partialRho D φ p * tildeWaveOp D r φ p := by
  have hu := differentiableWithinAt_partialU hφ hD hp
  have hv := differentiableWithinAt_partialV hφ hD hp
  have ht : DifferentiableWithinAt ℝ (partialT D φ) D p := hu.add hv
  have hρ : DifferentiableWithinAt ℝ (partialRho D φ) D p := hv.sub hu
  obtain ⟨h1, h2, h3, h4⟩ := second_expansions hD hp hφ
  have hc := partialU_partialV_comm hφ hD hp hpi
  have eρ : partialRho D (fun q => partialRho D φ q ^ 2 + partialT D φ q ^ 2) p =
      2 * partialRho D φ p * partialRho D (partialRho D φ) p +
        2 * partialT D φ p * partialRho D (partialT D φ) p := by
    have hρ2 : DifferentiableWithinAt ℝ (fun q => partialRho D φ q ^ 2) D p := by fun_prop
    have ht2 : DifferentiableWithinAt ℝ (fun q => partialT D φ q ^ 2) D p := by fun_prop
    rw [partialRho, partialV_add (hD p hp) hρ2 ht2, partialU_add (hD p hp) hρ2 ht2,
      partialV_sq (hD p hp) hρ, partialV_sq (hD p hp) ht, partialU_sq (hD p hp) hρ,
      partialU_sq (hD p hp) ht]
    simp only [partialT, partialRho]
    ring
  have et : partialT D (fun q => partialT D φ q * partialRho D φ q) p =
      partialT D (partialT D φ) p * partialRho D φ p +
        partialT D φ p * partialT D (partialRho D φ) p := by
    rw [partialT, partialU_mul (hD p hp) ht hρ, partialV_mul (hD p hp) ht hρ]
    simp only [partialT, partialRho]
    ring
  rw [eρ, et, tildeWaveOp, h1, h2, h3, h4, hc]
  ring

end Identities

/-- Graph node GT-02: for `C^2` functions `r`, `φ` on a
domain `D` with unique derivatives, at every point `p ∈ D` accumulated by interior points of `D`:
(a) `L_r φ = ∂_u(r∂_vφ) + ∂_v(r∂_uφ)`; where `r ≠ 0`, `L_r φ = −(r/2) L̃φ`; `L_r φ = 0` iff
`∂_ρ(rφ_ρ) = ∂_t(rφ_t)`, and where `r ≠ 0` iff `L̃φ = 0` (paper (rho t 1)); the wave equation for
`φ` in the frozen form of `IsDoubleNullSolution` holds iff `∂_ρ(rφ_ρ) = ∂_t(rφ_t)`;
(b) `∂_u(r(∂_vφ)²) = −∂_v r ∂_uφ ∂_vφ + ∂_vφ L_rφ`, `∂_v(r(∂_uφ)²) = −∂_u r ∂_uφ ∂_vφ + ∂_uφ L_rφ`,
and if `L_rφ = 0` their sum is `−∂_t r ∂_uφ ∂_vφ`;
(c) `∂_ρ(φ_ρ² + φ_t²) − 2∂_t(φ_tφ_ρ) + 2(r_ρ/r)φ_ρ² − 2(r_t/r)φ_tφ_ρ = 2φ_ρ L̃φ`. -/
theorem gt02_divergenceEnergyIdentities {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    -- (a)
    (degWaveOp D r φ p =
        partialU D (fun q => r q * partialV D φ q) p +
          partialV D (fun q => r q * partialU D φ q) p) ∧
    (r p ≠ 0 → degWaveOp D r φ p = -(r p / 2) * tildeWaveOp D r φ p) ∧
    (degWaveOp D r φ p = 0 ↔
        partialRho D (fun q => r q * partialRho D φ q) p =
          partialT D (fun q => r q * partialT D φ q) p) ∧
    (r p ≠ 0 → (degWaveOp D r φ p = 0 ↔ tildeWaveOp D r φ p = 0)) ∧
    ((2 * r p * partialU D (partialV D φ) p =
        -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) ↔
      partialRho D (fun q => r q * partialRho D φ q) p =
        partialT D (fun q => r q * partialT D φ q) p) ∧
    -- (b)
    (partialU D (fun q => r q * partialV D φ q ^ 2) p =
        -(partialV D r p * partialU D φ p * partialV D φ p) +
          partialV D φ p * degWaveOp D r φ p) ∧
    (partialV D (fun q => r q * partialU D φ q ^ 2) p =
        -(partialU D r p * partialU D φ p * partialV D φ p) +
          partialU D φ p * degWaveOp D r φ p) ∧
    (degWaveOp D r φ p = 0 →
        partialU D (fun q => r q * partialV D φ q ^ 2) p +
            partialV D (fun q => r q * partialU D φ q ^ 2) p =
          -(partialT D r p * partialU D φ p * partialV D φ p)) ∧
    -- (c)
    (partialRho D (fun q => partialRho D φ q ^ 2 + partialT D φ q ^ 2) p
        - 2 * partialT D (fun q => partialT D φ q * partialRho D φ q) p
        + 2 * (partialRho D r p / r p) * partialRho D φ p ^ 2
        - 2 * (partialT D r p / r p) * partialT D φ p * partialRho D φ p =
      2 * partialRho D φ p * tildeWaveOp D r φ p) := by
  have hT := partialT_sub_partialRho_eq hD hp hpi hr hφ
  refine ⟨degWaveOp_eq_divergence hD hp hpi hr hφ, fun h0 => degWaveOp_eq_tilde hD hp hpi hφ h0,
    ?_, ?_, ?_, nullEnergy_u hD hp hr hφ, nullEnergy_v hD hp hpi hr hφ, ?_,
    sidewaysEnergy hD hp hpi hφ⟩
  · constructor
    · intro h; rw [h] at hT; linarith
    · intro h; rw [h] at hT; linarith
  · intro h0
    rw [degWaveOp_eq_tilde hD hp hpi hφ h0]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd (by linarith : r p = 0) h0
      · exact h
    · intro h; rw [h, mul_zero]
  · rw [waveEqPhi_iff_degWaveOp]
    constructor
    · intro h; rw [h] at hT; linarith
    · intro h; rw [h] at hT; linarith
  · intro h0
    rw [nullEnergy_u hD hp hr hφ, nullEnergy_v hD hp hpi hr hφ, h0, partialT]
    ring

/-- Every point of a relatively open subset `D = U ∩ T` of the closed model triangle
`T = domainOfDependence rIn` (`rIn > 0`) is accumulated by interior points of `D`. This discharges
the hypothesis `p ∈ closure (interior D)` of GT-02 on the domain of any development. -/
lemma mem_closure_interior_of_relOpen {rIn : ℝ} (hrIn : 0 < rIn) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U ∩ domainOfDependence rIn) :
    p ∈ closure (interior (U ∩ domainOfDependence rIn)) := by
  have hconv : Convex ℝ (domainOfDependence rIn) := by
    intro x hx y hy a b ha hb hab
    simp only [domainOfDependence, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hint : (interior (domainOfDependence rIn)).Nonempty := by
    refine ⟨(rIn / 2, rIn), ?_⟩
    have hsub : {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 2 * rIn} ⊆ domainOfDependence rIn :=
      fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 2 * rIn} := by
      apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
      exact (isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
    exact interior_maximal hsub hopen ⟨by linarith, by linarith, by linarith⟩
  have hcl : closure (interior (domainOfDependence rIn)) = closure (domainOfDependence rIn) :=
    hconv.closure_interior_eq_closure_of_nonempty_interior hint
  have h1 : p ∈ U ∩ closure (interior (domainOfDependence rIn)) := by
    rw [hcl]; exact ⟨hp.1, subset_closure hp.2⟩
  have h2 := hU.inter_closure h1
  refine closure_mono ?_ h2
  rw [interior_inter, hU.interior_eq]

/-- On the domain of a development, every point is accumulated by interior points, so GT-02
applies at every point of `D`. -/
lemma mem_closure_interior_of_isDevelopment {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) : p ∈ closure (interior D) := by
  obtain ⟨hrIn, -, ⟨U, hU, hDU⟩, -⟩ := h
  rw [hDU] at hp ⊢
  exact mem_closure_interior_of_relOpen hrIn hU hp

end DoubleNull
end CriticalCollapse
