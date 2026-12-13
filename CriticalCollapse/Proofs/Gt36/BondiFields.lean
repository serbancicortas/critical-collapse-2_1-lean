module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse.Gt36

open Set Calc

/-- Bondi coordinate map, and arXiv v1 L.921. -/
def bondiMap (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, r p)

/-- Pullback of the Bondi lapse gamma,. -/
noncomputable def bondiGamma (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := Ω2 p / partialV D r p

/-- Pullback of the Bondi field gammabar,. -/
noncomputable def bondiGammabar (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := -2 * partialU D r p

/-- Graph node GT-36: the forward coordinate
map is C^(k+1), and the pullbacks of all three Bondi fields are C^k. This
lemma does not assume an inverse chart. -/
theorem gt36_forward_regularity {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    ContDiffOn ℝ (k + 1 : ℕ) (bondiMap r) D ∧
    ContDiffOn ℝ k (bondiGamma D Ω2 r) D ∧
    ContDiffOn ℝ k (bondiGammabar D r) D ∧ ContDiffOn ℝ k φ D := by
  refine ⟨contDiffOn_fst.prodMk hsol.2.2.2.1, ?_, ?_, hsol.2.2.2.2.1⟩
  · exact hsol.2.2.1.div (contDiffOn_partialV hsol.2.1 hsol.2.2.2.1)
      (fun p hp => (hv p hp).ne')
  · exact contDiffOn_const.mul (contDiffOn_partialU hsol.2.1 hsol.2.2.2.1)

/-- Graph node GT-36: exact Bondi formula
for the frozen Hawking mass, pulled back to double-null coordinates. -/
theorem gt36_mass_identity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hΩ : Ω2 p ≠ 0) (_hv : partialV D r p ≠ 0) :
    hawkingMass Λ D Ω2 r p =
      1 - 2 * bondiGammabar D r p / bondiGamma D Ω2 r p - Λ * r p ^ 2 := by
  unfold hawkingMass bondiGamma bondiGammabar
  field_simp
  ring

/-- Graph node GT-36: the regular centre
is mapped into the zero-radius boundary, including one-sided endpoints. -/
theorem gt36_centre_image {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : BPIds2.RegularCentre Λ D Ω2 r φ) :
    bondiMap r '' (D ∩ centerLine) ⊆ {p : ℝ × ℝ | p.2 = 0} := by
  rintro _ ⟨⟨u, v⟩, ⟨hp, hc⟩, rfl⟩
  have he : u = v := hc
  subst v
  exact h.radiusZero u hp

/-- Graph node GT-36: at the regular centre,
gamma is twice gammabar, and gammabar=1 is exactly the centre-normalized
double-null derivative condition. -/
theorem gt36_centre_normalization {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : BPIds2.RegularCentre Λ D Ω2 r φ)
    {t : ℝ} (ht : (t, t) ∈ D) :
    bondiGamma D Ω2 r (t, t) = 2 * bondiGammabar D r (t, t) ∧
    (bondiGammabar D r (t, t) = 1 ↔ partialU D r (t, t) = -1 / 2) := by
  obtain ⟨hu, hv, hΩ, _, _⟩ := BPIds2.gt04_centre_firstOrder h ht
  constructor
  · unfold bondiGamma bondiGammabar
    rw [hΩ, hu]
    field_simp
    ring
  · unfold bondiGammabar
    constructor <;> intro he <;> linarith

/-- Graph node GT-36: the actual chain
rule for frozen within-domain derivatives under the Bondi map. -/
theorem gt36_chain_rule {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hF : DifferentiableWithinAt ℝ F (bondiMap r '' D) (bondiMap r p)) :
    partialU D (fun q => F (bondiMap r q)) p =
      partialU (bondiMap r '' D) F (bondiMap r p) +
        partialV (bondiMap r '' D) F (bondiMap r p) * partialU D r p ∧
    partialV D (fun q => F (bondiMap r q)) p =
      partialV (bondiMap r '' D) F (bondiMap r p) * partialV D r p := by
  have hB := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk hr.hasFDerivWithinAt
  have hc := hF.hasFDerivWithinAt.comp p hB (fun q hq => mem_image_of_mem _ hq)
  have he := hc.fderivWithin (hD p hp)
  change fderivWithin ℝ (fun q => F (bondiMap r q)) D p = _ at he
  constructor
  · unfold partialU
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [Calc.clm_prod_decomp (fderivWithin ℝ F (bondiMap r '' D) (bondiMap r p))]
    simp [partialV, mul_comm]
  · unfold partialV
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [Calc.clm_prod_decomp (fderivWithin ℝ F (bondiMap r '' D) (bondiMap r p))]
    simp [mul_comm]

/-- Graph node GT-36, the two conversion identities (arXiv v1 L.954–955). Here `F` is a Bondi field and `F ∘ bondiMap r`
is its double-null expression; all derivatives are within their actual domains. -/
theorem gt36_conversion_identities {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hF : DifferentiableWithinAt ℝ F (bondiMap r '' D) (bondiMap r p))
    (hv : partialV D r p ≠ 0) :
    partialV (bondiMap r '' D) F (bondiMap r p) =
      partialV D (fun q => F (bondiMap r q)) p / partialV D r p ∧
    partialU (bondiMap r '' D) F (bondiMap r p) -
        (1 / 2) * bondiGammabar D r p *
          partialV (bondiMap r '' D) F (bondiMap r p) =
      partialU D (fun q => F (bondiMap r q)) p := by
  obtain ⟨hu, hv'⟩ := gt36_chain_rule hD hp hr hF
  constructor
  · rw [hv', mul_div_cancel_right₀ _ hv]
  · rw [hu]
    unfold bondiGammabar
    ring

end CriticalCollapse.Gt36
