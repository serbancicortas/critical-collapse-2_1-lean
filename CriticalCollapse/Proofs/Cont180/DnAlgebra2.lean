module

public import CriticalCollapse.Proofs.Cont180.DnAlgebra

@[expose] public section

namespace CriticalCollapse.Cont180

open Set

section Div

variable {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma dwa_inv (hf : DifferentiableWithinAt ℝ f D p) (hne : f p ≠ 0) :
    DifferentiableWithinAt ℝ (fun q => (f q)⁻¹) D p :=
  (hasDerivAt_inv hne).differentiableAt.comp_differentiableWithinAt p hf

lemma dwa_div (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p)
    (hne : g p ≠ 0) : DifferentiableWithinAt ℝ (fun q => f q / g q) D p := by
  have := hf.mul (dwa_inv hg hne)
  exact this.congr (fun q _ => by simp [div_eq_mul_inv]) (by simp [div_eq_mul_inv])

lemma partialV_div' (hD : UniqueDiffWithinAt ℝ D p) (hne : g p ≠ 0)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) :
    partialV D (fun q => f q / g q) p =
      (partialV D f p * g p - f p * partialV D g p) / g p ^ 2 := by
  have e : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ := by
    funext q; rw [div_eq_mul_inv]
  have hdinv : DifferentiableWithinAt ℝ (fun q => (g q)⁻¹) D p := hg.inv hne
  rw [e, DoubleNull.partialV_mul hD hf hdinv, partialV_inv' hD hne hg]
  field_simp
  ring

lemma partialU_div' (hD : UniqueDiffWithinAt ℝ D p) (hne : g p ≠ 0)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) :
    partialU D (fun q => f q / g q) p =
      (partialU D f p * g p - f p * partialU D g p) / g p ^ 2 := by
  have e : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ := by
    funext q; rw [div_eq_mul_inv]
  have hdinv : DifferentiableWithinAt ℝ (fun q => (g q)⁻¹) D p := hg.inv hne
  rw [e, DoubleNull.partialU_mul hD hf hdinv, partialU_inv' hD hne hg]
  field_simp
  ring

end Div

section DN2

variable {k : ℕ} {Λ : ℝ} {S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

/-- (B2) in double-null form: `∂_v log(Ω²/(c ∂_v r)) = r (∂_vφ)²/∂_v r` when `∂_v c = 0`. -/
lemma dn_logGamma_v (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    {c : ℝ × ℝ → ℝ} (hc : DifferentiableWithinAt ℝ c S p) (hcv : partialV S c p = 0)
    (hc0 : c p ≠ 0) (hA : partialV S r p ≠ 0) :
    partialV S (fun q => Real.log (Ω2 q / (c q * partialV S r q))) p =
      r p * partialV S φ p ^ 2 / partialV S r p := by
  have hU := hs.2.1 p hp
  have hΩ := hs.2.2.2.2.2.1 p (hp)
  have dΩ := dn_dΩ hs hp
  have dA := dn_dA hs hp
  have hcA : DifferentiableWithinAt ℝ (fun q => c q * partialV S r q) S p := hc.mul dA
  have hcA0 : c p * partialV S r p ≠ 0 := mul_ne_zero hc0 hA
  have hγd : DifferentiableWithinAt ℝ (fun q => Ω2 q / (c q * partialV S r q)) S p :=
    dwa_div dΩ hcA hcA0
  have hγ0 : Ω2 p / (c p * partialV S r p) ≠ 0 := div_ne_zero hΩ.ne' hcA0
  rw [GT03.partialV_log hU hγd hγ0,
    partialV_div' hU hcA0 dΩ hcA, DoubleNull.partialV_mul hU hc dA, hcv]
  have E5 := (hs.2.2.2.2.2.2 p hp).2.2.2.2
  rw [DoubleNull.partialV_mul hU (dwa_inv dΩ hΩ.ne') dA,
    show partialV S (fun q => (Ω2 q)⁻¹) p = -((Ω2 p) ^ 2)⁻¹ * partialV S Ω2 p from
      partialV_inv' hU hΩ.ne' dΩ] at E5
  have hΩ0 := hΩ.ne'
  field_simp
  field_simp at E5
  linear_combination (-(c p)) * E5

end DN2

end CriticalCollapse.Cont180
