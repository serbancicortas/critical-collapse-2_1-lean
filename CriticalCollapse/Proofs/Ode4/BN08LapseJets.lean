module

public import CriticalCollapse.Proofs.Ode4.BN08JetTransport
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L275-L281): the lapse jets and log-lapse
jets through order three are related by the usual chain rule, within the closed side.
This permits the source's Omega2 initial jets to be used in its log-Omega2 transport. -/
theorem bn08_lapse_jets
    {D : Set (ℝ × ℝ)} {Ω2 : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 3 Ω2 D)
    (hpos : ∀ p ∈ D, 0 < Ω2 p) {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    let ω := fun q => Real.log (Ω2 q)
    V Ω2 p = Ω2 p * V ω p ∧
    V (V Ω2) p = Ω2 p * ((V ω p) ^ 2 + V (V ω) p) ∧
    V (V (V Ω2)) p = Ω2 p * ((V ω p) ^ 3 +
      3 * V ω p * V (V ω) p + V (V (V ω)) p) := by
  have hω := hΩ.log (fun q hq => (hpos q hq).ne')
  let W := partialV D (fun q => Real.log (Ω2 q))
  have hW : ContDiffOn ℝ 2 W D := DoubleNull.contDiffOn_partialV (n := 2) hω hD
  have hΩ2 : ContDiffOn ℝ 2 Ω2 D := hΩ.of_le (by norm_num)
  have hbase : EqOn (partialV D Ω2) (fun q => Ω2 q * W q) D := by
    intro q hq
    have h := GT03.partialV_log (hD q hq) (hΩ.differentiableOn (by norm_num) q hq)
      (hpos q hq).ne'
    change W q = (Ω2 q)⁻¹ * partialV D Ω2 q at h
    change partialV D Ω2 q = Ω2 q * W q
    rw [h, ← mul_assoc, mul_inv_cancel₀ (hpos q hq).ne', one_mul]
  have e1 := jetPartial_congr hbase hp (0, 1)
  have e2 := jetPartial_congr (fun q hq => jetPartial_congr hbase hq (0, 1)) hp (0, 1)
  rw [jetPartial_mul (hD p hp) (hΩ.differentiableOn (by norm_num) p hp)
    (hW.differentiableOn (by norm_num) p hp) (0, 1)] at e1
  rw [jetPartial_second_mul hΩ2 hW hD hp (0, 1) (0, 1)] at e2
  have hV : jetPartial D (0, 1) = partialV D := rfl
  simp only [hV] at e1 e2
  have he1 : partialV D (partialV D Ω2) p =
      partialV D Ω2 p * W p + Ω2 p * partialV D W p := e1
  have he2 : partialV D (partialV D (partialV D Ω2)) p =
      partialV D (partialV D Ω2) p * W p +
      2 * partialV D Ω2 p * partialV D W p + Ω2 p * partialV D (partialV D W) p := by
    linear_combination e2
  have hbasep : partialV D Ω2 p = Ω2 p * W p := hbase hp
  rw [hbasep] at he1
  rw [he1, hbasep] at he2
  refine ⟨hbase hp, ?_, ?_⟩
  · linear_combination he1
  · linear_combination he2

/-- Graph node BN-08 (BRANCH-NEGATIVE L275-L281): matching positive lapse jets
through order three implies matching log-lapse jets through order three. This is an
algebraic consequence of the proved chain-rule identities, rather than an added initial
matching hypothesis. -/
theorem bn08_log_initial_jets
    {D E : Set (ℝ × ℝ)} {Ω2 Ω2' : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hΩ : ContDiffOn ℝ 3 Ω2 D) (hΩ' : ContDiffOn ℝ 3 Ω2' E)
    (hpos : ∀ q ∈ D, 0 < Ω2 q) (hpos' : ∀ q ∈ E, 0 < Ω2' q)
    (hp : p ∈ D) (hp' : p ∈ E)
    (he0 : Ω2 p = Ω2' p)
    (he1 : partialV D Ω2 p = partialV E Ω2' p)
    (he2 : partialV D (partialV D Ω2) p = partialV E (partialV E Ω2') p)
    (he3 : partialV D (partialV D (partialV D Ω2)) p =
      partialV E (partialV E (partialV E Ω2')) p) :
    let ω := fun q => Real.log (Ω2 q)
    let ω' := fun q => Real.log (Ω2' q)
    partialV D ω p = partialV E ω' p ∧
    partialV D (partialV D ω) p = partialV E (partialV E ω') p ∧
    partialV D (partialV D (partialV D ω)) p = partialV E (partialV E (partialV E ω')) p := by
  rcases bn08_lapse_jets hD hΩ hpos hp with ⟨h1, h2, h3⟩
  rcases bn08_lapse_jets hE hΩ' hpos' hp' with ⟨h1', h2', h3'⟩
  have hn : Ω2 p ≠ 0 := (hpos p hp).ne'
  rw [← he0] at h1' h2' h3'
  have hW1 : partialV D (fun q => Real.log (Ω2 q)) p =
      partialV E (fun q => Real.log (Ω2' q)) p := by
    apply mul_left_cancel₀ hn
    exact h1.symm.trans (he1.trans h1')
  have hW2 : partialV D (partialV D (fun q => Real.log (Ω2 q))) p =
      partialV E (partialV E (fun q => Real.log (Ω2' q))) p := by
    apply mul_left_cancel₀ hn
    rw [hW1] at h2
    linear_combination -h2 + he2 + h2'
  have hW3 : partialV D (partialV D (partialV D (fun q => Real.log (Ω2 q)))) p =
      partialV E (partialV E (partialV E (fun q => Real.log (Ω2' q)))) p := by
    apply mul_left_cancel₀ hn
    rw [hW1, hW2] at h3
    linear_combination -h3 + he3 + h3'
  exact ⟨hW1, hW2, hW3⟩

end CriticalCollapse.Ode4
