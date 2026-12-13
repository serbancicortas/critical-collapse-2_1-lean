module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.RadialConversion
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- The outgoing lapse and mixed-radius equations on a regular Bondi image. -/
theorem bondi_metric_first_equations {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ : ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hclosure : D ⊆ closure (interior D))
    (hi : InjOn (Gt36.bondiMap r) D)
    (hinv : ContDiffOn ℝ 3 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    (hv : ∀ p ∈ D, 1/4 ≤ partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let g := Model2.renormLapse D Ω r ∘ inv
    let h := Gt36.bondiGammabar D r ∘ inv
    let f := φ ∘ inv
    UniqueDiffOn ℝ B ∧ ContDiffOn ℝ 3 g B ∧ ContDiffOn ℝ 3 f B ∧
      EqOn (partialV B g) (fun q => g q * (q.2 * (partialV B f q)^2)) B ∧
      EqOn (partialV B h) (fun q => -Λ * (g q * q.2)) B := by
  intro chart B inv g h f
  let g₀ := Model2.renormLapse D Ω r
  let h₀ := Gt36.bondiGammabar D r
  have hD := hs.2.1
  have hpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q := by linarith only [hv q hq]
  have hR : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hG : ContDiffOn ℝ 3 g₀ D :=
    hs.2.2.1.div (contDiffOn_partialV hs.2.2.2.1 hD) (fun q hq => (hpos q hq).ne')
  have hH : ContDiffOn ℝ 3 h₀ D :=
    contDiffOn_const.mul (contDiffOn_partialU hs.2.2.2.1 hD)
  have Jg := bcl_on_bondiImage hD hi hinv hR hG hv
  have Jh := bcl_on_bondiImage hD hi hinv hR hH hv
  have Jf := bcl_on_bondiImage hD hi hinv hR hs.2.2.2.2.1 hv
  have hB := bondiImage_uniqueDiffOn hD (hR.differentiableOn (by norm_num))
    (fun q hq => (hpos q hq).ne')
  refine ⟨hB,Jg.1,Jf.1,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    have dΩ := hs.2.2.1.differentiableOn (by norm_num) q hq
    have dP := differentiableWithinAt_partialV (hR.of_le (by norm_num)) hD hq
    have dg : DifferentiableWithinAt ℝ g₀ D q :=
      Cont180.dwa_div dΩ dP (hpos q hq).ne'
    have hg : 0 < g₀ q := div_pos (hs.2.2.2.2.2.1 q hq) (hpos q hq)
    have e := Ident.pDvLogGamma_fst (LocRi191.gtContU_solution_two hs) hq (hpos q hq).ne'
    change partialV D (fun z => Real.log (g₀ z)) q = _ at e
    rw [GT03.partialV_log (hD q hq) dg hg.ne'] at e
    have hRay := congrArg (fun y : ℝ => g₀ q*y) e
    simp only [mul_inv_cancel_left₀ hg.ne'] at hRay
    change partialV B g (chart q) = g (chart q)*(r q*(partialV B f (chart q))^2)
    have eg : partialV B g (chart q) = partialV D g₀ q/partialV D r q := (Jg.2 q hq).2.1
    have ef : partialV B f (chart q) = partialV D φ q/partialV D r q := (Jf.2 q hq).2.1
    have eg₀ : g (chart q) = g₀ q := (Jg.2 q hq).1
    rw [eg, ef, eg₀, hRay]
    ring
  · rintro _ ⟨q,hq,rfl⟩
    have e₀ : partialV D h₀ q = -2*partialV D (partialU D r) q :=
      GT03.partialV_const_mul (-2) (hD q hq)
        (differentiableWithinAt_partialU (hR.of_le (by norm_num)) hD hq)
    change partialV B h (chart q) = -Λ*(g (chart q)*r q)
    have eh : partialV B h (chart q) = partialV D h₀ q/partialV D r q := (Jh.2 q hq).2.1
    have eg₀ : g (chart q) = g₀ q := (Jg.2 q hq).1
    rw [eh, eg₀, e₀,
      Calc.partialV_partialU_comm hD hclosure (hR.of_le (by norm_num)) hq]
    have e := (hs.2.2.2.2.2.2 q hq).2.1
    change 2*partialU D (partialV D r) q = Λ*Ω q*r q at e
    change -2*partialU D (partialV D r) q/partialV D r q = -Λ*(Ω q/partialV D r q*r q)
    linear_combination -(partialV D r q)⁻¹ * e

/-- Differentiating the Bondi mixed-radius equation twice gives the
remaining radial gammabar identities. -/
theorem bondi_gammabar_higher_equations {B : Set (ℝ × ℝ)} {g h : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hB : UniqueDiffOn ℝ B) (hg : ContDiffOn ℝ 2 g B)
    (e : EqOn (partialV B h) (fun q => -Λ*(g q*q.2)) B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    partialV B (partialV B h) p = -Λ*(partialV B g p*p.2+g p) ∧
    partialV B (partialV B (partialV B h)) p =
      -Λ*(partialV B (partialV B g) p*p.2+2*partialV B g p) := by
  let ρ : ℝ × ℝ → ℝ := Prod.snd
  have dρ (q : ℝ × ℝ) : DifferentiableWithinAt ℝ ρ B q :=
    differentiable_snd.differentiableAt.differentiableWithinAt
  have eρ (q : ℝ × ℝ) (hq : q ∈ B) : partialV B ρ q = 1 :=
    partialV_eq_of_hasFDerivWithinAt
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasFDerivWithinAt (hB q hq)
  have dg := hg.differentiableOn (by norm_num)
  have e₂ : EqOn (partialV B (partialV B h))
      (fun q => -Λ*(partialV B g q*ρ q+g q)) B := by
    intro q hq
    rw [partialV_congr e hq, GT03.partialV_const_mul (g := fun z => g z*ρ z)
      (-Λ) (hB q hq) ((dg q hq).mul (dρ q)),
      partialV_mul (hB q hq) (dg q hq) (dρ q), eρ q hq, mul_one]
  refine ⟨e₂ hp, ?_⟩
  have dvg := differentiableWithinAt_partialV hg hB hp
  rw [partialV_congr e₂ hp, GT03.partialV_const_mul (g := fun z => partialV B g z*ρ z+g z)
    (-Λ) (hB p hp) ((dvg.mul (dρ p)).add (dg p hp)),
    partialV_add (f := fun z => partialV B g z*ρ z) (g := g)
      (hB p hp) (dvg.mul (dρ p)) (dg p hp),
    partialV_mul (f := partialV B g) (g := ρ) (hB p hp) dvg (dρ p), eρ p hp]
  dsimp only [ρ]
  ring

end CriticalCollapse.Cond
