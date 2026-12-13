module

public import CriticalCollapse.Proofs.Ext244.Energy
public import CriticalCollapse.Proofs.Ext244.EnergyCoefficients
public import CriticalCollapse.Proofs.Cm232.Wave

@[expose] public section
namespace CriticalCollapse.Ext244
open Set MeasureTheory

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(source L2074–2085; P52-GAPS §2.6): discharge the abstract coefficients
from the literal P1/P4 preliminary radius bounds and conclude both source
energy inequalities on Q. Positivity and log regularity are derived.
Constants and the smallness threshold precede all fields and rectangles. -/
theorem energyEstimateDvExt_fromPreliminaryEstimates
    (n : ℕ) (hn : 4 ≤ n) (κ C_PA : ℝ) (hκ : 0 < κ) (hPA : 0 ≤ C_PA) :
    let c := Elem.b0c n
    let w := c^2+1
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ (a b T : ℝ), a < b → b < 0 → 0 < T → |a| ≤ U →
      ∀ (r ψ F : ℝ × ℝ → ℝ),
      let Q := Icc a b ×ˢ Icc 0 T
      ContDiffOn ℝ 2 r Q → ContDiffOn ℝ 1 ψ Q → ContinuousOn F Q →
      (∀ p ∈ Q, |p.1|/4 ≤ r p ∧ r p ≤ |p.1| ∧
        |partialV Q r p-(κ/2)*|p.1|^(w+1)| ≤
          C_PA*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
        |partialU Q r p+1/2| ≤ C_PA*|p.1|^w) →
      (∀ p ∈ Q, DifferentiableWithinAt ℝ
        (fun x => partialV Q ψ (x,p.2)) (Icc a b) p.1) →
      (∀ p ∈ Q,
        2*derivWithin (fun x => partialV Q ψ (x,p.2)) (Icc a b) p.1+
          partialU Q (fun q => Real.log (r q)) p*partialV Q ψ p+
          partialV Q (fun q => Real.log (r q)) p*partialU Q ψ p = F p) →
      ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      ((∫ y in 0..V, (partialV Q ψ (u,y))^2) +
        (∫ x in u..b, ∫ y in 0..V, |x|⁻¹*(partialV Q ψ (x,y))^2) ≤
        C*((∫ y in 0..V, (partialV Q ψ (b,y))^2) +
          ∫ x in u..b, ∫ y in 0..V,
            |x|^(2*c^2+3)*(partialU Q ψ (x,y))^2+|x| *F (x,y)^2)) ∧
      ((∫ x in u..b, |x| *(partialU Q ψ (x,V))^2) ≤
        C*((∫ x in u..b, |x| *(partialU Q ψ (x,0))^2) +
          ∫ x in u..b, ∫ y in 0..V,
            |partialU Q ψ (x,y)*partialV Q ψ (x,y)|+|x| *|F (x,y)*partialU Q ψ (x,y)|)) := by
  dsimp only
  let c := Elem.b0c n
  let w := c^2+1
  have hw : 0 < w := by dsimp [w]; positivity
  have hγ : 0 < 2-Elem.b0alpha n := (Elem.b0Par_two_sub_alpha n hn).2.1
  obtain ⟨C₀,U,hC₀,hU,hU1,hcoeff⟩ := energy_coefficientBounds_of_pa w (2-Elem.b0alpha n) κ C_PA hw hγ hκ hPA
  obtain ⟨C,hC,henergy⟩ := energyEstimateDvExt_energyMultiplierArgument (3/8) C₀ (by norm_num) (by linarith)
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro a b T hab hb hT haU r ψ F hr hψ hF hpre hmix heq
  let Q := Icc a b ×ˢ Icc 0 T
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hx (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hxU (p : ℝ × ℝ) (hp : p ∈ Q) : |p.1| ≤ U := by
    have ha : a < 0 := hab.trans hb
    rw [abs_of_neg (hp.1.2.trans_lt hb)]
    rw [abs_of_neg ha] at haU
    linarith [hp.1.1]
  have hrpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < r p :=
    (by have hh := hx p hp; positivity : 0 < |p.1|/4).trans_le (hpre p hp).1
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (r p)) Q := hr.log (fun p hp => (hrpos p hp).ne')
  have hA : ContinuousOn (partialU Q (fun p => Real.log (r p))) Q :=
    (DoubleNull.contDiffOn_partialU (n := 1) hlog hQ).continuousOn
  have hB : ContinuousOn (partialV Q (fun p => Real.log (r p))) Q :=
    (DoubleNull.contDiffOn_partialV (n := 1) hlog hQ).continuousOn
  apply henergy c a b T hab hb hT _ _ ψ F hA hB hF hψ hmix _ heq
  intro p hp
  obtain ⟨hA,hB⟩ := Cm232.log_coefficients hQ (hr.differentiableOn (by norm_num)) hrpos hp
  rw [hA,hB]
  exact hcoeff |p.1| (hx p hp) (hxU p hp) (r p) (partialU Q r p) (partialV Q r p)
    (hpre p hp).1 (hpre p hp).2.1 (hpre p hp).2.2.2 (hpre p hp).2.2.1

end CriticalCollapse.Ext244
