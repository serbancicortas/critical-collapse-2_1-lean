module

public import CriticalCollapse.Proofs.Ext244.EnergyAuxiliary

@[expose] public section
namespace CriticalCollapse.Ext252
open Set MeasureTheory

/-- Graph node P:energy-estimate-dv-ext (source L2076–2085; the omitted
proof, L2074, is the multiplier argument
`Ext244.energyEstimateDvExt_energyMultiplierArgument`): let `ψ` be a
classical solution of
`2 ∂u∂V ψ + ∂u log r_aux ∂V ψ + ∂V log r_aux ∂u ψ = F`
on the rectangle `[ũ,-ε] × [0,Ṽ]` (`a = ũ`, `b = -ε`, `T = Ṽ`), where
`r_aux` satisfies the coefficient bounds (preliminary aux 1) (L2064:
`∂V r_aux = (κ/2)|u|^{c²+2}(1+O(|u|^{2-α}))`, `r_aux = -u/2 + O(|u|^{c²+2})`)
and (preliminary aux 4) (L2067: `∂u r_aux = -1/2 + O(|u|^{c²+1})`) with a
common constant `C_PA`. Then for every `(u,V)` in the rectangle
(energy estimate dV ext) and (energy estimate du ext) hold with a constant
`C` depending only on `(n, κ, C_PA)`, i.e. on `(n,|Λ|,k)` through the
coefficient bounds; the smallness threshold `U` on `|ũ|` depends
on the same data. Regularity: `r_aux ∈ C¹`, `ψ ∈ C¹` with the classical
mixed derivative `∂u∂V ψ` along the horizontal slice, `F`
continuous, all within the rectangle. -/
theorem energyEstimateDvExt
    (n : ℕ) (hn : 4 ≤ n) (κ C_PA : ℝ) (hκ : 0 < κ) (hPA : 0 ≤ C_PA) :
    let c := Elem.b0c n
    let w := c^2+1
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ (a b T : ℝ), a < b → b < 0 → 0 < T → |a| ≤ U →
      ∀ (r ψ F : ℝ × ℝ → ℝ),
      let Q := Icc a b ×ˢ Icc 0 T
      ContDiffOn ℝ 1 r Q → ContDiffOn ℝ 1 ψ Q → ContinuousOn F Q →
      (∀ p ∈ Q,
        |partialV Q r p-(κ/2)*|p.1|^(w+1)| ≤
          C_PA*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
        |r p+p.1/2| ≤ C_PA*|p.1|^(w+1)) →
      (∀ p ∈ Q, |partialU Q r p+1/2| ≤ C_PA*|p.1|^w) →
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
  obtain ⟨C₀,U₀,hC₀,hU₀,hU₀1,hcoeff⟩ :=
    Ext244.energy_coefficientBounds_of_pa w (2-Elem.b0alpha n) κ C_PA hw hγ hκ hPA
  obtain ⟨U₁,hU₁,hU₁1,hrange⟩ := Pa236.p52gPa_radius_range (C := C_PA) hw
  obtain ⟨C,hC,henergy⟩ :=
    Ext244.energyEstimateDvExt_energyMultiplierArgument (3/8) C₀ (by norm_num) (by linarith)
  refine ⟨C,min U₀ U₁,hC,lt_min hU₀ hU₁,(min_le_left _ _).trans hU₀1,?_⟩
  intro a b T hab hb hT haU r ψ F hr hψ hF hpre1 hpre4 hmix heq
  let Q := Icc a b ×ˢ Icc 0 T
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hneg (p : ℝ × ℝ) (hp : p ∈ Q) : p.1 < 0 := hp.1.2.trans_lt hb
  have hx (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := abs_pos.mpr (hneg p hp).ne
  have hxU (p : ℝ × ℝ) (hp : p ∈ Q) : |p.1| ≤ min U₀ U₁ := by
    have ha : a < 0 := hab.trans hb
    rw [abs_of_neg (hneg p hp)]
    rw [abs_of_neg ha] at haU
    linarith [hp.1.1]
  have hrng (p : ℝ × ℝ) (hp : p ∈ Q) : |p.1|/4 ≤ r p ∧ r p ≤ |p.1| :=
    hrange p.1 (hneg p hp) ((hxU p hp).trans (min_le_right _ _)) (r p) (hpre1 p hp).2
  have hrpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < r p :=
    (by have hh := hx p hp; positivity : 0 < |p.1|/4).trans_le (hrng p hp).1
  have hlog : ContDiffOn ℝ 1 (fun p => Real.log (r p)) Q :=
    hr.log (fun p hp => (hrpos p hp).ne')
  have hA : ContinuousOn (partialU Q (fun p => Real.log (r p))) Q :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hlog) hQ).continuousOn
  have hB : ContinuousOn (partialV Q (fun p => Real.log (r p))) Q :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hlog) hQ).continuousOn
  apply henergy c a b T hab hb hT _ _ ψ F hA hB hF hψ hmix _ heq
  intro p hp
  obtain ⟨hA,hB⟩ := Cm232.log_coefficients hQ (hr.differentiableOn one_ne_zero) hrpos hp
  rw [hA,hB]
  exact hcoeff |p.1| (hx p hp) ((hxU p hp).trans (min_le_left _ _)) (r p)
    (partialU Q r p) (partialV Q r p) (hrng p hp).1 (hrng p hp).2 (hpre4 p hp) (hpre1 p hp).1

end CriticalCollapse.Ext252
