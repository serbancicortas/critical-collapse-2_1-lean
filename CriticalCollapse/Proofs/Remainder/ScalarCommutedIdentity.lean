module

public import CriticalCollapse.Proofs.Remainder.ScalarJetMap
public import CriticalCollapse.Proofs.Remainder.ExteriorCommute
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- EXT-D2, EXTE-CLOSE §5.1: the normalized source formula is
the actual once-commuted scalar equation, with every quotient derivative
and the mixed scalar derivative eliminated by the frozen equations.
No second-scalar error is among the source inputs. -/
theorem scalarTransportJetMap_equation {D : Set (ℝ × ℝ)} {Λ : ℝ}
    (hcl : D ⊆ closure (interior D)) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hrpos : ∀ p ∈ D, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (v2 : ℝ) :
    let y : Fin 8 → ℝ := ![r p,partialU D r p,partialV D r p,
      partialU D (partialV D r) p,partialV D (partialV D r) p,
      partialV D φ p,v2,partialU D φ p]
    2*partialU D (partialV D (partialV D φ)) p+
      (partialU D r p/r p)*partialV D (partialV D φ) p = scalarTransportJetMap y 1 := by
  intro y
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ := hs.2.2.2.2.1
  let a := fun z => partialU D r z/r z
  let b := fun z => partialV D r z/r z
  have ha : ContDiffOn ℝ 1 a D :=
    (Calc.contDiffOn_partialU hD hr).div (hr.of_le (by norm_num))
      (fun z hz => (hrpos z hz).ne')
  have hb : ContDiffOn ℝ 1 b D :=
    (Calc.contDiffOn_partialV hD hr).div (hr.of_le (by norm_num))
      (fun z hz => (hrpos z hz).ne')
  have hbase : EqOn (fun z => 2*partialU D (partialV D φ) z+
      a z*partialV D φ z+b z*partialU D φ z) (fun _ => 0) D := by
    intro z hz
    dsimp only [a,b]
    have hEq := (hs.2.2.2.2.2.2 z hz).1
    field_simp [(hrpos z hz).ne']
    linear_combination hEq
  have H := exterior_scalar_commuted hD hcl hφ ha hb hbase hp
  have haV : partialV D a p =
      partialU D (partialV D r) p/r p-partialU D r p*partialV D r p/(r p)^2 := by
    rw [Cont180.partialV_div' (hD p hp) (hrpos p hp).ne'
      ((Calc.contDiffOn_partialU hD hr).differentiableOn one_ne_zero p hp)
      (hr.differentiableOn (by norm_num) p hp),
      ← partialU_partialV_comm hr hD hp (hcl hp)]
    field_simp
  have hbV : partialV D b p =
      partialV D (partialV D r) p/r p-(partialV D r p)^2/(r p)^2 := by
    rw [Cont180.partialV_div' (hD p hp) (hrpos p hp).ne'
      ((Calc.contDiffOn_partialV hD hr).differentiableOn one_ne_zero p hp)
      (hr.differentiableOn (by norm_num) p hp)]
    field_simp
  have hφuv : partialU D (partialV D φ) p =
      -(a p*partialV D φ p+b p*partialU D φ p)/2 := by
    have HH := hbase hp
    dsimp only at HH
    linarith only [HH]
  rw [haV,hbV,hφuv] at H
  have hz : partialV D (fun _ : ℝ × ℝ => (0:ℝ)) p = 0 := by simp [partialV]
  rw [hz] at H
  dsimp only [a,b] at H
  dsimp [scalarTransportJetMap,y]
  linear_combination H

/-- EXT-D2, EXTE-CLOSE §5.1: the exact scalar-jet difference
equation has a source involving only lower scalar differences and
radius jets. Each solution keeps its own frozen derivative domain. -/
theorem scalarTransportJetMap_difference {D E : Set (ℝ × ℝ)} {Λ ε : ℝ}
    (hclD : D ⊆ closure (interior D)) (hclE : E ⊆ closure (interior E))
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (he : IsDoubleNullSolution 3 Λ E ΩE rE φE)
    (hr : ∀ p ∈ D, 0 < r p) (hrE : ∀ p ∈ E, 0 < rE p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpE : p ∈ E) :
    let v2 := partialV D (partialV D φ) p
    let y : Fin 8 → ℝ := ![r p,partialU D r p,partialV D r p,
      partialU D (partialV D r) p,partialV D (partialV D r) p,
      partialV D φ p,v2,partialU D φ p]
    let yE : Fin 8 → ℝ := ![rE p,partialU E rE p,partialV E rE p,
      partialU E (partialV E rE) p,partialV E (partialV E rE) p,
      partialV E φE p,v2,partialU E φE p]
    2*(partialU E (partialV E (partialV E φE)) p-
      (1-ε)*partialU D (partialV D (partialV D φ)) p)+
      (partialU E rE p/rE p)*(partialV E (partialV E φE) p-(1-ε)*v2) =
      scalarTransportJetMap yE 1-(1-ε)*scalarTransportJetMap y 1-
        (1-ε)*(scalarTransportJetMap yE 0-scalarTransportJetMap y 0)*v2 := by
  intro v2 y yE
  have H := scalarTransportJetMap_equation hclD hs hr hp v2
  have HE := scalarTransportJetMap_equation hclE he hrE hpE v2
  change 2*partialU D (partialV D (partialV D φ)) p+
    (partialU D r p/r p)*v2 = scalarTransportJetMap y 1 at H
  change 2*partialU E (partialV E (partialV E φE)) p+
    (partialU E rE p/rE p)*partialV E (partialV E φE) p = scalarTransportJetMap yE 1 at HE
  have hA : scalarTransportJetMap y 0 = partialU D r p/r p := rfl
  have hAE : scalarTransportJetMap yE 0 = partialU E rE p/rE p := rfl
  rw [hA,hAE]
  linear_combination HE-(1-ε)*H

end CriticalCollapse.Remainder
