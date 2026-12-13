module

public import CriticalCollapse.Proofs.Upg277.TwoGaugeAffine

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b ZClass GtCt14 SmallSet2.Unique

/-- Graph node C3-UPG(iv), physical identification of both gauge chains
: the actual GT-18/19 field agreement identifies
the two transported scalar/radius fields and the full lapse expression
with the original fields on the whole closed restart triangle. Both
inverse-slope and both forward-slope logarithms occur explicitly. -/
theorem c3Upg_twoGauge_physical_identity {u b δ V : ℝ}
    {H g G Gi : ℝ → ℝ} {I I' : Set ℝ} {X : Triple} {Ω r φ : ℝ × ℝ → ℝ}
    (hH : IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 V))
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hbox : centreTriangle u b ⊆ I ×ˢ I)
    (hmap : ∀ p ∈ centreTriangle u b, G p.1 ∈ Icc 0 V ∧ G p.2 ∈ Icc 0 V)
    (hΩ : ∀ p ∈ centreTriangle u b, Ω p=
      Real.exp (toNullField X.2.1 (g (G p.1),g (G p.2))) /
        (derivWithin H (Icc 0 δ) (g (G p.1))*derivWithin H (Icc 0 δ) (g (G p.2))) *
        (derivWithin G I p.1*derivWithin G I p.2))
    (hr : ∀ p ∈ centreTriangle u b, r p=toNullField X.1 (g (G p.1),g (G p.2)))
    (hφ : ∀ p ∈ centreTriangle u b, φ p=toNullField X.2.2 (g (G p.1),g (G p.2))) :
    let S := rhoTDomain (centreTriangle u b)
    let ψ := diagonalGaugeRhoT G
    let χ := diagonalGaugeRhoT g
    EqOn (pullbackRhoT φ) (X.2.2 ∘ χ ∘ ψ) S ∧
    EqOn (pullbackRhoT r) (X.1 ∘ χ ∘ ψ) S ∧
    EqOn (pullbackRhoT (fun p => Real.log (Ω p)))
      (fun q => (X.2.1 ∘ χ ∘ ψ) q+
        (Real.log (derivWithin g (Icc 0 V) ((rhoTInv (ψ q)).1))+
          Real.log (derivWithin g (Icc 0 V) ((rhoTInv (ψ q)).2)))+
        (Real.log (derivWithin G I (rhoTInv q).1)+Real.log (derivWithin G I (rhoTInv q).2))) S := by
  dsimp only
  have hcomp (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
      toNullField f (g (G (rhoTInv q).1),g (G (rhoTInv q).2))=
        (f ∘ diagonalGaugeRhoT g ∘ diagonalGaugeRhoT G) q := by
    simp only [toNullField,Function.comp_apply,c3xGC_diagonalGaugeRhoT_eq,rhoTInv_rhoTMap]
  refine ⟨fun q hq => (hφ _ hq).trans (hcomp _ q),fun q hq => (hr _ hq).trans (hcomp _ q),?_⟩
  intro q hq
  have hqbox := hbox hq
  have hqmap := hmap _ hq
  have hH1 := (hH.derivWithin_pos (by norm_num) (hH.mapsTo_inv hqmap.1)).ne'
  have hH2 := (hH.derivWithin_pos (by norm_num) (hH.mapsTo_inv hqmap.2)).ne'
  have hG1 := (hG.derivWithin_pos (by norm_num) hqbox.1).ne'
  have hG2 := (hG.derivWithin_pos (by norm_num) hqbox.2).ne'
  change Real.log (Ω (rhoTInv q))=_
  rw [hΩ _ hq,Real.log_mul (div_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hH1 hH2)) (mul_ne_zero hG1 hG2),
    Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hH1 hH2),Real.log_exp,
    Real.log_mul hH1 hH2,Real.log_mul hG1 hG2,hcomp X.2.1 q]
  have hcoord : rhoTInv (diagonalGaugeRhoT G q)=(G (rhoTInv q).1,G (rhoTInv q).2) := by
    rw [c3xGC_diagonalGaugeRhoT_eq,rhoTInv_rhoTMap]
  dsimp only
  rw [hcoord,hH.derivWithin_inv_eq (by norm_num) hqmap.1,hH.derivWithin_inv_eq (by norm_num) hqmap.2,
    Real.log_inv,Real.log_inv]
  ring

end CriticalCollapse.Upg277
