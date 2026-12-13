module

public import CriticalCollapse.Proofs.Cxt273.FourthTraceGlue

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set YClass ZClass
open scoped ENNReal

/-- Graph node C3-UPG#restart-G4-gluing, quantitative within-interval
form: the source two-piece coefficient and supremum
term bound the actual full fourth gauge jet. For G=2r, B is precisely
the supremum of the absolute fourth radius jet. No extra sup bound is
assumed; compact C4 regularity supplies its boundedness. -/
theorem fourth_holder_glue_le {u τ t eta β : ℝ} {G : ℝ → ℝ}
    (hη : 0 < eta) (hβ : 0 ≤ β) (hu : u ≤ τ-eta/2) (hτt : τ < t)
    (hG : ContDiffOn ℝ 4 G (Icc u t))
    (hOld : holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ)) < ⊤)
    (hFar : holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t)) < ⊤) :
    let F := iteratedDerivWithin 4 G (Icc u t)
    let B := sSup ((fun x => |F x/2|) '' Icc u t)
    holderSemi1 β (Icc u t) F ≤ ENNReal.ofReal
      (2*max (holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ))).toReal
        (holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t))).toReal
        +4*(2/eta)^β*B) := by
  dsimp only
  let F := iteratedDerivWithin 4 G (Icc u t)
  let g := fun x => F x/2
  let B := sSup ((fun x => |g x|) '' Icc u t)
  have hut : u < t := by linarith only [hu,hτt,hη]
  have huτ : u < τ := by linarith only [hu,hη]
  have hfar : τ-eta/2 < t := by linarith only [hτt,hη]
  have hc : ContinuousOn g (Icc u t) :=
    (hG.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hut)).div_const 2
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hbdd : BddAbove ((fun x => |g x|) '' Icc u t) := by
    refine ⟨C,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Real.norm_eq_abs] using hC x hx
  have hB : ∀ x ∈ Icc u t, |g x| ≤ B := fun x hx => le_csSup hbdd ⟨x,hx,rfl⟩
  have he1 := MiscSmall.sw2Yglue_derivative_restrict huτ le_rfl hτt.le hG (show 4 ≤ 4 from le_rfl)
  have he2 := MiscSmall.sw2Yglue_derivative_restrict hfar hu le_rfl hG (show 4 ≤ 4 from le_rfl)
  have hfull (x : ℝ) : 2*g x=F x := by dsimp [g]; ring
  have h1 : ∀ x ∈ Icc u τ, ∀ y ∈ Icc u τ,
      |2*g x-2*g y| ≤ (holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ))).toReal*|x-y|^β := by
    intro x hx y hy
    rw [hfull,hfull]
    dsimp only [F]
    rw [← he1 hx,← he1 hy]
    exact abs_sub_le_holderSemi1 hOld.ne hx hy
  have h2 : ∀ x ∈ Icc (τ-eta/2) t, ∀ y ∈ Icc (τ-eta/2) t,
      |2*g x-2*g y| ≤ (holderSemi1 β (Icc (τ-eta/2) t)
        (iteratedDerivWithin 4 G (Icc (τ-eta/2) t))).toReal*|x-y|^β := by
    intro x hx y hy
    rw [hfull,hfull]
    dsimp only [F]
    rw [← he2 hx,← he2 hy]
    exact abs_sub_le_holderSemi1 hFar.ne hx hy
  have hglue := Loc4.c3Upg_restartG4Gluing g u τ t eta β _ _ B hη hβ hu hτt.le h1 h2 hB
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  simpa only [hfull] using hglue x hx y hy

end CriticalCollapse.Cxt273
