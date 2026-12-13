module

public import CriticalCollapse.Proofs.MiscSmall.WeightedGlue
public import CriticalCollapse.Proofs.Loc4.G4Gluing
public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set YClass ZClass
open scoped ENNReal

/-- Graph node C3-UPG#restart-G4-gluing, scalar multiplication
: multiplying the fourth radius trace by two preserves
finite Holder seminorm, with no off-interval assumptions. -/
theorem holder1_const_mul_finite {I : Set ℝ} {β c : ℝ} {f : ℝ → ℝ}
    (hf : holderSemi1 β I f < ⊤) : holderSemi1 β I (fun x => c*f x) < ⊤ := by
  apply lt_of_le_of_lt (b := ENNReal.ofReal (|c| * (holderSemi1 β I f).toReal)) _ ENNReal.ofReal_lt_top
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sub_le_holderSemi1 hf.ne hx hy) (abs_nonneg c)).trans_eq (by ring)

/-- Graph node C3-UPG#restart-G4-gluing, within-interval derivative
bridge: the old and far fourth within derivatives are
restrictions of the full fourth jet. The landed overlap estimate then
gives its finite beta Holder seminorm on the entire scheduled segment. -/
theorem fourth_holder_glue {u τ t eta β : ℝ} {G : ℝ → ℝ}
    (hη : 0 < eta) (hβ : 0 ≤ β) (hu : u ≤ τ-eta/2) (hτt : τ < t)
    (hG : ContDiffOn ℝ 4 G (Icc u t))
    (hOld : holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ)) < ⊤)
    (hFar : holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t)) < ⊤) :
    holderSemi1 β (Icc u t) (iteratedDerivWithin 4 G (Icc u t)) < ⊤ := by
  let F := iteratedDerivWithin 4 G (Icc u t)
  let g := fun x => F x/2
  have hut : u < t := by linarith
  have huτ : u < τ := by linarith
  have hfar : τ-eta/2 < t := by linarith
  have he1 := MiscSmall.sw2Yglue_derivative_restrict huτ le_rfl hτt.le hG (show 4 ≤ 4 from le_rfl)
  have he2 := MiscSmall.sw2Yglue_derivative_restrict hfar hu le_rfl hG (show 4 ≤ 4 from le_rfl)
  have hc : ContinuousOn g (Icc u t) :=
    (hG.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hut)).div_const 2
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfull (x : ℝ) : 2*g x = F x := by dsimp [g]; ring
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
  have hglue := Loc4.c3Upg_restartG4Gluing g u τ t eta β _ _ B hη hβ hu hτt.le h1 h2
    (fun x hx => by simpa only [Real.norm_eq_abs] using hB x hx)
  apply lt_of_le_of_lt (b := ENNReal.ofReal (2 * max
    (holderSemi1 β (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ))).toReal
    (holderSemi1 β (Icc (τ-eta/2) t) (iteratedDerivWithin 4 G (Icc (τ-eta/2) t))).toReal
    + 4 * (2/eta)^β * B)) _ ENNReal.ofReal_lt_top
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  simpa only [hfull] using hglue x hx y hy

end CriticalCollapse.Cxt273
