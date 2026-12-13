module

public import CriticalCollapse.Proofs.Cxo269.AreaInverse
public import CriticalCollapse.Proofs.Cxo269.HolderComposition

@[expose] public section
namespace CriticalCollapse.Cxo269
open Set CextO ZClass
open scoped ENNReal

/-- Graph nodes H4-AREA and C3-D1, conditional area-radius conversion
: the source
C4 positive radius chart, its full interval image and the background
C3/third-Holder cone estimates imply the exact C3 and uniform-in-the-
two-points Holder clauses for the actual area-radius datum. The constant
is specific to the fixed epsilon. These are predecessor outputs, not
additional hypotheses of the actual-family root. -/
theorem h4Area_forwardDatum_of_cone_inputs {n : ℕ} {V0 ε c : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ}
    (hR : 0 < forwardRadius rbg V0 ε)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hc : 0 < c)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      c ≤ derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (himage : (fun V => rbg (Elem.uEps ε,V)) '' forwardConeInterval n V0 ε =
      Icc 0 (forwardRadius rbg V0 ε))
    (hHol : ∃ K : ℝ, ∀ x ∈ forwardConeInterval n V0 ε,
      ∀ y ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) x -
        iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) y| ≤
        K*|x-y|^forwardHolderExponent n) :
    ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
    ∃ C : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) x -
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
        C*|x-y|^forwardHolderExponent n := by
  let I := forwardConeInterval n V0 ε
  let J := Icc 0 (forwardRadius rbg V0 ε)
  let a := -|Elem.uEps ε| ^ (1 / (2 * (n : ℝ)))
  let f := fun V => φbg (Elem.uEps ε,V)
  let g := forwardAreaInverse n rbg V0 ε
  have hab : a < V0 := by
    by_contra h
    have he : ∀ x ∈ I, x = a := by
      intro x hx
      change a ≤ x ∧ x ≤ V0 at hx
      linarith only [hx.1,hx.2,le_of_not_gt h]
    have hz : (0:ℝ) ∈ (fun V => rbg (Elem.uEps ε,V)) '' I := by
      rw [himage]
      exact ⟨le_rfl,hR.le⟩
    have htop : forwardRadius rbg V0 ε ∈ (fun V => rbg (Elem.uEps ε,V)) '' I := by
      rw [himage]
      exact ⟨hR.le,le_rfl⟩
    obtain ⟨x,hx,hx0⟩ := hz
    obtain ⟨y,hy,hyR⟩ := htop
    have hxy : x = y := (he x hx).trans (he y hy).symm
    rw [hxy] at hx0
    have : forwardRadius rbg V0 ε = 0 := hyR.symm.trans hx0
    linarith only [hR,this]
  have hg : ContDiffOn ℝ 4 g J := by
    rw [show J = (fun V => rbg (Elem.uEps ε,V)) '' I from himage.symm]
    exact (h4Area_forwardAreaInverse hr hc hderiv).1
  have hm : MapsTo g J I := by
    change MapsTo (Function.invFunOn (fun V => rbg (Elem.uEps ε,V)) I) J I
    rw [show J = (fun V => rbg (Elem.uEps ε,V)) '' I from himage.symm]
    exact (surjOn_image _ _).mapsTo_invFunOn
  have hα : 0 ≤ forwardHolderExponent n ∧ forwardHolderExponent n ≤ 1 := by
    unfold forwardHolderExponent
    split <;> norm_num
  obtain ⟨K,hK⟩ := hHol
  have hH : holderSemi1 (forwardHolderExponent n) I (iteratedDerivWithin 3 f I) < ⊤ :=
    (CextO2.holderSemi1_le_of_pair_bound (fun x hx y hy _ => hK x hx y hy)).trans_lt
      ENNReal.ofReal_lt_top
  obtain ⟨hcomp,hcompH⟩ := h4Area_thirdHolder_comp hR hab hα hφ hg hm hH
  have hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) J :=
    contDiffOn_const.mul hcomp
  refine ⟨hd,|(1-ε)| *(holderSemi1 (forwardHolderExponent n) J
    (iteratedDerivWithin 3 (f ∘ g) J)).toReal,?_⟩
  intro x hx y hy
  change |iteratedDerivWithin 3 (fun z => (1-ε)*(f ∘ g) z) J x -
    iteratedDerivWithin 3 (fun z => (1-ε)*(f ∘ g) z) J y| ≤ _
  rw [iteratedDerivWithin_const_mul_field,iteratedDerivWithin_const_mul_field,
    ← mul_sub,abs_mul]
  calc
    |1-ε| *|iteratedDerivWithin 3 (f ∘ g) J x-iteratedDerivWithin 3 (f ∘ g) J y|
      ≤ |1-ε| *((holderSemi1 (forwardHolderExponent n) J
          (iteratedDerivWithin 3 (f ∘ g) J)).toReal*|x-y|^forwardHolderExponent n) :=
        mul_le_mul_of_nonneg_left (abs_sub_le_holderSemi1 hcompH.ne hx hy) (abs_nonneg _)
    _ = _ := by ring

end CriticalCollapse.Cxo269
