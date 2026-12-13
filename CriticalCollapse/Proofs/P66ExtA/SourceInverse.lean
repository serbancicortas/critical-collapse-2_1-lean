module

public import CriticalCollapse.Proofs.P66ExtA.IntegralCoordinate
public import CriticalCollapse.Proofs.P66ExtA.Corner

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph nodes P66-JAC/P66-CORNER and
P:exterior-region-epsilon-proposition#cone-data-hypotheses
(P66-CLOSE §§2.2, 4.2): the inverse of the source integral across zero
agrees with its positive-interval inverse on the positive image. All
within derivatives through order 4 agree, including at zero and the
upper endpoint. Thus the positive outgoing data and their corner jets
are independent of which of these two source intervals defines invFunOn. -/
theorem sourceIntegral_inverse_positive_restriction {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 3 g (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < g v) :
    let F := fun v => ∫ t in (0 : ℝ)..v, g t
    let V := Function.invFunOn F (Icc a b)
    let Vpos := Function.invFunOn F (Icc 0 b)
    let J := Icc (F a) (F b)
    let P := Icc 0 (F b)
    V 0 = 0 ∧ V (F b) = b ∧
    EqOn V Vpos P ∧
    ∀ j ≤ 4, ∀ w ∈ P,
      iteratedDerivWithin j V J w = iteratedDerivWithin j Vpos P w := by
  let F := fun v => ∫ t in (0 : ℝ)..v, g t
  let V := Function.invFunOn F (Icc a b)
  let Vpos := Function.invFunOn F (Icc 0 b)
  let J := Icc (F a) (F b)
  let P := Icc 0 (F b)
  have hsub : Icc (0 : ℝ) b ⊆ Icc a b := Icc_subset_Icc ha le_rfl
  obtain ⟨hF0,hFab,hImage,_,_,hLeft,_,hV,_,_⟩ := integralCoordinate_chart ha hb hg hpos
  obtain ⟨_,hF0b,_,_,hMapPos,_,hRightPos,_,_,_⟩ :=
    integralCoordinate_chart (a := (0 : ℝ)) le_rfl hb (hg.mono hsub)
      (fun v hv => hpos v (hsub hv))
  change F 0 = 0 at hF0
  change F 0 < F b at hF0b
  change F '' Icc a b = Icc (F a) (F b) at hImage
  have hFb : 0 < F b := by simpa only [hF0] using hF0b
  have hFa : F a ≤ 0 := by
    have hh : F 0 ∈ F '' Icc a b := mem_image_of_mem F ⟨ha,hb.le⟩
    rw [hImage,hF0] at hh
    exact hh.1
  have hEq : EqOn V Vpos P := by
    intro w hw
    have hw' : w ∈ Icc (F 0) (F b) := by rw [hF0]; exact hw
    calc
      V w = V (F (Vpos w)) := congrArg V (hRightPos hw').symm
      _ = Vpos w := hLeft (hsub (hMapPos hw'))
  have h0 : V 0 = 0 := by
    calc
      V 0 = V (F 0) := congrArg V hF0.symm
      _ = 0 := hLeft ⟨ha,hb.le⟩
  have hb' : V (F b) = b := hLeft (right_mem_Icc.mpr (ha.trans hb.le))
  dsimp only
  refine ⟨h0,hb',hEq,?_⟩
  intro j hj w hw
  have hjet := intervalJets_subset (Icc_subset_Icc hFa le_rfl)
    (uniqueDiffOn_Icc hFb) (uniqueDiffOn_Icc hFab)
    (hV.of_le (by exact_mod_cast hj)) hw
  exact hjet.symm.trans (iteratedDerivWithin_congr hEq hw)

end CriticalCollapse.P66ExtA
