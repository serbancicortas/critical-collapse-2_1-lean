module

public import CriticalCollapse.Proofs.P66ExtA.IntegralCoordinate

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 3–5; TeX L.2686,
L.2779): construct the manuscript's power-integral coordinate, its actual
C4 inverse across zero and the first inverse Jacobian. -/
theorem powerCoordinate_chart {a b k s : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (hk : 0 < k) {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 3 γ (Icc a b))
    (hγpos : ∀ v ∈ Icc a b, 0 < γ v) :
    let I := Icc a b
    let F := fun v => ∫ t in (0 : ℝ)..v, (k/γ t)^s
    let J := Icc (F a) (F b)
    let V := Function.invFunOn F I
    F 0 = 0 ∧ F a < F b ∧ F '' I = J ∧
      ContDiffOn ℝ 4 F I ∧ MapsTo V J I ∧
      LeftInvOn V F I ∧ RightInvOn V F J ∧ ContDiffOn ℝ 4 V J ∧
      (∀ v ∈ I, derivWithin F I v = (k/γ v)^s) ∧
      (∀ w ∈ J, derivWithin V J w = (k/γ (V w))^(-s)) ∧
      (∀ w ∈ J, derivWithin V J w =
        Real.exp (-s*Real.log k+s*Real.log (γ (V w)))) := by
  have hBase : ContDiffOn ℝ 3 (fun v => k/γ v) (Icc a b) :=
    contDiffOn_const.div hγ (fun v hv => (hγpos v hv).ne')
  have hg : ContDiffOn ℝ 3 (fun v => (k/γ v)^s) (Icc a b) :=
    hBase.rpow_const_of_ne (fun v hv => (div_pos hk (hγpos v hv)).ne')
  obtain ⟨hz,hab,him,hF,hmap,hleft,hright,hV,hdF,hdV⟩ :=
    integralCoordinate_chart ha hb hg
      (fun v hv => Real.rpow_pos_of_pos (div_pos hk (hγpos v hv)) s)
  dsimp only
  refine ⟨hz,hab,him,hF,hmap,hleft,hright,hV,hdF,?_,?_⟩
  · intro w hw
    rw [hdV w hw, Real.rpow_neg (div_nonneg hk.le (hγpos _ (hmap hw)).le)]
  · intro w hw
    rw [hdV w hw, ← Real.rpow_neg (div_nonneg hk.le (hγpos _ (hmap hw)).le),
      Real.rpow_def_of_pos (div_pos hk (hγpos _ (hmap hw))),
      Real.log_div hk.ne' (hγpos _ (hmap hw)).ne']
    congr 1
    ring

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 3–5): J2 and J3 for
the actual source coordinate integral. Only background C3 regularity
and positivity are used for the map, inverse and identities. -/
theorem powerCoordinate_higher {a b k s : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (hk : 0 < k) {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 3 γ (Icc a b))
    (hγpos : ∀ v ∈ Icc a b, 0 < γ v) :
    let I := Icc a b
    let F := fun v => ∫ t in (0 : ℝ)..v, (k/γ t)^s
    let J := Icc (F a) (F b)
    let V := Function.invFunOn F I
    let l := fun v => Real.log (γ v)
    ∀ w ∈ J,
      iteratedDerivWithin 2 V J w = s*(derivWithin V J w)^2*derivWithin l I (V w) ∧
      iteratedDerivWithin 3 V J w = s*(derivWithin V J w)^3*
        (2*s*(derivWithin l I (V w))^2+iteratedDerivWithin 2 l I (V w)) := by
  obtain ⟨_,hab,_,_,hmap,_,_,hV,_,_,hFirst⟩ := powerCoordinate_chart ha hb hk hγ hγpos
  exact inverseJacobian_secondThird (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc (ha.trans_lt hb))
    (hV.of_le (by norm_num))
    ((hγ.log (fun v hv => (hγpos v hv).ne')).of_le (by norm_num)) hmap hFirst

end CriticalCollapse.P66ExtA
