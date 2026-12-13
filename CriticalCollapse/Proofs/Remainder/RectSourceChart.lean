module

public import CriticalCollapse.Proofs.Remainder.ExtRect
public import CriticalCollapse.Proofs.P66ExtA.SourceApplication

@[expose] public section
namespace CriticalCollapse.Remainder
open Set P66ExtA

/-- Graph node EXT-RECT (EXTE-CLOSE L60–83, review C1).
The full P66-JAC conclusion is on the two-sided outgoing slice used in
the source application. The epsilon domain retains its full transformed
width, while the common rectangle uses the existing D6 cutoff. -/
theorem extRect_on_source_chart_of_inputs
    {q κ CE CEJ a a₀ V₀ ε₀ V₆ VSharp VFlat r₀ κ₁ κ₂ : ℝ}
    {Ω r : ℝ × ℝ → ℝ} {loB ρstar vstar rIn : ℝ → ℝ}
    (hκ : 0 < κ) (hCE : 0 < CE) (hV₀ : 0 < V₀) (hV₀1 : V₀ ≤ 1)
    (ha : a₀ ≤ a) (hlo : ∀ ε ∈ Ioo 0 ε₀, loB ε ≤ 0) :
    let β := q+1
    let A := max CEJ (max (4/κ) 1)
    let κJ := 128*A^2
    let b := Elem.uEps
    let oldS := fun ε => Icc (loB ε) V₀
    let γ := fun ε v => Ω (b ε,v)/derivWithin (fun v => r (b ε,v)) (oldS ε) v
    let FChart := fun ε v => ∫ t in (0:ℝ)..v, (2*|b ε|^q/γ ε t)^(ε*(2-ε))
    let T := fun ε => FChart ε V₀
    let V := fun ε => Function.invFunOn (FChart ε) (oldS ε)
    let D := Ico a₀ (0:ℝ) ×ˢ Icc 0 V₀
    let K := fun ε => exteriorRectangle a (b ε) (T ε)
    ∀ (hP66Jac :
      ∀ ε ∈ Ioo 0 ε₀,
      let u := b ε
      let X := |u|
      let S := oldS ε
      let F := FChart ε
      let I := Icc (F (loB ε)) (T ε)
      let v := V ε
      let l := fun w => Real.log (γ ε w)
      u ∈ Ico a (0 : ℝ) ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (loB ε) < T ε ∧ F '' S = I ∧
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 v I ∧
      LeftInvOn v F S ∧ RightInvOn v F I ∧ MapsTo v (Icc 0 (T ε)) (Icc 0 V₀) ∧
      κJ⁻¹*V₀ ≤ T ε ∧ T ε ≤ κJ*V₀ ∧
      ContDiffOn ℝ 4 (fun w => r (u,w)) S ∧ ContDiffOn ℝ 3 l S ∧
      ∀ w ∈ Icc 0 (T ε),
        let J := derivWithin v I w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 v I w = ε*(2-ε)*J^2*derivWithin l S (v w) ∧
        |iteratedDerivWithin 2 v I w| ≤ 4*ε*κJ^2*A^2*X^β ∧
        iteratedDerivWithin 3 v I w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l S (v w))^2+iteratedDerivWithin 2 l S (v w)) ∧
        |iteratedDerivWithin 3 v I w| ≤ 22*ε*κJ^3*A^4*X^(2*β)),
    ∀ (hD6Cutoffs :
      κ₁ = min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2)) ∧
      V₆ = V₀ ∧ VSharp = min (κ₁*V₀/2) V₆ ∧ VSharp = κ₁*V₀/2 ∧
      VFlat = VSharp/2 ∧ VFlat ∈ Ioo 0 V₀ ∧
      r₀ = r (a₀,VFlat) ∧ 0 < r₀ ∧
      ∀ u₁ ∈ Ico a₀ 0, ρstar u₁ = r (u₁,0) ∧ vstar u₁ = 2*ρstar u₁ ∧
        rIn u₁ = r (u₁,VFlat))
    (hCovKappa :
      κ₂ = max 1 (2*κ*CE)*(2:ℝ)^(-(q+2)) ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ v ∈ Icc 0 V₀,
        κ₁ ≤ derivWithin (FChart ε) (Icc 0 V₀) v ∧
        derivWithin (FChart ε) (Icc 0 V₀) v ≤ κ₂),
      (∀ ε ∈ Ioo 0 ε₀, ∀ W : ℝ, 0 < W → W ≤ min 1 V₀ → W < T ε →
        (exteriorRectangle a (b ε) W ⊆ D ∩ K ε) ∧
        MapsTo (V ε) (Icc 0 W) (Icc 0 V₀) ∧
        ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc 0 V₀ ∧ FChart ε v = w) ∧
      0 < VSharp ∧ VSharp ≤ min 1 V₀ ∧
      VFlat = VSharp/2 ∧ r₀ = r (a₀,VFlat) ∧
      (∀ u₁ ∈ Ico a₀ 0, rIn u₁ = r (u₁,VFlat)) ∧
      ∀ ε ∈ Ioo 0 ε₀, 2*VSharp ≤ T ε ∧ VSharp < T ε ∧
        (exteriorRectangle a (b ε) VSharp ⊆ D ∩ K ε) ∧
        MapsTo (V ε) (Icc 0 VSharp) (Icc 0 V₀) := by
  intro β A κJ b oldS γ FChart T V D K hJac hCut hCov
  have hκ₁ : 0 < κ₁ := by
    rw [hCut.1]
    exact mul_pos (lt_min zero_lt_one (div_pos hκ (by positivity)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hSharp : 0 < VSharp := by
    rw [hCut.2.2.2.1]
    positivity
  have hSharp₀ : VSharp ≤ V₀ := by
    rw [hCut.2.2.1,hCut.2.1]
    exact min_le_right _ _
  have hSharp₁ : VSharp ≤ min 1 V₀ := le_min (hSharp₀.trans hV₀1) hSharp₀
  have width (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) (W : ℝ)
      (_hW : 0 < W) (hW₀ : W ≤ min 1 V₀) (hWT : W < T ε) :
      (exteriorRectangle a (b ε) W ⊆ D ∩ K ε) ∧
      MapsTo (V ε) (Icc 0 W) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc 0 V₀ ∧ FChart ε v = w := by
    obtain ⟨_,_,hzero,_,hImage,_,_,hLeft,hRight,hMap,_⟩ := hJac ε hε
    have hOld : (0 : ℝ) ∈ oldS ε := ⟨hlo ε hε,hV₀.le⟩
    have hEnd : FChart ε (loB ε) ≤ 0 := by
      have h := mem_image_of_mem (FChart ε) hOld
      rw [hImage,hzero] at h
      exact h.1
    have hSub : Icc 0 W ⊆ Icc 0 (T ε) := Icc_subset_Icc le_rfl hWT.le
    refine ⟨?_,hMap.comp hSub,?_⟩
    · intro p hp
      exact ⟨⟨⟨ha.trans hp.1.1,hp.1.2.trans_lt (Elem.uEps_neg hε.1)⟩,
        hp.2.1,hp.2.2.trans (hW₀.trans (min_le_right _ _))⟩,
        ⟨hp.1,hp.2.1,hp.2.2.trans hWT.le⟩⟩
    · intro w hw
      refine ⟨V ε w,⟨hMap (hSub hw),hRight ⟨hEnd.trans hw.1,(hSub hw).2⟩⟩,?_⟩
      intro v hv
      have he := hLeft (show v ∈ oldS ε from ⟨(hlo ε hε).trans hv.1.1,hv.1.2⟩)
      rw [hv.2] at he
      exact he.symm
  refine ⟨width,hSharp,hSharp₁,hCut.2.2.2.2.1,hCut.2.2.2.2.2.2.1,
    fun u hu => (hCut.2.2.2.2.2.2.2.2 u hu).2.2,?_⟩
  intro ε hε
  obtain ⟨_,_,hzero,_,_,hSmooth,_⟩ := hJac ε hε
  have hF : ContDiffOn ℝ 1 (FChart ε) (Icc 0 V₀) :=
    (hSmooth.of_le (by norm_num)).mono (Icc_subset_Icc (hlo ε hε) le_rfl)
  have hDeriv (v : ℝ) (hv : v ∈ interior (Icc 0 V₀)) : κ₁ ≤ deriv (FChart ε) v := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
    exact (hCov.2 ε ⟨hε.1,hε.2.le⟩ v (interior_subset hv)).1
  have hMargin := (convex_Icc (0:ℝ) V₀).mul_sub_le_image_sub_of_le_deriv
    hF.continuousOn (hF.differentiableOn one_ne_zero |>.mono interior_subset)
    hDeriv 0 (left_mem_Icc.mpr hV₀.le) V₀ (right_mem_Icc.mpr hV₀.le) hV₀.le
  rw [hzero,sub_zero,sub_zero] at hMargin
  have hTwice : 2*VSharp ≤ T ε := by
    rw [hCut.2.2.2.1]
    linarith only [show κ₁ * V₀ ≤ T ε from hMargin]
  have hWT : VSharp < T ε := (by linarith only [hSharp] : VSharp < 2*VSharp).trans_le hTwice
  have H := width ε hε VSharp hSharp hSharp₁ hWT
  exact ⟨hTwice,hWT,H.1,H.2.1⟩

end CriticalCollapse.Remainder
