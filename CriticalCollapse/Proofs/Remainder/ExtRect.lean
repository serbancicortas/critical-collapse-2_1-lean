module

public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Elem.BN01
public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- Graph node EXT-RECT (EXTE-CLOSE L60–83; review C1): every
admissible width and the existing cutoff support both solutions and the
inverse-coordinate data. All four unproved predecessor conclusions are
retained in full, including the higher Jacobian clauses. The coordinate
is the source integral; the cutoff and radial identities are preserved. -/
theorem extRect_of_inputs
    {q κ CE A κJ κ₁ κ₂ V₀ V₆ VSharp VFlat r₀ a a₀ ε₀ : ℝ}
    (hκ : 0 < κ) (hCE : 0 < CE) (hV₀ : 0 < V₀) (hV₀1 : V₀ ≤ 1)
    {D : Set (ℝ × ℝ)} {Dε : ℝ → Set (ℝ × ℝ)}
    {Ω r : ℝ × ℝ → ℝ} {lo ρstar vstar rIn : ℝ → ℝ}
    (hlo : ∀ ε ∈ Ioo 0 ε₀, lo ε < 0)
    (ha : a₀ ≤ a)
    (hBackgroundDomain : Ico a₀ 0 ×ˢ Icc 0 V₀ ⊆ D) :
    let F := fun ε v => ∫ t in (0:ℝ)..v,
      (2*|Elem.uEps ε|^q/Gt36.bondiGamma D Ω r (Elem.uEps ε,t))^(ε*(2-ε))
    let inv := fun ε => Function.invFunOn (F ε) (Icc (lo ε) V₀)
    let J := fun ε => derivWithin (inv ε) (Icc (F ε (lo ε)) (F ε V₀))
    let L := fun ε v => partialV D (fun p => Real.log (Gt36.bondiGamma D Ω r p)) (Elem.uEps ε,v)
    let L2 := fun ε v => partialV D (partialV D (fun p => Real.log (Gt36.bondiGamma D Ω r p))) (Elem.uEps ε,v)
    ∀ (hP66Jac :
      A = max CE (max (4/κ) 1) ∧ κJ = 128*A^2 ∧
      ∀ ε ∈ Ioo 0 ε₀,
        (∀ w ∈ Icc 0 (F ε V₀),
          2/A^2 ≤ J ε w ∧ J ε w ≤ 128*A^2 ∧
          κJ⁻¹ ≤ J ε w ∧ J ε w ≤ κJ ∧
          iteratedDerivWithin 2 (inv ε) (Icc (F ε (lo ε)) (F ε V₀)) w =
            ε*(2-ε)*(J ε w)^2*L ε (inv ε w) ∧
          |iteratedDerivWithin 2 (inv ε) (Icc (F ε (lo ε)) (F ε V₀)) w| ≤
            4*ε*κJ^2*A^2*|Elem.uEps ε|^(q+1) ∧
          iteratedDerivWithin 3 (inv ε) (Icc (F ε (lo ε)) (F ε V₀)) w =
            ε*(2-ε)*(J ε w)^3*(2*(ε*(2-ε))*(L ε (inv ε w))^2+L2 ε (inv ε w)) ∧
          |iteratedDerivWithin 3 (inv ε) (Icc (F ε (lo ε)) (F ε V₀)) w| ≤
            22*ε*κJ^3*A^4*|Elem.uEps ε|^(2*(q+1))) ∧
        ContDiffOn ℝ 4 (F ε) (Icc (lo ε) V₀) ∧
        ContDiffOn ℝ 4 (inv ε) (Icc (F ε (lo ε)) (F ε V₀)) ∧
        LeftInvOn (inv ε) (F ε) (Icc (lo ε) V₀) ∧
        RightInvOn (inv ε) (F ε) (Icc (F ε (lo ε)) (F ε V₀)) ∧
        κJ⁻¹*V₀ ≤ F ε V₀ ∧ F ε V₀ ≤ κJ*V₀)
    (hP66VSharpPos : 0 < κJ⁻¹ ∧ 0 < κJ⁻¹*V₀/2 ∧
      ∀ ε ∈ Ioo 0 ε₀, κJ⁻¹*V₀/2 < F ε V₀)
    (hD6Cutoffs :
      κ₁ = min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2)) ∧
      V₆ = V₀ ∧ VSharp = min (κ₁*V₀/2) V₆ ∧ VSharp = κ₁*V₀/2 ∧
      VFlat = VSharp/2 ∧ VFlat ∈ Ioo 0 V₀ ∧
      r₀ = r (a₀,VFlat) ∧ 0 < r₀ ∧
      ∀ u₁ : ℝ, ρstar u₁ = r (u₁,0) ∧ vstar u₁ = 2*ρstar u₁ ∧
        rIn u₁ = r (u₁,VFlat))
    (hCovKappa :
      κ₂ = max 1 (2*κ*CE)*(2:ℝ)^(-(q+2)) ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ v ∈ Icc 0 V₀,
        κ₁ ≤ derivWithin (F ε) (Icc 0 V₀) v ∧
        derivWithin (F ε) (Icc 0 V₀) v ≤ κ₂)
    (hEpsilonDomain : ∀ ε ∈ Ioo 0 ε₀,
      Icc a (Elem.uEps ε) ×ˢ Icc 0 (F ε V₀) ⊆ Dε ε),
    (∀ ε ∈ Ioo 0 ε₀, ∀ W : ℝ,
      0 < W → W ≤ min 1 V₀ → W < F ε V₀ →
        (Icc a (Elem.uEps ε) ×ˢ Icc 0 W ⊆ D ∩ Dε ε) ∧
        MapsTo (inv ε) (Icc 0 W) (Icc 0 V₀) ∧
        ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc 0 V₀ ∧ F ε v = w) ∧
    0 < VSharp ∧ VSharp ≤ min 1 V₀ ∧
    VFlat = VSharp/2 ∧ r₀ = r (a₀,VFlat) ∧
    (∀ u₁ : ℝ, rIn u₁ = r (u₁,VFlat)) ∧
    ∀ ε ∈ Ioo 0 ε₀, 2*VSharp ≤ F ε V₀ ∧ VSharp < F ε V₀ ∧
      (Icc a (Elem.uEps ε) ×ˢ Icc 0 VSharp ⊆ D ∩ Dε ε) ∧
      MapsTo (inv ε) (Icc 0 VSharp) (Icc 0 V₀) := by
  intro F inv J L L2 hP66Jac hP66VSharpPos hD6Cutoffs hCovKappa hEpsilonDomain
  have hκ₁ : 0 < κ₁ := by
    rw [hD6Cutoffs.1]
    exact mul_pos (lt_min zero_lt_one (div_pos hκ (by positivity)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have chart (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :
      ContDiffOn ℝ 1 (F ε) (Icc 0 V₀) ∧ F ε 0 = 0 ∧
      StrictMonoOn (F ε) (Icc 0 V₀) ∧ κ₁*V₀ ≤ F ε V₀ := by
    have hF : ContDiffOn ℝ 1 (F ε) (Icc 0 V₀) :=
      (((hP66Jac.2.2 ε hε).2.1).of_le (by norm_num)).mono
        (Icc_subset_Icc (hlo ε hε).le le_rfl)
    have hF0 : F ε 0 = 0 := by simp [F]
    have hDeriv (v : ℝ) (hv : v ∈ interior (Icc 0 V₀)) : κ₁ ≤ deriv (F ε) v := by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
      exact (hCovKappa.2 ε ⟨hε.1,hε.2.le⟩ v (interior_subset hv)).1
    have hMono := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) V₀) hF.continuousOn
      (fun v hv => hκ₁.trans_le (hDeriv v hv))
    have hMargin := (convex_Icc (0:ℝ) V₀).mul_sub_le_image_sub_of_le_deriv
      hF.continuousOn (hF.differentiableOn one_ne_zero |>.mono interior_subset)
      hDeriv 0 (left_mem_Icc.mpr hV₀.le) V₀ (right_mem_Icc.mpr hV₀.le) hV₀.le
    rw [hF0,sub_zero,sub_zero] at hMargin
    exact ⟨hF,hF0,hMono,hMargin⟩
  have width (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) (W : ℝ)
      (_hW : 0 < W) (hW₀ : W ≤ min 1 V₀) (hWF : W < F ε V₀) :
      (Icc a (Elem.uEps ε) ×ˢ Icc 0 W ⊆ D ∩ Dε ε) ∧
      MapsTo (inv ε) (Icc 0 W) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc 0 V₀ ∧ F ε v = w := by
    obtain ⟨hF,hF0,hMono,_⟩ := chart ε hε
    have preimage (w : ℝ) (hw : w ∈ Icc 0 W) :
        ∃! v, v ∈ Icc 0 V₀ ∧ F ε v = w := by
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hV₀.le hF.continuousOn
        (show w ∈ Icc (F ε 0) (F ε V₀) by rw [hF0]; exact ⟨hw.1,hw.2.trans hWF.le⟩)
      refine ⟨v,⟨hv,he⟩,?_⟩
      intro v' hv'
      exact hMono.injOn hv'.1 hv (hv'.2.trans he.symm)
    refine ⟨?_,?_,preimage⟩
    · intro p hp
      refine ⟨hBackgroundDomain ⟨⟨ha.trans hp.1.1,hp.1.2.trans_lt (Elem.uEps_neg hε.1)⟩,
        hp.2.1,hp.2.2.trans (hW₀.trans (min_le_right _ _))⟩,
        hEpsilonDomain ε hε ⟨hp.1,hp.2.1,hp.2.2.trans hWF.le⟩⟩
    · intro w hw
      obtain ⟨v,⟨hv,he⟩,_⟩ := preimage w hw
      have H := (hP66Jac.2.2 ε hε).2.2.2.1
        (show v ∈ Icc (lo ε) V₀ from ⟨(hlo ε hε).le.trans hv.1,hv.2⟩)
      rw [he] at H
      exact H ▸ hv
  have hSharp : 0 < VSharp := by rw [hD6Cutoffs.2.2.2.1]; positivity
  have hSharp₀ : VSharp ≤ V₀ := by
    rw [hD6Cutoffs.2.2.1,hD6Cutoffs.2.1]
    exact min_le_right _ _
  have hAdmissible : VSharp ≤ min 1 V₀ := le_min (hSharp₀.trans hV₀1) hSharp₀
  refine ⟨width,hSharp,hAdmissible,hD6Cutoffs.2.2.2.2.1,
    hD6Cutoffs.2.2.2.2.2.2.1,(fun u₁ => (hD6Cutoffs.2.2.2.2.2.2.2.2 u₁).2.2),?_⟩
  intro ε hε
  have hTwice : 2*VSharp ≤ F ε V₀ := by
    rw [hD6Cutoffs.2.2.2.1]
    linarith only [(chart ε hε).2.2.2]
  have hStrict : VSharp < F ε V₀ := by linarith
  exact ⟨hTwice,hStrict,(width ε hε VSharp hSharp hAdmissible hStrict).1,
    (width ε hε VSharp hSharp hAdmissible hStrict).2.1⟩

end CriticalCollapse.Remainder
