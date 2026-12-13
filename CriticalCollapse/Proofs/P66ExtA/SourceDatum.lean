module

public import CriticalCollapse.Proofs.P66ExtA.SourceTransfer

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph nodes P66-TRANS and P66-CORNER (TeX L2779–2799;
STRIP2-CLOSE §4.6): the prescribed outgoing datum is smooth across
zero on the image of the entire old-coordinate interval. Its left
endpoint is strictly negative, its natural width is strictly positive,
and its corner value is the prescribed untransformed background value
with the exact logarithmic lapse shift. These are derived from the
source integral, without a separate smooth-datum or chart premise. -/
theorem sourceDatum_acrossZero {q ε V₀ lo Λ : ℝ}
    (hε : 0 < ε) (hlo : lo < 0) (hV₀ : 0 < V₀)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hBackground : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p)
    (hMap : MapsTo (fun v => (Elem.uEps ε,v)) (Icc lo V₀) D) :
    let b := Elem.uEps ε
    let F := fun v => ∫ t in (0 : ℝ)..v,
      (2*|b|^q/Gt36.bondiGamma D Ω r (b,t))^(ε*(2-ε))
    let V := Function.invFunOn F (Icc lo V₀)
    let X := fun w => (r (b,V w),
      -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w)), (1-ε)*φ (b,V w))
    F lo < 0 ∧ 0 < F V₀ ∧
    ContDiffOn ℝ 3 (fun w => (X w).2.2) (Icc (F lo) (F V₀)) ∧
    ContDiffOn ℝ 3 (fun w => (X w).2.1) (Icc (F lo) (F V₀)) ∧
    ContDiffOn ℝ 4 (fun w => (X w).1) (Icc (F lo) (F V₀)) ∧
    X 0 = (r (b,0), -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,0)), (1-ε)*φ (b,0)) := by
  dsimp only
  let b := Elem.uEps ε
  let γ := fun v => Gt36.bondiGamma D Ω r (b,v)
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
  let V := Function.invFunOn F (Icc lo V₀)
  have hb : b < 0 := Elem.uEps_neg hε
  have hk : 0 < 2*|b|^q := by
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hγ : ContDiffOn ℝ 3 γ (Icc lo V₀) :=
    ((Gt36.gt36_forward_regularity hBackground hSlope).2.1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hMap
  have hγpos (v : ℝ) (hv : v ∈ Icc lo V₀) : 0 < γ v :=
    div_pos (hBackground.2.2.2.2.2.1 _ (hMap hv)) (hSlope _ (hMap hv))
  obtain ⟨hF0,_,_,hF,hInv,hLeft,_,hV,hDeriv,_⟩ :=
    powerCoordinate_chart hlo.le hV₀ hk hγ hγpos (s := ε*(2-ε))
  have hMono : StrictMonoOn F (Icc lo V₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc lo V₀) hF.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv),
      hDeriv v (interior_subset hv)]
    exact Real.rpow_pos_of_pos (div_pos hk (hγpos v (interior_subset hv))) _
  have h0 : (0 : ℝ) ∈ Icc lo V₀ := ⟨hlo.le,hV₀.le⟩
  have hV0 : V 0 = 0 := by
    simpa only [hF0] using hLeft h0
  have hNeg : F lo < 0 := by
    rw [← hF0]
    exact hMono (left_mem_Icc.mpr (hlo.trans hV₀).le) h0 hlo
  have hPos : 0 < F V₀ := by
    rw [← hF0]
    exact hMono h0 (right_mem_Icc.mpr (hlo.trans hV₀).le) hV₀
  have slice {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f D) :
      ContDiffOn ℝ k (fun v => f (b,v)) (Icc lo V₀) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn hMap
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hBackground.2.2.1.log (fun p hp => (hBackground.2.2.2.2.2.1 p hp).ne')
  refine ⟨hNeg,hPos,?_,?_,?_,?_⟩
  · exact contDiffOn_const.mul ((slice hBackground.2.2.2.2.1).comp (hV.of_le (by norm_num)) hInv)
  · exact contDiffOn_const.add ((slice hω).comp (hV.of_le (by norm_num)) hInv)
  · exact (slice hBackground.2.2.2.1).comp hV hInv
  · change (r (b,V 0), -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V 0)), (1-ε)*φ (b,V 0)) = _
    rw [hV0]

end CriticalCollapse.P66ExtA
