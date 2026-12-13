module

public import CriticalCollapse.Proofs.Mga268.ConeRadius
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO
open scoped ENNReal

/-- Graph node H4-AREA#interior-smooth (271):
a positive smooth radius map has a smooth inverse on its interval image,
including the one-sided centre endpoint. -/
theorem h4Area_smooth_inverse {I : Set ℝ} {r : ℝ → ℝ}
    (hI : I.OrdConnected) (hnt : I.Nontrivial)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r I) (hpos : ∀ x ∈ I, 0 < derivWithin r I x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.invFunOn r I) (r '' I) := by
  apply contDiffOn_infty.mpr
  intro k
  have hk : ContDiffOn ℝ (k+1 : ℕ) r I := hr.of_le (by simp)
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos (m := k+1) hI hnt hk (by omega) hpos
  exact hd.contDiffOn_inv.of_le (by exact_mod_cast (show k ≤ k+1 by omega))

/-- Graph node H4-AREA#interior-smooth (266–271):
the inverse chosen on the full cone agrees with the smooth inverse of its
interior restriction. Thus composition is smooth on the half-open area
interval up to the matching radius, with the centre endpoint retained. -/
theorem h4Area_smooth_comp_inverse {a b c : ℝ} {r φ : ℝ → ℝ}
    (hac : a < c) (hcb : c ≤ b) (hr : ContDiffOn ℝ 1 r (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) r (Ico a c)) (hφs : ContDiffOn ℝ (⊤ : ℕ∞) φ (Ico a c)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (φ ∘ Function.invFunOn r (Icc a b)) (Ico (r a) (r c)) := by
  have hab := hac.trans_le hcb
  have hsub : Ico a c ⊆ Icc a b := fun _ hx => ⟨hx.1,hx.2.le.trans hcb⟩
  have hsubc : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hr.continuousOn hpos
  have himage : r '' Ico a c=Ico (r a) (r c) :=
    (hr.continuousOn.mono hsubc).image_Ico_of_strictMonoOn hac.le (hm.mono hsubc)
  have hp : ∀ x ∈ Ico a c, 0 < derivWithin r (Ico a c) x := by
    intro x hx
    rw [derivWithin_subset hsub (uniqueDiffOn_Ico a c x hx)
      (hr.differentiableOn (by norm_num) x (hsub hx))]
    exact hpos x (hsub hx)
  have hnt : (Ico a c).Nontrivial := by
    refine ⟨a,⟨le_rfl,hac⟩,(a+c)/2,⟨by linarith only [hac],by linarith only [hac]⟩,?_⟩
    linarith only [hac]
  have hs := h4Area_smooth_inverse ordConnected_Ico hnt hrs hp
  have hmap : MapsTo (Function.invFunOn r (Ico a c)) (r '' Ico a c) (Ico a c) :=
    (surjOn_image r (Ico a c)).mapsTo_invFunOn
  have heq : EqOn (Function.invFunOn r (Icc a b)) (Function.invFunOn r (Ico a c)) (r '' Ico a c) := by
    intro x hx
    have hfull : x ∈ r '' Icc a b := image_mono hsub hx
    apply hm.injOn ((surjOn_image r (Icc a b)).mapsTo_invFunOn hfull) (hsub (hmap hx))
    exact ((surjOn_image r (Icc a b)).rightInvOn_invFunOn hfull).trans
      ((surjOn_image r (Ico a c)).rightInvOn_invFunOn hx).symm
  have hc := (hφs.comp hs hmap).congr (fun x hx => congrArg φ (heq hx))
  rwa [himage] at hc

/-- Graph node H4-AREA#interior-smooth, concrete forward datum
(271): the source
interior smoothness outputs and positive radius chart give smoothness in
area radius on [0,r_bg(u_epsilon,0)), including the regular centre. -/
theorem h4Area_forwardDatum_smooth_of_interior_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 1 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ))))=0)
    (hpos : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => rbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0))
    (hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (forwardDatum n rbg φbg V0 ε) (Ico 0 (rbg (Elem.uEps ε,0))) := by
  have ha : -|Elem.uEps ε|^(1/(2*(n:ℝ))) < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hh := h4Area_smooth_comp_inverse ha hV0.le hr hpos hrs hφs
  rw [hcentre] at hh
  exact contDiffOn_const.mul hh

end CriticalCollapse.Upg277
