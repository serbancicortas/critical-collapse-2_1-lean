module

public import CriticalCollapse.Proofs.Gt214.Extension
public import CriticalCollapse.Proofs.Gt214.Geometry
public import CriticalCollapse.Proofs.Gt214.OpenGlue

@[expose] public section
namespace CriticalCollapse.Gt214
open Set LocRi191 GtCore148

/-- Graph node GT-23, Step 3 ("similarly at
the top"): exchange the two null coordinates of a stepped solution.
The radius parameter is halved so its known lower bound is the full
bound required by the next extension. -/
theorem gt23_swap_step {k : ℕ} {Λ u₁ U v₁ V g : ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ} (hu : u₁ < U) (hv : v₁ < V) (hg : 0 < g)
    (X : RectangleStep k Λ u₁ U v₁ V g Ωd rd φd) :
    ∃ Y : RectangleStep k Λ v₁ V u₁ U (g/2)
        (fun p => Ωd p.swap) (fun p => rd p.swap) (fun p => φd p.swap),
      ∀ p ∈ Icc v₁ V ×ˢ Icc u₁ U, g/2 ≤ Y.radius p := by
  have hs := gt10_swap_solution hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using X.solution)
  let Y : RectangleStep k Λ v₁ V u₁ U (g/2)
      (fun p => Ωd p.swap) (fun p => rd p.swap) (fun p => φd p.swap) := {
    lapse := fun p => X.lapse p.swap
    radius := fun p => X.radius p.swap
    scalar := fun p => X.scalar p.swap
    solution := by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hs
    radiusLower := by
      intro p hp
      have hh := X.radiusLower p.swap ⟨hp.2,hp.1⟩
      linarith
    left := fun u hu' => X.bottom u hu'
    bottom := fun v hv' => X.left v hv' }
  exact ⟨Y,fun p hp => X.radiusLower p.swap ⟨hp.2,hp.1⟩⟩

/-- Graph node GT-23, Steps 3–4:
an extension with strict upper margins contains the original closed
rectangle in the maximal development, including its top and right edges. -/
theorem gt23_closed_of_extendedStep {k : ℕ} {Λ rIn u₁ u₂ U v₁ v₂ V g : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < U) (hv : v₁ < V) (hg : 0 < g) (hsep : U < v₁)
    (hST : Icc u₁ U ×ˢ Icc v₁ V ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ V ⊆ D) (hB : Icc u₁ U ×ˢ {v₁} ⊆ D)
    (X : RectangleStep k Λ u₁ U v₁ V g Ω r φ)
    (hU : u₂ < U) (hV : v₂ ≤ V) (hmargin : v₂ < V ∨ V = 2*rIn) :
    Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ D := by
  have hgate := gt23_openRectangle_in_maximal hmax hu hv hg hsep hST hL hB X
  intro p hp
  have hpS : p ∈ Icc u₁ U ×ˢ Icc v₁ V :=
    ⟨⟨hp.1.1,hp.1.2.trans hU.le⟩,hp.2.1,hp.2.2.trans hV⟩
  by_cases hpu : p.1 = u₁
  · exact hL ⟨hpu,hpS.2⟩
  by_cases hpv : p.2 = v₁
  · exact hB ⟨hpS.1,hpv⟩
  exact hgate p hpS (lt_of_le_of_ne hp.1.1 (fun he => hpu he.symm)) (hp.1.2.trans_lt hU)
    (lt_of_le_of_ne hp.2.1 (fun he => hpv he.symm))
    (hmargin.imp (fun hh => hp.2.2.trans_lt hh) id)

/-- Graph node GT-23: every closed
rectangle in T whose left and bottom edges lie in a maximal development
and whose known radius has positive infimum lies wholly in that
development. The hypotheses also force the rectangle off the centre.
The standing assumption Λ < 0 is. Degenerate
rectangles are included, and the top edge may be I_T. -/
theorem gt23 {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ D ∧ u₂ < v₁ := by
  have hu : u₁ ≤ u₂ := by
    by_contra hn
    have he : Icc u₁ u₂ = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hn)
    simp only [he,empty_prod,empty_inter,image_empty,Real.sInf_empty] at hgap
    linarith
  have hv : v₁ ≤ v₂ := by
    by_contra hn
    have he : Icc v₁ v₂ = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hn)
    simp only [he,prod_empty,empty_inter,image_empty,Real.sInf_empty] at hgap
    linarith
  have hsep := gt23_rectangle_offCentre hmax.1 hu hv hRT hB hgap
  refine ⟨?_,hsep⟩
  by_cases hu' : u₁ < u₂
  swap
  · intro p hp
    exact hL ⟨by change p.1 = u₁; linarith [hp.1.1,hp.1.2],hp.2⟩
  by_cases hv' : v₁ < v₂
  swap
  · intro p hp
    exact hB ⟨hp.1,by change p.2 = v₁; linarith [hp.2.1,hp.2.2]⟩
  let g := sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))
  obtain ⟨-, -, X, hfull, -, -, -, -⟩ :=
    Smr207.gt23_steppingBootstrap hmax hΛ hu' hv' hRT hL hB hgap
  obtain ⟨B,w,huB,hBs,hw,hcollar⟩ := gt23_bottom_extension_collar hmax.1 hu' hv' hsep hRT hB
  have hbottom := Model2.isDoubleNullSolution_mono hmax.1.2.2.2.2.2.1 hcollar
    ((uniqueDiffOn_Icc (hu'.trans huB)).prod (uniqueDiffOn_Icc hw))
  obtain ⟨b,hub,hbB,⟨Xe⟩⟩ := gt23_extend_right hu' huB hv' hw hgap hbottom X hfull
  have hub' : u₁ < b := hu'.trans hub
  have hbs : b < v₁ := hbB.trans hBs
  have hBext : Icc u₁ b ×ˢ {v₁} ⊆ D := fun p hp =>
    hcollar ⟨⟨hp.1.1,hp.1.2.trans hbB.le⟩,by rw [hp.2]; exact ⟨le_rfl,hw.le⟩⟩
  have hc := hRT (show ((u₁,v₂) : ℝ × ℝ) ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂ from
    ⟨⟨le_rfl,hu⟩,hv,le_rfl⟩)
  have hST : Icc u₁ b ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn := fun p hp =>
    ⟨hc.1.trans hp.1.1,(hp.1.2.trans hbs.le).trans hp.2.1,hp.2.2.trans hc.2.2⟩
  by_cases htop : v₂ = 2*rIn
  · exact gt23_closed_of_extendedStep hmax hub' hv' hgap hbs hST hL hBext Xe
      hub le_rfl (Or.inr htop)
  obtain ⟨V,a,hvV,hVtop,hua,hau,hleft⟩ := gt23_left_extension_collar hmax.1 hu' hv'
    hsep (lt_of_le_of_ne hc.2.2 htop) hRT hL
  have hleftSol := Model2.isDoubleNullSolution_mono hmax.1.2.2.2.2.2.1 hleft
    ((uniqueDiffOn_Icc hua).prod (uniqueDiffOn_Icc (hv'.trans hvV)))
  have hleftSwap := gt10_swap_solution hua.ne (hv'.trans hvV).ne
    (by simpa only [uIcc_of_le hua.le,uIcc_of_le (hv'.trans hvV).le] using hleftSol)
  obtain ⟨Xs,hXsfull⟩ := gt23_swap_step hub' hv' hgap Xe
  obtain ⟨c,hvc,hcV,⟨Xt⟩⟩ := gt23_extend_right hv' hvV hub' hua
    (by dsimp [g]; linarith [hgap] : 0 < g/2)
    (by simpa only [uIcc_of_le hua.le,uIcc_of_le (hv'.trans hvV).le] using hleftSwap)
    Xs hXsfull
  obtain ⟨Xf,-⟩ := gt23_swap_step (hv'.trans hvc) hub'
    (by dsimp [g]; linarith [hgap] : 0 < g/2) Xt
  have Xfinal : RectangleStep k Λ u₁ b v₁ c ((g/2)/2) Ω r φ := by
    simpa only [Prod.swap_swap] using Xf
  have hST' : Icc u₁ b ×ˢ Icc v₁ c ⊆ domainOfDependence rIn := fun p hp =>
    ⟨hc.1.trans hp.1.1,(hp.1.2.trans hbs.le).trans hp.2.1,
      hp.2.2.trans (hcV.le.trans hVtop.le)⟩
  have hLext : {u₁} ×ˢ Icc v₁ c ⊆ D := fun p hp =>
    hleft ⟨by rw [hp.1]; exact ⟨le_rfl,hua.le⟩,hp.2.1,hp.2.2.trans hcV.le⟩
  exact gt23_closed_of_extendedStep hmax hub' (hv'.trans hvc)
    (by dsimp [g]; linarith [hgap] : 0 < (g/2)/2) hbs hST' hLext hBext Xfinal
    hub hvc.le (Or.inl hvc)

end CriticalCollapse.Gt214
