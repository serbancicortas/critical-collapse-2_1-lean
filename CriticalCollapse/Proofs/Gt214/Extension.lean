module

public import CriticalCollapse.Proofs.Smr207.Step

@[expose] public section
namespace CriticalCollapse.Gt214
open Set LocRi191 GtCore148 Gt10Fix169 Goursat

/-- Graph node GT-23, Step 3: a closed
positive-radius solution extends a positive distance beyond its right
edge when the original bottom data extend beyond that edge. All edge
regularity, Ray constraints and numerical controls are derived from the
two supplied classical solutions. -/
theorem gt23_extend_right {k : ℕ} {Λ u₁ s B v₁ v₂ w g : ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (hu : u₁ < s) (hsB : s < B) (hv : v₁ < v₂) (hw : v₁ < w) (hg : 0 < g)
    (hbottom : IsDoubleNullSolution k Λ (Icc u₁ B ×ˢ Icc v₁ w) Ωd rd φd)
    (X : RectangleStep k Λ u₁ s v₁ v₂ g Ωd rd φd)
    (hfull : ∀ p ∈ Icc u₁ s ×ˢ Icc v₁ v₂, g ≤ X.radius p) :
    ∃ b : ℝ, s < b ∧ b < B ∧
      Nonempty (RectangleStep k Λ u₁ b v₁ v₂ g Ωd rd φd) := by
  let R := Icc u₁ s ×ˢ Icc v₁ v₂
  let ω := fun p => Real.log (X.lapse p)
  have hRu : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast X.solution.1
  have hr2 : ContDiffOn ℝ 2 X.radius R := X.solution.2.2.2.1.of_le (by
    exact_mod_cast (by have := X.solution.1; omega : 2 ≤ k+1))
  have hω2 : ContDiffOn ℝ 2 ω R :=
    (X.solution.2.2.1.log (fun p hp => (X.solution.2.2.2.2.2.1 p hp).ne')).of_le hk
  have hφ2 : ContDiffOn ℝ 2 X.scalar R := X.solution.2.2.2.2.1.of_le hk
  have hrV := (Calc.contDiffOn_partialV (n := 1) hRu hr2).continuousOn
  have hωV := (Calc.contDiffOn_partialV (n := 1) hRu hω2).continuousOn
  have hφV := (Calc.contDiffOn_partialV (n := 1) hRu hφ2).continuousOn
  obtain ⟨CL,hCL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hr2.continuousOn.prodMk (hω2.continuousOn.prodMk (hφ2.continuousOn.prodMk
      (hrV.prodMk (hωV.prodMk hφV)))))
  have hval : ∀ p ∈ R, |X.radius p| ≤ CL ∧ |ω p| ≤ CL ∧ |X.scalar p| ≤ CL := by
    intro p hp
    have h := hCL p hp
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hder : ∀ p ∈ R, |partialV R X.radius p| ≤ CL ∧ |partialV R ω p| ≤ CL ∧
      |partialV R X.scalar p| ≤ CL := by
    intro p hp
    have h := hCL p hp
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
    exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  let XB := fun u => (rd (u,v₁),Real.log (Ωd (u,v₁)),φd (u,v₁))
  have hdataB := gt23_rectangle_edgeData (hu.trans hsB).ne hw.ne
    (by simpa only [uIcc_of_le (hu.trans hsB).le,uIcc_of_le hw.le] using hbottom)
  have hXB1 : ContDiffOn ℝ 1 XB (Icc u₁ B) := by
    have h := hdataB.1.of_le (show (1 : WithTop ℕ∞) ≤ k by
      exact_mod_cast (by have := X.solution.1; omega : 1 ≤ k))
    simpa only [uIcc_of_le (hu.trans hsB).le] using h
  obtain ⟨CB,hCB,hCBbound⟩ := gt23_bottom_subinterval_control (hu.trans hsB) hXB1
  let C := max CB CL
  have hC : 0 ≤ C := hCB.le.trans (le_max_left _ _)
  obtain ⟨h,hh,hget⟩ := gt23_uniform_goursat_width Λ g (v₂-v₁) C hg
    (sub_nonneg.mpr hv.le) hC
  let e := min ((s-u₁)/2) (h/4)
  let f := min ((B-s)/2) (h/4)
  let a := s-e
  let b := s+f
  have he : 0 < e := lt_min (by linarith) (by positivity)
  have hf : 0 < f := lt_min (by linarith) (by positivity)
  have hea : e ≤ (s-u₁)/2 := min_le_left _ _
  have heh : e ≤ h/4 := min_le_right _ _
  have hfb : f ≤ (B-s)/2 := min_le_left _ _
  have hfh : f ≤ h/4 := min_le_right _ _
  have hua : u₁ ≤ a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  have hbB : b < B := by dsimp [b]; linarith
  have hab : a < b := has.trans hsb
  have hshort : b-a ≤ h := by dsimp [a,b]; linarith
  have hsubB : Icc a b ×ˢ Icc v₁ w ⊆ Icc u₁ B ×ˢ Icc v₁ w :=
    fun p hp => ⟨⟨hua.trans hp.1.1,hp.1.2.trans hbB.le⟩,hp.2⟩
  have hsolB := Model2.isDoubleNullSolution_mono hbottom hsubB
    ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hw))
  have hdataB' := gt23_rectangle_edgeData hab.ne hw.ne
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hw.le] using hsolB)
  have hsubL : Icc a s ×ˢ Icc v₁ v₂ ⊆ R :=
    fun p hp => ⟨⟨hua.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hsolL := Model2.isDoubleNullSolution_mono X.solution hsubL
    ((uniqueDiffOn_Icc has).prod (uniqueDiffOn_Icc hv))
  have hdataL := gt23_rectangle_edgeData has.ne hv.ne
    (by simpa only [uIcc_of_le has.le,uIcc_of_le hv.le] using hsolL)
  let XL := fun v => (X.radius (a,v),Real.log (X.lapse (a,v)),X.scalar (a,v))
  have hcorner : XB a = XL v₁ := by
    have heq := X.bottom a ⟨hua,has.le⟩
    dsimp [XB,XL]; rw [heq.1,heq.2.1,heq.2.2]
  have hnorm : gt10DataNorm a b v₁ v₂ XB XL ≤ C := by
    have hBnd := hCBbound a b hua hab hbB.le
    have hLnd := gt23_traceV_norms (u₀ := u₁) (u₁ := s) hv.ne
      (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hr2)
      (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hω2)
      (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hφ2)
      (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hval)
      (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hder)
      (u := a) (by rw [uIcc_of_le hu.le]; exact ⟨hua,has.le⟩)
    apply gt23_dataNorm_upper
    · intro u hu'; exact (hBnd u (by simpa only [uIcc_of_le hab.le] using hu')).1.trans (le_max_left _ _)
    · intro u hu'
      simpa only [uIcc_of_le hab.le] using
        (hBnd u (by simpa only [uIcc_of_le hab.le] using hu')).2.trans (le_max_left CB CL)
    · intro v hv'; exact (hLnd v hv').1.trans (le_max_right _ _)
    · intro v hv'; exact (hLnd v hv').2.trans (le_max_right _ _)
  obtain ⟨Y,hY,hpos,hYL,hYB⟩ := hget k X.solution.1 a b v₁ v₂ XB XL hab.ne hv.ne
    hcorner (fun v hv' => hfull (a,v) ⟨⟨hua,has.le⟩,by simpa only [uIcc_of_le hv.le] using hv'⟩)
    hdataB'.1 hdataL.2.1 hdataB'.2.2.1 hdataL.2.2.2.1
    hdataB'.2.2.2.2.1 hdataL.2.2.2.2.2
    (by rw [abs_of_nonneg (sub_nonneg.mpr hv.le)]) hnorm
    (by rwa [abs_of_nonneg (sub_nonneg.mpr hab.le)])
  have hΩd : ∀ u ∈ Icc a b, 0 < Ωd (u,v₁) := fun u hu' =>
    hbottom.2.2.2.2.2.1 _ ⟨⟨hua.trans hu'.1,hu'.2.trans hbB.le⟩,le_rfl,hw.le⟩
  refine ⟨b,hsb,hbB,Smr207.step_strip_glue (Y := Y) hg hua has hsb hv X ?_ ?_ ?_ ?_ hΩd⟩
  · simpa only [uIcc_of_le hab.le,uIcc_of_le hv.le] using hY
  · simpa only [uIcc_of_le hab.le,uIcc_of_le hv.le] using hpos
  · simpa only [XL,uIcc_of_le hv.le] using hYL
  · simpa only [XB,uIcc_of_le hab.le] using hYB

end CriticalCollapse.Gt214
