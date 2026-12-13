module

public import CriticalCollapse.Proofs.Spb235.NoJump

@[expose] public section

namespace CriticalCollapse.Ms237
open Set Filter Topology Geom Spb235

variable {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

/-- Helper (GT-08(a)): along a horizontal segment of `D`,
`∂_v r` is non-increasing in `u` (its `u`-derivative is `∂_u ∂_v r ≤ 0`). -/
theorem partialV_antitoneOn_u (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {v a b : ℝ} (hseg : ∀ s ∈ Icc a b, ((s, v) : ℝ × ℝ) ∈ D) :
    AntitoneOn (fun s => partialV D r (s, v)) (Icc a b) := by
  have hsol := hd.2.2.2.2.2.1
  have huni := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := by
    have hr := hsol.2.2.2.1
    exact hr.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hV : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (by simpa using hr3.of_le (by norm_num)) huni
  have hmaps : MapsTo (fun s : ℝ => ((s, v) : ℝ × ℝ)) (Icc a b) D := fun t ht => hseg t ht
  have hcont : ContinuousOn (fun s => partialV D r (s, v)) (Icc a b) :=
    hV.continuousOn.comp (by fun_prop) hmaps
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
    (f' := fun s => partialU D (partialV D r) (s, v)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact hasDerivWithinAt_uslice
      (hV.differentiableOn (by norm_num) _ (hseg x (Ioo_subset_Icc_self hx)))
      (fun s hs => hseg s (Ioo_subset_Icc_self hs))
  · intro x hx
    rw [interior_Icc] at hx
    exact (BpMon4.gt08_complete hd hΛ).1 _ (hseg x (Ioo_subset_Icc_self hx)) |>.2.1

/-- Helper: along a vertical segment of `D` on which `∂_v r < 0`, `r(u, ·)` is strictly
decreasing. -/
theorem r_strictAntiOn_v (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {u a b : ℝ}
    (hseg : ∀ t ∈ Icc a b, ((u, t) : ℝ × ℝ) ∈ D)
    (hneg : ∀ t ∈ Icc a b, partialV D r (u, t) < 0) :
    StrictAntiOn (fun t => r (u, t)) (Icc a b) := by
  have hmaps : MapsTo (fun s : ℝ => ((u, s) : ℝ × ℝ)) (Icc a b) D := fun t ht => hseg t ht
  have hcont : ContinuousOn (fun t => r (u, t)) (Icc a b) :=
    (r_continuousOn hd).comp (by fun_prop) hmaps
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hcont
    (f' := fun t => partialV D r (u, t)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact hasDerivWithinAt_vslice (r_diffWithinAt hd (hseg x (Ioo_subset_Icc_self hx)))
      (fun s hs => hseg s (Ioo_subset_Icc_self hs))
  · intro x hx
    rw [interior_Icc] at hx
    exact hneg x (Ioo_subset_Icc_self hx)

/-- Helper (GT-08(a),, step 4): if the vertical segments
`{s} × [v',v'']` and `{u₁} × [v',v'']` and the horizontal segments `[u₁,s] × {v}` lie in `D`
(`u₁ ≤ s`), then `r(s,v'') − r(s,v') ≤ r(u₁,v'') − r(u₁,v')`. -/
theorem r_increment_antitone_u (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {u₁ s v' v'' : ℝ} (hus : u₁ ≤ s) (hvv : v' ≤ v'')
    (hbox : ∀ t ∈ Icc u₁ s, ∀ v ∈ Icc v' v'', ((t, v) : ℝ × ℝ) ∈ D) :
    r (s, v'') - r (s, v') ≤ r (u₁, v'') - r (u₁, v') := by
  have hmaps : ∀ u ∈ Icc u₁ s, MapsTo (fun t : ℝ => ((u, t) : ℝ × ℝ)) (Icc v' v'') D :=
    fun u hu t ht => hbox u hu t ht
  -- h(v) := r(s,v) - r(u₁,v) is non-increasing on [v',v'']
  have hcont : ContinuousOn (fun v => r (s, v) - r (u₁, v)) (Icc v' v'') := by
    have h1 : ContinuousOn (fun v => r (s, v)) (Icc v' v'') :=
      (r_continuousOn hd).comp (by fun_prop) (hmaps s ⟨hus, le_rfl⟩)
    have h2 : ContinuousOn (fun v => r (u₁, v)) (Icc v' v'') :=
      (r_continuousOn hd).comp (by fun_prop) (hmaps u₁ ⟨le_rfl, hus⟩)
    exact h1.sub h2
  have hanti : AntitoneOn (fun v => r (s, v) - r (u₁, v)) (Icc v' v'') := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc v' v'') hcont
      (f' := fun v => partialV D r (s, v) - partialV D r (u₁, v)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have hx' : x ∈ Icc v' v'' := Ioo_subset_Icc_self hx
      exact (hasDerivWithinAt_vslice (r_diffWithinAt hd (hbox s ⟨hus, le_rfl⟩ x hx'))
        (fun t ht => hbox s ⟨hus, le_rfl⟩ t (Ioo_subset_Icc_self ht))).sub
        (hasDerivWithinAt_vslice (r_diffWithinAt hd (hbox u₁ ⟨le_rfl, hus⟩ x hx'))
        (fun t ht => hbox u₁ ⟨le_rfl, hus⟩ t (Ioo_subset_Icc_self ht)))
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Icc v' v'' := Ioo_subset_Icc_self hx
      have := partialV_antitoneOn_u hd hΛ (v := x) (a := u₁) (b := s)
        (fun t ht => hbox t ht x hx') ⟨le_rfl, hus⟩ ⟨hus, le_rfl⟩ hus
      simp only at this ⊢
      linarith
  have := hanti ⟨le_rfl, hvv⟩ ⟨hvv, le_rfl⟩ hvv
  simp only at this
  linarith

end CriticalCollapse.Ms237
