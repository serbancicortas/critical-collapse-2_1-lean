module

public import CriticalCollapse.Proofs.RiiEps.BackgroundCarrier

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-BGREG (review C-BG; BRANCH-ZERO L.445-458),
coordinate helper: monotonicity of the inverse negative power chart includes
its closed endpoint V=0. -/
theorem background_inverse_chart_strictMono {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (B0.b0vOfV n) (Iic 0) := by
  intro x hx y hy hxy
  have hn0 : 0 < (2*(n : ℝ)) := by exact_mod_cast (show 0 < 2*n by omega)
  have hab : |y| < |x| := by
    rw [abs_of_nonpos hy,abs_of_nonpos (hxy.le.trans hy)]
    linarith
  exact neg_lt_neg (Real.rpow_lt_rpow (abs_nonneg y) hab hn0)

/-- Graph node RIIE1-BGREG (source negative chart), inverse at the centre
endpoint. The real-power identity uses n>0, including all source n>=4. -/
theorem background_inverse_chart_center {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ} (hu : u < 0) :
    B0.b0vOfV n (B0.b0VGamma n u) = u := by
  have hn0 : (2*(n : ℝ)) ≠ 0 := by positivity
  unfold B0.b0vOfV B0.b0VGamma B0.b0Vchart
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),one_div,
    Real.rpow_inv_rpow (abs_nonneg u) hn0,abs_of_neg hu,neg_neg]

/-- Graph node RIIE1-BGREG (BRANCH-ZERO L.445-458), actual cone chart:
B0-SOL smoothness, the complete MONO lower derivative clause and EXTPOS
make the selected background radius strictly increasing on its whole closed
incoming cone, including both the centre endpoint and the V=0 seam. -/
theorem background_radius_strictMono
    {n : ℕ} (hn : 1 ≤ n) {L uIn V0 : ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    {Omega2 r phi : ℝ × ℝ → ℝ}
    (sol : IsDoubleNullSolution 3 L (B0.b0P n uIn V0) Omega2 r phi)
    (smooth : ContDiffOn ℝ 3 (r ∘ B0.toUV n) (B0.b0D uIn))
    (mono : ∀ p ∈ B0.b0D uIn,
      1/2 ≤ partialV (B0.b0D uIn) (r ∘ B0.toUV n) p)
    (extpos : ∀ p ∈ B0.regionExt uIn V0,
      0 < partialV (B0.b0P n uIn V0) r p) :
    StrictMonoOn (fun V => r (uIn,V)) (Icc (B0.b0VGamma n uIn) V0) := by
  have hq := B0.chartExp_pos hn
  have hz : B0.b0Vchart n 0 = 0 := by
    unfold B0.b0Vchart
    rw [abs_zero,Real.zero_rpow hq.ne',neg_zero]
  have hGamma : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg huIn
  have hmap : MapsTo (fun v => (uIn,B0.b0Vchart n v)) (Icc uIn 0)
      (B0.b0P n uIn V0) := by
    intro v hv
    by_cases hv0 : v < 0
    · exact ⟨le_rfl,huIn,(B0.b0Vchart_le_iff hn huIn hv0).2 hv.1,
        (B0.b0Vchart_neg hv0).le.trans hV0.le⟩
    · have heq : v = 0 := by linarith [hv.2]
      subst v
      exact ⟨le_rfl,huIn,by simpa only [hz] using hGamma.le,by simpa only [hz] using hV0.le⟩
  have hchart : Continuous (B0.b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).neg
  have hc : ContinuousOn (fun v => r (uIn,B0.b0Vchart n v)) (Icc uIn 0) :=
    sol.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk hchart).continuousOn hmap
  have hder : ∀ v ∈ Ioo uIn 0,
      HasDerivWithinAt (fun v => r (uIn,B0.b0Vchart n v))
        (partialV (B0.b0D uIn) (r ∘ B0.toUV n) (uIn,v)) (Ioo uIn 0) v := by
    intro v hv
    have hmapD : MapsTo (fun v : ℝ => (uIn,v)) (Ioo uIn 0) (B0.b0D uIn) := by
      intro t ht
      exact ⟨le_rfl,ht.1.le,ht.2⟩
    have hd := ((smooth (uIn,v) (hmapD hv)).differentiableWithinAt
      (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).hasFDerivWithinAt
    have hl : HasDerivWithinAt (fun v : ℝ => (uIn,v)) ((0 : ℝ),1) (Ioo uIn 0) v :=
      (hasDerivWithinAt_const v (Ioo uIn 0) uIn).prodMk
        (hasDerivWithinAt_id v (Ioo uIn 0))
    exact hd.comp_hasDerivWithinAt v hl hmapD
  have hinc : StrictMonoOn (fun v => r (uIn,B0.b0Vchart n v)) (Icc uIn 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc
      (f' := fun v => partialV (B0.b0D uIn) (r ∘ B0.toUV n) (uIn,v))
    · simpa only [interior_Icc] using hder
    · intro v hv
      rw [interior_Icc] at hv
      linarith [mono (uIn,v) ⟨le_rfl,hv.1.le,hv.2⟩]
  have hinv := background_inverse_chart_strictMono hn
  have hcenter := background_inverse_chart_center hn huIn
  have hneg : StrictMonoOn (fun V => r (uIn,V)) (Icc (B0.b0VGamma n uIn) 0) := by
    have hinv0 : B0.b0vOfV n 0 = 0 := by
      unfold B0.b0vOfV
      rw [abs_zero,Real.zero_rpow (by positivity : 2*(n : ℝ) ≠ 0),neg_zero]
    have hinverse : ∀ V ∈ Icc (B0.b0VGamma n uIn) 0,
        B0.b0Vchart n (B0.b0vOfV n V) = V := by
      intro V hV
      rcases lt_or_eq_of_le hV.2 with h | rfl
      · exact B0.b0Vchart_b0vOfV hn h
      · rw [hinv0,hz]
    have hmaps : MapsTo (B0.b0vOfV n) (Icc (B0.b0VGamma n uIn) 0) (Icc uIn 0) := by
      intro V hV
      constructor
      · rw [← hcenter]
        exact hinv.monotoneOn hGamma.le hV.2 hV.1
      · rw [← hinv0]
        exact hinv.monotoneOn hV.2 le_rfl hV.2
    intro x hx y hy hxy
    have hh := hinc (hmaps hx) (hmaps hy) (hinv hx.2 hy.2 hxy)
    simpa only [hinverse x hx,hinverse y hy] using hh
  have hmapExt : MapsTo (fun V : ℝ => (uIn,V)) (Icc 0 V0) (B0.b0P n uIn V0) := by
    intro V hV
    exact ⟨le_rfl,huIn,hGamma.le.trans hV.1,hV.2⟩
  have hr := sol.2.2.2.1
  have hslice : ContDiffOn ℝ 4 (fun V => r (uIn,V)) (Icc 0 V0) :=
    hr.comp (by fun_prop) hmapExt
  have hderExt : ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun V => r (uIn,V))
        (partialV (B0.b0P n uIn V0) r (uIn,V)) (Icc 0 V0) V := by
    intro V hV
    have hline : HasDerivWithinAt (fun V : ℝ => (uIn,V)) ((0 : ℝ),1) (Icc 0 V0) V :=
      (hasDerivWithinAt_const V (Icc 0 V0) uIn).prodMk (hasDerivWithinAt_id V (Icc 0 V0))
    exact ((hr (uIn,V) (hmapExt hV)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt V hline hmapExt
  have hpos : StrictMonoOn (fun V => r (uIn,V)) (Icc 0 V0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 V0) hslice.continuousOn
      (fun V hV => (hderExt V (interior_subset hV)).mono interior_subset)
      (fun V hV => extpos (uIn,V) ⟨le_rfl,huIn,(interior_subset hV).1,(interior_subset hV).2⟩)
  have hunion := hneg.union hpos
    (show IsGreatest (Icc (B0.b0VGamma n uIn) 0) 0 from ⟨⟨hGamma.le,le_rfl⟩,fun _ h => h.2⟩)
    (show IsLeast (Icc 0 V0) 0 from ⟨⟨le_rfl,hV0.le⟩,fun _ h => h.1⟩)
  apply hunion.mono
  intro V hV
  rcases le_total V 0 with h | h
  · exact Or.inl ⟨hV.1,h⟩
  · exact Or.inr ⟨h,hV.2⟩

/-- Graph nodes RIIE1-BGREG / RIIE1-CIN (BRANCH-ZERO L474-479):
the source inverse datum evaluates to the actual scalar at every physical
background radius. This includes the centre and both outer endpoints. -/
theorem backgroundConeData_at_radius
    {n : ℕ} {uIn V0 V : ℝ} {r phi : ℝ × ℝ → ℝ}
    (hinc : StrictMonoOn (fun W => r (uIn,W)) (Icc (B0.b0VGamma n uIn) V0))
    (hV : V ∈ Icc (B0.b0VGamma n uIn) V0) :
    backgroundConeData n uIn V0 r phi (r (uIn,V)) = phi (uIn,V) := by
  have hdouble : InjOn (fun W => 2*r (uIn,W)) (Icc (B0.b0VGamma n uIn) V0) := by
    intro x hx y hy hxy
    apply hinc.injOn hx hy
    linarith
  unfold backgroundConeData
  rw [hdouble.leftInvOn_invFunOn hV]

end CriticalCollapse.RiiEps
