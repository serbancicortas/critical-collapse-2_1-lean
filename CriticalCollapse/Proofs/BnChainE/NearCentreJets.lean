module

public import CriticalCollapse.Proofs.BnChainE.NearCentreComparison
public import CriticalCollapse.Proofs.BnChainE.TopDataRegularity
public import CriticalCollapse.Proofs.Bnc238.SumNorm

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Loc4 Loc4b GtCt14 CentreExt

/-- Graph node BND-NC, lower-order recovery in a uniform
small triangle. The exact
second-jet bound and centre zero/first traces give all C2 jets. -/
theorem bndNc_second_to_jet {t₀ δ A B : ℝ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ))
    (hc : ∀ t, (0,t) ∈ deltaJ t₀ δ → |f (0,t)| ≤ B ∧
      ∀ d, |pd (deltaJ t₀ δ) d f (0,t)| ≤ B)
    (h2 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ f) p| ≤ A) :
    JetDist 2 (deltaJ t₀ δ) f (fun _ => 0) (A+2*B) := by
  have hh := bndNc_lower_orders hδ hA hB hf hc h2
  have hhalf : 0 ≤ δ/2 ∧ δ/2 ≤ 1 := ⟨by positivity,by linarith⟩
  apply jetBound_two
  · intro p hp
    have hprod : (B+A*(δ/2))*(δ/2) ≤ B+A :=
      (mul_le_mul_of_nonneg_left hhalf.2 (by positivity)).trans (by nlinarith)
    linarith [(hh p hp).1]
  · intro p hp d
    have hh' := (hh p hp).2.1 d
    nlinarith
  · intro p hp d₁ d₂
    linarith [h2 p hp d₁ d₂]

/-- Graph node BND-NC, second derivatives of actual
differences. -/
theorem bndNc_pd2_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) (d₁ d₂ : Bool) :
    pd D d₁ (pd D d₂ (fun q => f q-g q)) p =
      pd D d₁ (pd D d₂ f) p-pd D d₁ (pd D d₂ g) p := by
  have he : EqOn (pd D d₂ (fun q => f q-g q)) (fun q => pd D d₂ f q-pd D d₂ g q) D :=
    fun q hq => pd_sub hD d₂ (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero) hq
  rw [pd_congr d₁ he hp,pd_sub hD d₁
    ((pd_contDiffOn hD hf d₂).differentiableOn one_ne_zero)
    ((pd_contDiffOn hD hg d₂).differentiableOn one_ne_zero) hp]

/-- Graph node BND-NC, the time derivative of the actual
centre trace, including endpoints. -/
theorem bndNc_centre_time_derivative {t₀ δ : ℝ} {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (htrace : ∀ t ∈ Icc t₀ (t₀+δ), f (0,t)=F t) {t : ℝ} (ht : t ∈ Icc t₀ (t₀+δ)) :
    partialV (deltaJ t₀ δ) f (0,t) = derivWithin F (Icc t₀ (t₀+δ)) t := by
  have he := bndData_fibre_derivative (by linarith : t₀ < t₀+δ)
    (hf.differentiableOn one_ne_zero)
    (fun s => (hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_id s))
    (fun s hs => Bnc238.mem_deltaJ_gamma hδ hs) ht
  change derivWithin (fun s => f (0,s)) (Icc t₀ (t₀+δ)) t = partialV (deltaJ t₀ δ) f (0,t) at he
  rw [derivWithin_congr htrace (htrace t ht)] at he
  exact he.symm

/-- Graph node BND-NC, the full lower-triangle C2 bound
. The GT-CT-14 top norm and
the C2 data difference control all three fields through order two.
All centre jets are derived from the actual solution classes.
There is no independently assumed centre-jet comparison. -/
theorem bndNc_class_full_jets {Λ t₀ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let C := topTripleDistance (deltaJ t₀ δ) X Y+2*fC2Norm t₀ δ (fun t => F t-G t)
    JetDist 2 (deltaJ t₀ δ) X.1 Y.1 C ∧
      JetDist 2 (deltaJ t₀ δ) X.2.1 Y.2.1 C ∧ JetDist 2 (deltaJ t₀ δ) X.2.2 Y.2.2 C := by
  let D := deltaJ t₀ δ
  let A := topTripleDistance D X Y
  let B := fC2Norm t₀ δ (fun t => F t-G t)
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have hDc := isCompact_deltaJ t₀ δ
  have crX : ContDiffOn ℝ 3 X.1 D := hX.1
  have crY : ContDiffOn ℝ 3 Y.1 D := hY.1
  have cwX : ContDiffOn ℝ 2 X.2.1 D := hX.2.1
  have cwY : ContDiffOn ℝ 2 Y.2.1 D := hY.2.1
  have cfX : ContDiffOn ℝ 2 X.2.2 D := hX.2.2.1
  have cfY : ContDiffOn ℝ 2 Y.2.2 D := hY.2.2.1
  have nr := Inv.fieldOrderNorm_nonneg 3 D (fun q => X.1 q-Y.1 q)
  have nw := Inv.fieldOrderNorm_nonneg 2 D (fun q => X.2.1 q-Y.2.1 q)
  have nf := Inv.fieldOrderNorm_nonneg 2 D (fun q => X.2.2 q-Y.2.2 q)
  have hA : 0 ≤ A := by dsimp [A,topTripleDistance]; linarith
  have hB : 0 ≤ B := fC2Norm_nonneg _ _ _
  have JX := fun (t : ℝ) (ht : t ∈ Icc t₀ (t₀+δ)) => Bnc238.classUJ_gamma_jets hδ hX ht
  have JY := fun (t : ℝ) (ht : t ∈ Icc t₀ (t₀+δ)) => Bnc238.classUJ_gamma_jets hδ hY ht
  have rfirst (Z : Triple) {H : ℝ → ℝ} (hZ : Z ∈ classUJ Λ H t₀ δ) (t : ℝ)
      (ht : t ∈ Icc t₀ (t₀+δ)) (d : Bool) : pd D d Z.1 (0,t) = if d then 1 else 0 := by
    have hh := (Bnc238.classUJ_gamma_jets hδ hZ ht).1
    cases d
    · exact hh.2.2.1
    · exact hh.2.1
  have rsecond (Z : Triple) {H : ℝ → ℝ} (hZ : Z ∈ classUJ Λ H t₀ δ) (t : ℝ)
      (ht : t ∈ Icc t₀ (t₀+δ)) (d₁ d₂ : Bool) : pd D d₁ (pd D d₂ Z.1) (0,t)=0 := by
    have hh := (Bnc238.classUJ_gamma_jets hδ hZ ht).1
    cases d₁ <;> cases d₂
    · exact hh.2.2.2.2.2.2
    · exact hh.2.2.2.2.2.1
    · exact hh.2.2.2.2.1
    · exact hh.2.2.2.1
  have rcentre : ∀ t, (0,t) ∈ D → |X.1 (0,t)-Y.1 (0,t)| ≤ 0 ∧
      ∀ d, |pd D d (fun q => X.1 q-Y.1 q) (0,t)| ≤ 0 := by
    intro t ht
    have hti := Bnc238.gamma_of_mem_deltaJ ht
    refine ⟨by rw [(JX t hti).1.1,(JY t hti).1.1]; simp,?_⟩
    intro d
    rw [pd_sub hD d (crX.differentiableOn (by norm_num))
      (crY.differentiableOn (by norm_num)) ht]
    change |pd D d X.1 (0,t)-pd D d Y.1 (0,t)| ≤ 0
    rw [rfirst X hX t hti d,rfirst Y hY t hti d]
    simp
  have rcentre2 : ∀ t, (0,t) ∈ D → ∀ d₁ d₂,
      pd D d₁ (pd D d₂ (fun q => X.1 q-Y.1 q)) (0,t)=0 := by
    intro t ht d₁ d₂
    have hti := Bnc238.gamma_of_mem_deltaJ ht
    rw [bndNc_pd2_sub hD (crX.of_le (by norm_num)) (crY.of_le (by norm_num)) ht d₁ d₂,
      rsecond X hX t hti d₁ d₂,rsecond Y hY t hti d₁ d₂,sub_self]
  have rthird : ∀ p ∈ D, ∀ d₁ d₂ d₃,
      |pd D d₁ (pd D d₂ (pd D d₃ (fun q => X.1 q-Y.1 q))) p| ≤ A := by
    intro p hp d₁ d₂ d₃
    have hh := Bnc238.abs_pd3_le_fieldOrderNorm hDc hD (crX.sub crY) hp d₁ d₂ d₃
    dsimp [A,topTripleDistance]
    linarith
  have rtwo := bndNc_radius_second hδ hA (crX.sub crY) rcentre2 rthird
  have rj : JetDist 2 D (fun q => X.1 q-Y.1 q) (fun _ => 0) A := by
    simpa only [mul_zero,add_zero] using bndNc_second_to_jet hδ hδ2 hA le_rfl
      ((crX.sub crY).of_le (by norm_num)) rcentre (fun p hp d₁ d₂ =>
        (rtwo p hp d₁ d₂).trans (by nlinarith))
  have wcentre : ∀ t, (0,t) ∈ D → |X.2.1 (0,t)-Y.2.1 (0,t)| ≤ 0 ∧
      ∀ d, |pd D d (fun q => X.2.1 q-Y.2.1 q) (0,t)| ≤ 0 := by
    intro t ht
    have hti := Bnc238.gamma_of_mem_deltaJ ht
    refine ⟨by rw [(JX t hti).2.1.1,(JY t hti).2.1.1]; simp,?_⟩
    intro d
    rw [pd_sub hD d (cwX.differentiableOn two_ne_zero) (cwY.differentiableOn two_ne_zero) ht]
    cases d
    · change |partialV D X.2.1 (0,t)-partialV D Y.2.1 (0,t)| ≤ 0
      rw [(JX t hti).2.1.2.2,(JY t hti).2.1.2.2]; simp
    · change |partialU D X.2.1 (0,t)-partialU D Y.2.1 (0,t)| ≤ 0
      rw [(JX t hti).2.1.2.1,(JY t hti).2.1.2.1]; simp
  have wtwo : ∀ p ∈ D, ∀ d₁ d₂, |pd D d₁ (pd D d₂ (fun q => X.2.1 q-Y.2.1 q)) p| ≤ A := by
    intro p hp d₁ d₂
    have hh := Bnc238.abs_pd2_le_fieldOrderNorm hDc hD (cwX.sub cwY) hp d₁ d₂
    dsimp [A,topTripleDistance]
    linarith
  have wj : JetDist 2 D (fun q => X.2.1 q-Y.2.1 q) (fun _ => 0) A := by
    simpa only [mul_zero,add_zero] using
      bndNc_second_to_jet hδ hδ2 hA le_rfl (cwX.sub cwY) wcentre wtwo
  have ftrace : ∀ t ∈ Icc t₀ (t₀+δ), X.2.2 (0,t)-Y.2.2 (0,t)=F t-G t :=
    fun t ht => by rw [(JX t ht).2.2.1,(JY t ht).2.2.1]
  have fcentre : ∀ t, (0,t) ∈ D → |X.2.2 (0,t)-Y.2.2 (0,t)| ≤ B ∧
      ∀ d, |pd D d (fun q => X.2.2 q-Y.2.2 q) (0,t)| ≤ B := by
    intro t ht
    have hti := Bnc238.gamma_of_mem_deltaJ ht
    refine ⟨?_,?_⟩
    · rw [ftrace t hti]
      exact abs_iteratedDerivWithin_le_fC2Norm hδ (hF.sub hG) (j := 0) (by norm_num) hti
    · intro d
      cases d
      · change |partialV D (fun q => X.2.2 q-Y.2.2 q) (0,t)| ≤ B
        rw [bndNc_centre_time_derivative hδ ((cfX.sub cfY).of_le (by norm_num)) ftrace hti]
        simpa only [iteratedDerivWithin_one] using
          abs_iteratedDerivWithin_le_fC2Norm hδ (hF.sub hG) (j := 1) (by norm_num) hti
      · rw [pd_sub hD true (cfX.differentiableOn two_ne_zero) (cfY.differentiableOn two_ne_zero) ht]
        change |partialU D X.2.2 (0,t)-partialU D Y.2.2 (0,t)| ≤ B
        rw [(JX t hti).2.2.2,(JY t hti).2.2.2]
        simpa using hB
  have ftwo : ∀ p ∈ D, ∀ d₁ d₂, |pd D d₁ (pd D d₂ (fun q => X.2.2 q-Y.2.2 q)) p| ≤ A := by
    intro p hp d₁ d₂
    have hh := Bnc238.abs_pd2_le_fieldOrderNorm hDc hD (cfX.sub cfY) hp d₁ d₂
    dsimp [A,topTripleDistance]
    linarith
  have fj := bndNc_second_to_jet hδ hδ2 hA hB (cfX.sub cfY) fcentre ftwo
  refine ⟨jetDist_of_sub hD (crX.of_le (by norm_num)) (crY.of_le (by norm_num))
    (rj.mono (by linarith)),jetDist_of_sub hD cwX cwY (wj.mono (by linarith)),
    jetDist_of_sub hD cfX cfY fj⟩

end CriticalCollapse.BnChainE
