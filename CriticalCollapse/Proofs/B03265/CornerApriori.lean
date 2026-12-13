module

public import CriticalCollapse.Proofs.B03265.CornerRectSecondBound
public import CriticalCollapse.Proofs.B03265.CornerRectLow
public import CriticalCollapse.Proofs.B03265.CornerMetricBounds
public import CriticalCollapse.Proofs.B03265.CornerRadiusJets
public import CriticalCollapse.Proofs.B03265.CornerSecondActualBound
public import CriticalCollapse.Proofs.B03265.CornerJetNorm

@[expose] public section
namespace CriticalCollapse.B03265
open Set Ode4 Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, actual improving estimate: under the continuity bootstrap, the actual solution on an
arbitrary rectangle satisfies all four source clauses with an explicit
constant depending only on B and |Λ|. Only first log-lapse and second
radius bootstrap bounds are used; the C²/C³ bounds are conclusions. -/
theorem bnc0903_rectangle_apriori {Λ c x y B N : ℝ}
    (hΛ : Λ < 0) (hx : 0 < x) (hy : 0 < y) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hsize : x+y ≤ 1) (hsmall : N*(x+y) ≤ 27/2000)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (hr0 : r (c,c)=0)
    (hU0 : partialU (cornerNullRectangle c x y) r (c,c)=-(1/2:ℝ))
    (hV0 : partialV (cornerNullRectangle c x y) r (c,c)=(1/2:ℝ))
    (hφ0 : |φ (c,c)| ≤ B) (hω0 : |Real.log (Ω2 (c,c))| ≤ B)
    (hE1 : ∀ u ∈ Icc (c-x) c,
      |partialU (cornerNullRectangle c x y) φ (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) φ) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y)
        (partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))) (u,c)| ≤ B)
    (hE2 : ∀ v ∈ Icc c (c+y),
      |partialV (cornerNullRectangle c x y) φ (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y)
        (partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))) (c,v)| ≤ B)
    (hωboot : ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) p| ≤ N ∧
      |partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) p| ≤ N)
    (hrboot : ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) r) p| ≤ N ∧
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) r) p| ≤ N ∧
      |partialV (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) r) p| ≤ N ∧
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) r) p| ≤ N) :
    let O := Real.exp (B+1)
    let F := 9*B
    let H := B+1+F^2+|Λ| *O/2
    let T := 17*(B+8*H*F)
    let J := 2*F*T+|Λ|/2*O*(B+1)
    let P := (B+2)*H+F^2+2*F*T
    let Q := |Λ|/2*O*(B+2)
    let C := (B+F+T)+H+(1+H+P+Q)+O
    (x+y)*(F^2+|Λ| *O/2) ≤ 1 → (x+y)*J ≤ 1 →
    Inv.fieldCkNorm 2 (cornerNullRectangle c x y) φ+
      Inv.fieldCkNorm 2 (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))+
      Inv.fieldCkNorm 3 (cornerNullRectangle c x y) r ≤ C ∧
    (∀ p ∈ cornerNullRectangle c x y,
      (1/4:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
      -partialU (cornerNullRectangle c x y) r p ≤ 1 ∧
      (1/4:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
      partialV (cornerNullRectangle c x y) r p ≤ 1) ∧
    (∀ p ∈ cornerNullRectangle c x y, (p.2-p.1)/4 ≤ r p) ∧
    (∀ p ∈ cornerNullRectangle c x y, C⁻¹ ≤ Ω2 p ∧ Ω2 p ≤ C) := by
  intro O F H T J P Q C hsmall1 hsmall2
  let D := cornerNullRectangle c x y
  let ω := fun q => Real.log (Ω2 q)
  have hO : 0 < O := Real.exp_pos _
  have hCos : 0 ≤ |Λ| * O/2 := by positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcl : D ⊆ closure (interior D) :=
    (bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨c-x,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
      ⟨c,⟨le_rfl,by linarith⟩,c+y,⟨by linarith,le_rfl⟩,by linarith⟩).2
  have hr1 : ContDiffOn ℝ 1 r D := hX.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hX.2.2.2.1.of_le (by norm_num)
  have hφ2 := hX.2.2.2.2.1
  have hω2 : ContDiffOn ℝ 2 ω D := hX.2.2.1.log (fun p hp => (hX.2.2.2.2.2.1 p hp).ne')
  obtain ⟨R,hR,hgeo⟩ := bnc0903_rectangular_geometry_of_hessian hx hy hN hsmall hX hr0 hU0 hV0 hrboot
  have hrad := bnc0903_rectangle_radius_bounds hx hy hr1 R hR
  have hpos := bnc0903_rectangle_radius_positive hx hy hr1 R hR
  have hlapse := bnc0903_rectangle_lapse_bootstrap hx hy hX hN (by linarith) hω0 hωboot
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) : |Ω2 p| ≤ O := by
    rw [abs_of_pos (hX.2.2.2.2.2.1 p hp)]
    exact (hlapse p hp).2.2
  have hfirst0 := bnc0903_actual_rectangle_first_bounds hΛ hx hy hX hr0 hU0 hV0 R hR hB
    (fun u hu => (hE1 u hu).1) (fun v hv => (hE2 v hv).1)
  have hfirst (p : ℝ × ℝ) (hp : p ∈ D) : |partialU D φ p| ≤ F ∧ |partialV D φ p| ≤ F := by
    have hh := hfirst0 p hp
    exact ⟨hh.1.trans (by dsimp only [F]; nlinarith only [hB]),hh.2⟩
  have hwfirst0 := bnc0903_actual_omegaFirst_bounds (by linarith : c-x<c) (by linarith : c<c+y)
    hX (abs_nonneg Λ) hO.le hF le_rfl hΩ hfirst
    (fun u hu => (hE1 u hu).2.2.2.1) (fun v hv => (hE2 v hv).2.2.1)
  have hwfirst (p : ℝ × ℝ) (hp : p ∈ D) : |partialU D ω p| ≤ B+1 ∧ |partialV D ω p| ≤ B+1 := by
    have hh := hwfirst0 p hp
    simp only [add_sub_cancel_left,sub_sub_cancel] at hh
    have hc0 : 0 ≤ F^2+|Λ| *O/2 := by positivity
    have hxs := mul_le_mul_of_nonneg_right (show x ≤ x+y by linarith) hc0
    have hys := mul_le_mul_of_nonneg_right (show y ≤ x+y by linarith) hc0
    change |partialU D ω p| ≤ B+y*(F^2+|Λ| * O/2) ∧
      |partialV D ω p| ≤ B+x*(F^2+|Λ| * O/2) at hh
    exact ⟨hh.1.trans (by linarith only [hys,hsmall1]),
      hh.2.trans (by linarith only [hxs,hsmall1])⟩
  have hrabs (p : ℝ × ℝ) (hp : p ∈ D) : |r p| ≤ 1 := by
    have hh := (hrad p hp).2.2.1
    have hgap : 0 ≤ p.2-p.1 := by linarith [hp.1.2,hp.2.1]
    have hgap1 : p.2-p.1 ≤ 1 := by linarith [hp.1.1,hp.2.2]
    rw [abs_of_nonneg (by nlinarith only [hh.1,hgap] : 0 ≤ r p)]
    nlinarith only [hh.2,hgap,hgap1]
  have hrslope (p : ℝ × ℝ) (hp : p ∈ D) : |partialU D r p| ≤ 1 ∧ |partialV D r p| ≤ 1 := by
    obtain ⟨hUl,hUu,hVl,hVu⟩ := hgeo p hp
    exact ⟨abs_le.mpr ⟨by linarith only [hUu],by linarith only [hUl]⟩,
      abs_le.mpr ⟨by linarith only [hVl],by linarith only [hVu]⟩⟩
  have hrsecond (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D r) p| ≤ H ∧ |partialU D (partialV D r) p| ≤ H ∧
      |partialV D (partialU D r) p| ≤ H ∧ |partialV D (partialV D r) p| ≤ H := by
    have hPure := bnc0903_pureRadius_bounds hX hp (by positivity : 0 ≤ B+1)
      (by norm_num) (by norm_num) hF (hwfirst p hp).1 (hwfirst p hp).2
      (hrslope p hp).1 (hrslope p hp).2 (hrabs p hp) (hfirst p hp).1 (hfirst p hp).2
    have hMixed := bnc0903_mixedRadius_bound hX hp le_rfl (hΩ p hp) (hrabs p hp)
      (abs_nonneg Λ) hO.le (by norm_num)
    have hVU : partialV D (partialU D r) p=partialU D (partialV D r) p :=
      Calc.partialV_partialU_comm hX.2.1 hcl hr2 hp
    rw [hVU]
    dsimp only [H]
    refine ⟨hPure.1.trans ?_,hMixed.trans ?_,hMixed.trans ?_,hPure.2.trans ?_⟩
    · nlinarith only [hCos]
    · nlinarith only [hB,sq_nonneg F]
    · nlinarith only [hB,sq_nonneg F]
    · nlinarith only [hCos]
  have hSrc (p : ℝ × ℝ) (hp : p ∈ D) : |axc2bL1 D r φ p| ≤ 2*H*F ∧ |axc2bL2 D r φ p| ≤ 2*H*F :=
    bnc0903_secondSources_bound hH hF (hrsecond p hp).1 (hrsecond p hp).2.1
      (hrsecond p hp).2.2.1 (hrsecond p hp).2.2.2 (hfirst p hp).1 (hfirst p hp).2
  have hsecond0 := bnc0903_actual_rectangle_second_bound hx hy hX R hR hB
    (by positivity : 0 ≤ 2*H*F) (fun u hu => (hE1 u hu).2.2.1)
    (fun v hv => (hE2 v hv).2.1) (fun u hu => (hE1 u hu).2.1) hSrc
  have hsecond (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialV D φ) p| ≤ T ∧ |partialV D (partialV D φ) p| ≤ T ∧
      |partialU D (partialU D φ) p| ≤ T := by
    have he : 17*(B+4*(2*H*F))=T := by dsimp only [T]; ring
    have hh := hsecond0 p hp
    rw [he] at hh
    exact hh
  have hwsecond0 := bnc0903_actual_omegaSecond_bounds (by linarith : c-x<c) (by linarith : c<c+y)
    hX (abs_nonneg Λ) hO.le (by positivity : 0 ≤ B+1) hF hT le_rfl hΩ hfirst hwfirst hsecond
    (fun u hu => (hE1 u hu).2.2.2.2) (fun v hv => (hE2 v hv).2.2.2)
  have hwsecond (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D ω) p| ≤ H ∧ |partialU D (partialV D ω) p| ≤ H ∧
      |partialV D (partialV D ω) p| ≤ H := by
    have hh := hwsecond0 p hp
    simp only [add_sub_cancel_left,sub_sub_cancel] at hh
    have hxs := mul_le_mul_of_nonneg_right (show x ≤ x+y by linarith) hJ
    have hys := mul_le_mul_of_nonneg_right (show y ≤ x+y by linarith) hJ
    have hMixed := bnc0903_mixedLogLapse_bound hX hp le_rfl (hΩ p hp)
      (hfirst p hp).1 (hfirst p hp).2 (abs_nonneg Λ) hO.le hF hF
    change |partialU D (partialU D ω) p| ≤ B+y*J ∧
      |partialV D (partialV D ω) p| ≤ B+x*J at hh
    have hbh : B+1 ≤ H := by dsimp only [H]; nlinarith only [hCos,sq_nonneg F]
    exact ⟨(hh.1.trans (by linarith only [hys,hsmall2])).trans hbh,
      hMixed.trans (by dsimp only [H]; nlinarith only [hB]),
      (hh.2.trans (by linarith only [hxs,hsmall2])).trans hbh⟩

  have hrthird (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D (partialU D r)) p| ≤ P ∧
      |partialU D (partialU D (partialV D r)) p| ≤ Q ∧
      |partialU D (partialV D (partialV D r)) p| ≤ Q ∧
      |partialV D (partialV D (partialV D r)) p| ≤ P := by
    have hPure := bnc0903_pureThirdRadius_bounds hX hp hH (by positivity : 0 ≤ B+1)
      (by norm_num) hH (by norm_num) hF hT (hwsecond p hp).1 (hwsecond p hp).2.2
      (hwfirst p hp).1 (hwfirst p hp).2 (hrslope p hp).1 (hrslope p hp).2
      (hrsecond p hp).1 (hrsecond p hp).2.2.2 (hrabs p hp)
      (hfirst p hp).1 (hfirst p hp).2 (hsecond p hp).2.2 (hsecond p hp).2.1
    have hMixed := bnc0903_mixedThirdRadius_bounds hX hp (abs_nonneg Λ) hO.le
      (by positivity : 0 ≤ B+1) (by norm_num) (by norm_num) le_rfl (hΩ p hp)
      (hrabs p hp) (hwfirst p hp).1 (hwfirst p hp).2 (hrslope p hp).1 (hrslope p hp).2
    have hrv2 : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV (n := 2) hX.2.2.2.1 hX.2.1
    have he := Calc.partialV_partialU_comm hX.2.1 hcl hrv2 hp
    have heP : H*1+(B+1)*H+1*F^2+2*1*F*T=P := by dsimp only [P]; ring
    have heQ : |Λ|/2*O*((B+1)*1+1)=Q := by dsimp only [Q]; ring
    rw [heP] at hPure
    rw [heQ] at hMixed
    exact ⟨hPure.1,hMixed.1,by rw [← he]; exact hMixed.2,hPure.2⟩

  have hφvalue := bnc0903_rectangle_value_bound hx hy (hφ2.of_le (by norm_num)) hF hsize hφ0 hfirst
  have hφnorm : Inv.fieldCkNorm 2 D φ ≤ B+F+T := by
    apply bnc0903_c2Norm_bound hX.2.1 hcl hφ2 (by positivity)
    intro p hp
    have h1 := hfirst p hp
    have h2 := hsecond p hp
    have h0 := hφvalue p hp
    exact ⟨by linarith only [h0,hT],by linarith only [h1.1,hB,hT],
      by linarith only [h1.2,hB,hT],by linarith only [h2.2.2,hB,hF],
      by linarith only [h2.1,hB,hF],by linarith only [h2.2.1,hB,hF]⟩
  have hωnorm : Inv.fieldCkNorm 2 D ω ≤ H := by
    apply bnc0903_c2Norm_bound hX.2.1 hcl hω2 hH
    intro p hp
    have h0 := (hlapse p hp).1
    have h1 := hwfirst p hp
    have h2 := hwsecond p hp
    have hh : B+1 ≤ H := by dsimp only [H]; nlinarith only [hCos,sq_nonneg F]
    exact ⟨h0.trans hh,h1.1.trans hh,h1.2.trans hh,h2.1,h2.2.1,h2.2.2⟩
  have hrnorm : Inv.fieldCkNorm 3 D r ≤ 1+H+P+Q := by
    apply bnc0903_c3Norm_bound hX.2.1 hcl hX.2.2.2.1 (by positivity)
    intro p hp
    have h0 := hrabs p hp
    have h1 := hrslope p hp
    have h2 := hrsecond p hp
    have h3 := hrthird p hp
    have h1C : 1 ≤ 1+H+P+Q := by linarith only [hH,hP,hQ]
    have hHC : H ≤ 1+H+P+Q := by linarith only [hP,hQ]
    have hPC : P ≤ 1+H+P+Q := by linarith only [hH,hQ]
    have hQC : Q ≤ 1+H+P+Q := by linarith only [hH,hP]
    exact ⟨h0.trans h1C,h1.1.trans h1C,h1.2.trans h1C,h2.1.trans hHC,h2.2.1.trans hHC,
      h2.2.2.2.trans hHC,h3.1.trans hPC,h3.2.1.trans hQC,h3.2.2.1.trans hQC,h3.2.2.2.trans hPC⟩

  have hOC : O ≤ C := by dsimp only [C]; linarith only [hB,hF,hT,hH,hP,hQ]
  refine ⟨?_,hgeo,fun p hp => (hpos p hp).1,?_⟩
  · dsimp only [C]
    linarith only [hφnorm,hωnorm,hrnorm,hO]
  · intro p hp
    have hh := hlapse p hp
    exact ⟨(inv_anti₀ hO hOC).trans hh.2.1,hh.2.2.trans hOC⟩

end CriticalCollapse.B03265
