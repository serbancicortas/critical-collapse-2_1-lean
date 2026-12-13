module

public import CriticalCollapse.Proofs.B03265.CornerApriori
public import CriticalCollapse.Proofs.B03265.CornerProfileClosure
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.B03265
open Set Ode4 Bnc04c

/-- Graph node BNC09-03, closed improving estimate: all four actual source clauses on an arbitrary rectangle,
with the continuity bootstrap removed. The explicit source edge bounds
and corner profile bound remain inputs for the data-family assembly. -/
theorem bnc0903_rectangle_closed_estimate {Λ c x y B K : ℝ}
    (hΛ : Λ < 0) (hx : 0 < x) (hy : 0 < y) (hB : 0 ≤ B) (hK : 0 < K)
    (hsize : x+y ≤ 1) (hsmall : (4*K)*(x+y) ≤ 27/2000)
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

    (h0 : cornerJetProfile (cornerNullRectangle c x y) r (fun q => Real.log (Ω2 q)) φ (c,c) ≤ K) :
    let O := Real.exp (B+1)
    let F := 9*B
    let H := B+1+F^2+|Λ| *O/2
    let T := 17*(B+8*H*F)
    let J := 2*F*T+|Λ|/2*O*(B+1)
    let P := (B+2)*H+F^2+2*F*T
    let Q := |Λ|/2*O*(B+2)
    let C := (B+F+T)+H+(1+H+P+Q)+O
    C ≤ K → (x+y)*(F^2+|Λ| *O/2) ≤ 1 → (x+y)*J ≤ 1 →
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
  intro O F H T J P Q C hCK hsmall1 hsmall2
  let D := cornerNullRectangle c x y
  let ω := fun q => Real.log (Ω2 q)
  have hr : ContDiffOn ℝ 3 r D := hX.2.2.2.1
  have hφ : ContDiffOn ℝ 2 φ D := hX.2.2.2.2.1
  have hω : ContDiffOn ℝ 2 ω D := hX.2.2.1.log (fun p hp => (hX.2.2.2.2.2.1 p hp).ne')
  have hcal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :=
    bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨c-a,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
      ⟨c,⟨le_rfl,by linarith⟩,c+b,⟨by linarith,le_rfl⟩,by linarith⟩
  have hc0 : 0 ≤ F^2+|Λ| * O/2 := by have := Real.exp_pos (B+1); positivity
  have hJ : 0 ≤ J := by
    have hO := Real.exp_pos (B+1)
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hT : 0 ≤ T := by dsimp [T]; positivity
    dsimp only [J]; positivity
  have estimate (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1)
      (hboot : ∀ p ∈ cornerNullRectangle c (t*x) (t*y),
        cornerJetProfile (cornerNullRectangle c (t*x) (t*y)) r ω φ p ≤ 4*K) := by
    let S := cornerNullRectangle c (t*x) (t*y)
    have htx : 0 < t*x := mul_pos ht.1 hx
    have hty : 0 < t*y := mul_pos ht.1 hy
    have hS : UniqueDiffOn ℝ S := (hcal htx hty).1
    have hsub : S ⊆ D := by
      intro p hp
      have ha := mul_le_of_le_one_left hx.le ht.2
      have hb := mul_le_of_le_one_left hy.le ht.2
      exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
    have hXS := Model2.isDoubleNullSolution_mono hX hsub hS
    have h1r := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num))
    have h1φ := bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num))
    have h2φ := bnc0904_second_subset hsub hS hX.2.1 hφ
    have h1ω := bnc0904_first_subset hsub hS (hω.differentiableOn (by norm_num))
    have h2ω := bnc0904_second_subset hsub hS hX.2.1 hω
    have eU (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialU E f=jetPartial E (1,0) f := rfl
    have eV (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialV E f=jetPartial E (0,1) f := rfl
    have hcorner : (c,c) ∈ S := ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
    have hUS : partialU S r (c,c)=-(1/2:ℝ) := by
      rw [eU,h1r (1,0) hcorner]; exact hU0
    have hVS : partialV S r (c,c)=(1/2:ℝ) := by
      rw [eV,h1r (0,1) hcorner]; exact hV0
    have hs : t*x+t*y ≤ x+y := by
      have ha := mul_le_of_le_one_left hx.le ht.2
      have hb := mul_le_of_le_one_left hy.le ht.2
      linarith only [ha,hb]
    have hwidth : (4*K)*(t*x+t*y) ≤ 27/2000 :=
      (mul_le_mul_of_nonneg_left hs (by positivity)).trans hsmall
    have hh := bnc0903_rectangle_apriori hΛ htx hty hB (show 0 ≤ 4*K by positivity)
      (hs.trans hsize) hwidth hXS hr0 hUS hVS hφ0 hω0
    apply hh
    · intro u hu
      have hp : (u,c) ∈ S := ⟨hu,⟨le_rfl,by linarith⟩⟩
      have hh := hE1 u (hsub hp).1
      change |partialU S φ (u,c)| ≤ B ∧ |partialU S (partialU S φ) (u,c)| ≤ B ∧
        |partialU S (partialV S φ) (u,c)| ≤ B ∧ |partialU S ω (u,c)| ≤ B ∧
        |partialU S (partialU S ω) (u,c)| ≤ B
      simpa only [eU,eV,h1φ (1,0) hp,h2φ (1,0) (1,0) hp,
        h2φ (1,0) (0,1) hp,h1ω (1,0) hp,h2ω (1,0) (1,0) hp] using hh
    · intro v hv
      have hp : (c,v) ∈ S := ⟨⟨by linarith,le_rfl⟩,hv⟩
      have hh := hE2 v (hsub hp).2
      change |partialV S φ (c,v)| ≤ B ∧ |partialV S (partialV S φ) (c,v)| ≤ B ∧
        |partialV S ω (c,v)| ≤ B ∧ |partialV S (partialV S ω) (c,v)| ≤ B
      simpa only [eU,eV,h1φ (0,1) hp,h2φ (0,1) (0,1) hp,
        h1ω (0,1) hp,h2ω (0,1) (0,1) hp] using hh
    · intro p hp
      exact (bnc0903_profile_bootstrap (hboot p hp)).1
    · intro p hp
      exact (bnc0903_profile_bootstrap (hboot p hp)).2
    · exact (mul_le_mul_of_nonneg_right hs hc0).trans hsmall1
    · exact (mul_le_mul_of_nonneg_right hs hJ).trans hsmall2
  have hclosed := bnc0903_actual_profile_close hx hy hK hr hω hφ h0
    (fun t ht hboot => (estimate t ht hboot).1.trans hCK)
  have hb (p : ℝ × ℝ) (hp : p ∈ D) : cornerJetProfile D r ω φ p ≤ 4*K := by
    have hh := hclosed.1 p hp
    linarith only [hh,hK]
  simpa only [one_mul] using estimate 1 ⟨by norm_num,le_rfl⟩ (by simpa only [one_mul] using hb)

end CriticalCollapse.B03265
