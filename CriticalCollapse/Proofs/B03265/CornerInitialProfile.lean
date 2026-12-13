module

public import CriticalCollapse.Proofs.B03265.CornerInitialJets
public import CriticalCollapse.Proofs.B03265.CornerUniformEstimate
public import CriticalCollapse.Proofs.B03265.CornerJetProfile

@[expose] public section
namespace CriticalCollapse.B03265
open Set GtMisc GGGou2

/-- Graph node BNC09-03, pointwise C² assembly:
bounds for all coordinate words bound the source pointwise size. -/
theorem bnc0903_localJet_of_words {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {Z : ℝ}
    (h : ∀ w : List Bool, w.length ≤ 2 → |wordPartial D w f p| ≤ Z) :
    localJetSize D f p ≤ Z := by
  simpa only [localJetSize,max_le_iff,wordPartial] using
    And.intro (h [] (by decide))
      ⟨h [true] (by decide),h [false] (by decide),h [true,true] (by decide),
        h [true,false] (by decide),h [false,true] (by decide),h [false,false] (by decide)⟩

/-- Graph node BNC09-03, pointwise C³ assembly:
all radius words bound the exact source radius size. -/
theorem bnc0903_thirdJet_of_words {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {Z : ℝ}
    (h : ∀ w : List Bool, w.length ≤ 3 → |wordPartial D w r p| ≤ Z) :
    cornerThirdJetSize D r p ≤ Z := by
  have h0 : localJetSize D r p ≤ Z := by
    simpa only [localJetSize,max_le_iff,wordPartial] using
      And.intro (h [] (by decide))
        ⟨h [true] (by decide),h [false] (by decide),h [true,true] (by decide),
          h [true,false] (by decide),h [false,true] (by decide),h [false,false] (by decide)⟩
  have hU : localJetSize D (partialU D r) p ≤ Z := by
    simpa only [localJetSize,max_le_iff,wordPartial] using
      And.intro (h [true] (by decide))
        ⟨h [true,true] (by decide),h [false,true] (by decide),h [true,true,true] (by decide),
          h [true,false,true] (by decide),h [false,true,true] (by decide),h [false,false,true] (by decide)⟩
  have hV : localJetSize D (partialV D r) p ≤ Z := by
    simpa only [localJetSize,max_le_iff,wordPartial] using
      And.intro (h [false] (by decide))
        ⟨h [true,false] (by decide),h [false,false] (by decide),h [true,true,false] (by decide),
          h [true,false,false] (by decide),h [false,true,false] (by decide),h [false,false,false] (by decide)⟩
  exact max_le h0 (max_le hU hV)

/-- Graph node BNC09-03, actual initial size:
the normalized corner and the source order-two edge jets imply the
entire scalar/lapse/radius corner profile bound, including radius order
three. Every derivative is taken within the actual solution domain. -/
theorem bnc0903_initial_profile {Λ B : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hcl : D ⊆ closure (interior D))
    (hp : p ∈ D) (hB : 0 ≤ B) (hr0 : r p=0)
    (hU : partialU D r p=-(1/2:ℝ)) (hV : partialV D r p=(1/2:ℝ))
    (hφ : |φ p| ≤ B ∧ |partialU D φ p| ≤ B ∧ |partialV D φ p| ≤ B ∧
      |partialU D (partialU D φ) p| ≤ B ∧ |partialU D (partialV D φ) p| ≤ B ∧
      |partialV D (partialV D φ) p| ≤ B)
    (hω : |Real.log (Ω2 p)| ≤ B ∧
      |partialU D (fun q => Real.log (Ω2 q)) p| ≤ B ∧
      |partialV D (fun q => Real.log (Ω2 q)) p| ≤ B ∧
      |partialU D (partialU D (fun q => Real.log (Ω2 q))) p| ≤ B ∧
      |partialV D (partialV D (fun q => Real.log (Ω2 q))) p| ≤ B) :
    cornerJetProfile D r (fun q => Real.log (Ω2 q)) φ p ≤
      3*(1+B+2*B^2+|Λ| * Real.exp B) := by
  let Z := 1+B+2*B^2+|Λ| * Real.exp B
  have hLa : 0 ≤ |Λ| * Real.exp B := by positivity
  have hBZ : B ≤ Z := by dsimp only [Z]; nlinarith only [hLa,sq_nonneg B]
  have h1Z : 1 ≤ Z := by dsimp only [Z]; nlinarith only [hLa,hB,sq_nonneg B]
  have hZ : 0 ≤ Z := le_trans (by norm_num) h1Z
  have hi := bnc0903_initial_radius_jets hX hcl hp hB hr0 hU hV hω.1
    hω.2.1 hω.2.2.1 hω.2.2.2.1 hω.2.2.2.2 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2
  have word2 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
      (hb : |f p| ≤ Z ∧ |partialU D f p| ≤ Z ∧ |partialV D f p| ≤ Z ∧
        |partialU D (partialU D f) p| ≤ Z ∧ |partialU D (partialV D f) p| ≤ Z ∧
        |partialV D (partialV D f) p| ≤ Z)
      (w : List Bool) (hw : w.length ≤ 2) : |wordPartial D w f p| ≤ Z := by
    rw [wordPartial_eq_canonical hX.2.1 hcl w hf hw hp]
    have hc (a b : ℕ) (hab : a+b ≤ 2) : |((partialU D)^[a] ((partialV D)^[b] f)) p| ≤ Z := by
      have ha : a ≤ 2 := by omega
      have hbmax : b ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;>
        simp_all [Function.iterate_succ_apply',Function.iterate_zero,id_eq]
    exact hc _ _ (by rw [word_counts]; exact hw)
  have word3 (hb : |r p| ≤ Z ∧ |partialU D r p| ≤ Z ∧ |partialV D r p| ≤ Z ∧
        |partialU D (partialU D r) p| ≤ Z ∧ |partialU D (partialV D r) p| ≤ Z ∧
        |partialV D (partialV D r) p| ≤ Z ∧
        |partialU D (partialU D (partialU D r)) p| ≤ Z ∧
        |partialU D (partialU D (partialV D r)) p| ≤ Z ∧
        |partialU D (partialV D (partialV D r)) p| ≤ Z ∧
        |partialV D (partialV D (partialV D r)) p| ≤ Z)
      (w : List Bool) (hw : w.length ≤ 3) : |wordPartial D w r p| ≤ Z := by
    rw [wordPartial_eq_canonical hX.2.1 hcl w hX.2.2.2.1 hw hp]
    have hc (a b : ℕ) (hab : a+b ≤ 3) : |((partialU D)^[a] ((partialV D)^[b] r)) p| ≤ Z := by
      have ha : a ≤ 3 := by omega
      have hbmax : b ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;>
        simp_all [Function.iterate_succ_apply',Function.iterate_zero,id_eq]
    exact hc _ _ (by rw [word_counts]; exact hw)
  have hφw := word2 hX.2.2.2.2.1
    ⟨hφ.1.trans hBZ,hφ.2.1.trans hBZ,hφ.2.2.1.trans hBZ,hφ.2.2.2.1.trans hBZ,
      hφ.2.2.2.2.1.trans hBZ,hφ.2.2.2.2.2.trans hBZ⟩
  have hωw := word2 (hX.2.2.1.log (fun q hq => (hX.2.2.2.2.2.1 q hq).ne'))
    ⟨hω.1.trans hBZ,hω.2.1.trans hBZ,hω.2.2.1.trans hBZ,hω.2.2.2.1.trans hBZ,hi.2.2,
      hω.2.2.2.2.trans hBZ⟩
  have hrw := word3 ⟨by rw [hr0,abs_zero]; exact hZ,
    by rw [hU]; norm_num; linarith only [h1Z],by rw [hV]; norm_num; linarith only [h1Z],
    hi.1.1.trans hBZ,hi.1.2.1.trans hBZ,hi.1.2.2.trans hBZ,
    hi.2.1.1,hi.2.1.2.1,hi.2.1.2.2.1,hi.2.1.2.2.2⟩
  have hh := add_le_add (add_le_add (bnc0903_localJet_of_words hφw)
    (bnc0903_localJet_of_words hωw)) (bnc0903_thirdJet_of_words hrw)
  change cornerJetProfile D r (fun q => Real.log (Ω2 q)) φ p ≤ 3*Z
  dsimp only [cornerJetProfile] at *
  linarith only [hh]

/-- Graph node BNC09-03, uniform edge-data estimate: actual order-two edge jets and corner normalization suffice
for all four conclusions, with C and the width chosen before all solution
fields. The corner profile and continuity bootstrap are proved internally.
The compact-family data-to-edge adapter is a separate root obligation. -/
theorem bnc0903_uniform_bounds_of_edge_jets (Λ B : ℝ)
    (hΛ : Λ < 0) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ η0 ηu : ℝ, 0 < η0 → 0 < ηu →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ η0 ∧ δ ≤ ηu ∧
      ∀ c x y : ℝ, 0 < x → 0 < y → x+y ≤ δ →
      ∀    {Ω2 r φ : ℝ × ℝ → ℝ}
    (_hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (_hr0 : r (c,c)=0)
    (_hU0 : partialU (cornerNullRectangle c x y) r (c,c)=-(1/2:ℝ))
    (_hV0 : partialV (cornerNullRectangle c x y) r (c,c)=(1/2:ℝ))
    (_hφ0 : |φ (c,c)| ≤ B) (_hω0 : |Real.log (Ω2 (c,c))| ≤ B)
    (_hE1 : ∀ u ∈ Icc (c-x) c,
      |partialU (cornerNullRectangle c x y) φ (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) φ) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) (u,c)| ≤ B ∧
      |partialU (cornerNullRectangle c x y)
        (partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))) (u,c)| ≤ B)
    (_hE2 : ∀ v ∈ Icc c (c+y),
      |partialV (cornerNullRectangle c x y) φ (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) (c,v)| ≤ B ∧
      |partialV (cornerNullRectangle c x y)
        (partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q))) (c,v)| ≤ B)
 ,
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
  let Z := 1+B+2*B^2+|Λ| * Real.exp B
  let K := 3*Z+1
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C,hC,hw⟩ := bnc0903_uniform_rectangle_bounds Λ B K hΛ hB hK
  refine ⟨C,hC,?_⟩
  intro η0 ηu hη0 hηu
  obtain ⟨δ,hδ,hδ0,hδu,hd⟩ := hw η0 ηu hη0 hηu
  refine ⟨δ,hδ,hδ0,hδu,?_⟩
  intro c x y hx hy hs Ω2 r φ hX hr0 hU0 hV0 hφ0 hω0 hE1 hE2
  have hp : (c,c) ∈ cornerNullRectangle c x y :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hcl : cornerNullRectangle c x y ⊆ closure (interior (cornerNullRectangle c x y)) :=
    (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨c-x,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
      ⟨c,⟨le_rfl,by linarith⟩,c+y,⟨by linarith,le_rfl⟩,by linarith⟩).2
  have he1 := hE1 c hp.1
  have he2 := hE2 c hp.2
  have h0 := bnc0903_initial_profile hX hcl hp hB hr0 hU0 hV0
    ⟨hφ0,he1.1,he2.1,he1.2.1,he1.2.2.1,he2.2.1⟩
    ⟨hω0,he1.2.2.2.1,he2.2.2.1,he1.2.2.2.2,he2.2.2.2⟩
  apply hd c x y hx hy hs hX hr0 hU0 hV0 hφ0 hω0 hE1 hE2
  exact h0.trans (by change 3*Z ≤ 3*Z+1; linarith)

end CriticalCollapse.B03265
