module

public import CriticalCollapse.Proofs.BnChainC.SourceStrip

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt Gcc258 Loc4 Loc4b GtCt14 Bnc238 SmallSet2.Unique GGGou2

private theorem rhoTInv_maps_deltaJ (a δ : ℝ) :
    MapsTo rhoTInv (deltaJ a δ) (centreTriangle a (a+δ)) := by
  intro p hp
  change a ≤ p.2-p.1 ∧ p.2-p.1 ≤ p.2+p.1 ∧ p.2+p.1 ≤ a+δ
  exact ⟨by linarith [hp.2.2.1], by linarith [hp.1], by linarith [hp.2.2.2]⟩

private theorem rhoTInv_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n rhoTInv := by
  rw [← coe_rhoTInvLinear]
  exact rhoTInvLinear.contDiff

/-- Graph node BNC09-01B: on each positive-width triangle
contained in the source left strip, the actual fields identify with canonical
Sigma. In the source rho,t chart, every within-domain derivative word agrees on the closed triangle, including its boundary. The
same applies to the radius correction r-rho used in the ball estimate. -/
theorem bnc0901B_triangle_all_jets_of_bn05
    {q Λ uIn εa εb ε₂ εStar κ₁ : ℝ} {P : ℝ → Prop}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (huIn : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hX : ∀ ε ∈ Icc εa εb, Elem.uEps ε ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    ∀ ε ∈ Icc εa εb, ∀ a δ : ℝ, 0 < δ →
      δ ≤ bncLeftWidth q Λ uIn εa εb → uIn ≤ a → a+δ ≤ Elem.uEps ε →
      let S := bncSigma Λ (bncCentreDatum q ε) a δ
      let T := centreTriangle a (a+δ)
      let Q := deltaJ a δ
      let R := pullbackRhoT (r ε)
      let W := pullbackRhoT (fun p => Real.log (Ω ε p))
      let F := pullbackRhoT (φ ε)
      EqOn (Ω ε) (fun p => Real.exp (toNullField S.2.1 p)) T ∧
      EqOn (r ε) (toNullField S.1) T ∧ EqOn (φ ε) (toNullField S.2.2) T ∧
      (∀ w, EqOn (wordPartial Q w R) (wordPartial Q w S.1) Q) ∧
      (∀ w, EqOn (wordPartial Q w W) (wordPartial Q w S.2.1) Q) ∧
      (∀ w, EqOn (wordPartial Q w F) (wordPartial Q w S.2.2) Q) ∧
      (∀ w, EqOn (wordPartial Q w (fun p => R p-p.1))
        (wordPartial Q w (fun p => S.1 p-p.1)) Q) := by
  intro ε hε a δ hδ hwidth ha hb S T Q R W F
  obtain ⟨hΩ,hr,hφ,_,_,_⟩ :=
    bnc0901B_of_bn05 hq hΛ huIn hJ hδ hwidth hX hBn05 ε hε a ha hb
  have hR : EqOn R S.1 Q := by
    intro p hp
    simpa only [R,pullbackRhoT,Function.comp_apply,toNullField,rhoTMap_rhoTInv] using
      hr (rhoTInv_maps_deltaJ a δ hp)
  have hW : EqOn W S.2.1 Q := by
    intro p hp
    change Real.log (Ω ε (rhoTInv p)) = _
    rw [hΩ (rhoTInv_maps_deltaJ a δ hp)]
    simp only [S,Real.log_exp,toNullField,Function.comp_apply,rhoTMap_rhoTInv]
  have hF : EqOn F S.2.2 Q := by
    intro p hp
    simpa only [F,pullbackRhoT,Function.comp_apply,toNullField,rhoTMap_rhoTInv] using
      hφ (rhoTInv_maps_deltaJ a δ hp)
  exact ⟨hΩ,hr,hφ,bnc0901B_words_congr hR,bnc0901B_words_congr hW,
    bnc0901B_words_congr hF,bnc0901B_words_congr (fun p hp => by rw [hR hp])⟩

private theorem stripJets_eq {lo hi δ : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ × ℝ → ℝ} (hδ : 0 < δ) (hwide : δ ≤ hi-lo)
    (hf : ContDiffOn ℝ n f (deltaJ lo (hi-lo)))
    (he : ∀ a, lo ≤ a → a+δ ≤ hi → EqOn f (g a) (deltaJ a δ))
    (d : Fin n → Bool) :
    EqOn
      ((List.ofFn d).foldr (fun j h => pd (deltaJ lo (hi-lo)) j h) f)
      (bncStripJet hi δ g d) (bncStrip lo hi δ) := by
  intro p hp
  let a := min (p.2-p.1) (hi-δ)
  obtain ⟨ha,hb,hpQ⟩ := bnc0901S_cover hwide hp
  have hsub : deltaJ a δ ⊆ deltaJ lo (hi-lo) := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2.1],
      by linarith [hx.2.2.2]⟩
  have hs := bnc0901S_word_subset hsub
    (uniqueDiffOn_deltaJ lo (hδ.trans_le hwide)) (uniqueDiffOn_deltaJ a hδ) n hf d hpQ
  have hc := bnc0901B_words_congr (he a ha hb) (List.ofFn d) hpQ
  rw [bnc0901B_word_fold,bnc0901B_word_fold] at hc
  exact hs.symm.trans hc

/-- Graph node BNC09-01B:
the actual backward fields have continuous source-order strip jets, with
the landed time-Lipschitz constant across the whole closed strip. The
derivatives are taken within the rho,t chart of the full left triangle. -/
theorem bnc0901B_time_lipschitz_of_bn05
    {q Λ uIn εa εb ε₂ εStar κ₁ : ℝ} {P : ℝ → Prop}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hu : uIn < 0) (huIn : |uIn| < 1)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hX : ∀ ε ∈ Icc εa εb, Elem.uEps ε ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    let δ := bncLeftWidth q Λ uIn εa εb
    let Kt := bncTimeConstant (bncFamilyRadius q Λ εa) * bncA3 q εa
    ∀ ε ∈ Icc εa εb,
      let hi := Elem.uEps ε
      let Q := deltaJ uIn (hi-uIn)
      let R := fun d : Fin 3 → Bool => (List.ofFn d).foldr
        (fun j g => pd Q j g) (pullbackRhoT (r ε))
      let W := fun d : Fin 2 → Bool => (List.ofFn d).foldr
        (fun j g => pd Q j g) (pullbackRhoT (fun p => Real.log (Ω ε p)))
      let F := fun d : Fin 2 → Bool => (List.ofFn d).foldr
        (fun j g => pd Q j g) (pullbackRhoT (φ ε))
      (∀ d, ContinuousOn (R d) (bncStrip uIn hi δ) ∧
        ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ), ∀ t ∈ Icc (uIn+ρ) (hi-ρ),
          |R d (ρ,t)-R d (ρ,s)| ≤ Kt*|t-s|) ∧
      (∀ d, ContinuousOn (W d) (bncStrip uIn hi δ) ∧
        ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ), ∀ t ∈ Icc (uIn+ρ) (hi-ρ),
          |W d (ρ,t)-W d (ρ,s)| ≤ Kt*|t-s|) ∧
      (∀ d, ContinuousOn (F d) (bncStrip uIn hi δ) ∧
        ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ), ∀ t ∈ Icc (uIn+ρ) (hi-ρ),
          |F d (ρ,t)-F d (ρ,s)| ≤ Kt*|t-s|) := by
  intro δ Kt ε hε hi Q R W F
  have hδ : 0 < δ := bnc0901B_source_width (q := q) (Λ := Λ) hab hu huIn hJ
  have hε0 := (hJ hε).1
  have hεb0 := hε0.trans_le hε.2
  have hanti := Elem.bn01_strictAntiOn.antitoneOn hε0 hεb0 hε.2
  have hwide : δ ≤ hi-uIn := (min_le_right _ _).trans (by linarith)
  have hlo : uIn+δ ≤ hi := by linarith
  have heStar : ε ∈ Ioo (0 : ℝ) εStar :=
    ⟨hε0,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hBn05Full := hBn05
  obtain ⟨_,_,hB⟩ := hBn05Full
  have hs := (hB ε heStar).1
  have hmap : MapsTo rhoTInv Q (bnc04Domain uIn hi (X ε)) := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := rhoTInv_maps_deltaJ uIn (hi-uIn) hp
    have h4 : (rhoTInv p).2 ≤ hi := h3.trans_eq (by ring)
    exact ⟨h1,h2.trans h4,h2,h4.trans (hX ε hε)⟩
  have hr : ContDiffOn ℝ 3 (pullbackRhoT (r ε)) Q :=
    (hs.2.2.2.1.of_le (by norm_num)).comp rhoTInv_contDiff.contDiffOn hmap
  have hω : ContDiffOn ℝ 2 (pullbackRhoT (fun p => Real.log (Ω ε p))) Q :=
    ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le
      (by norm_num)).comp rhoTInv_contDiff.contDiffOn hmap
  have hφ : ContDiffOn ℝ 2 (pullbackRhoT (φ ε)) Q :=
    (hs.2.2.2.2.1.of_le (by norm_num)).comp rhoTInv_contDiff.contDiffOn hmap
  have he (a : ℝ) (ha : uIn ≤ a) (hb : a+δ ≤ hi) :
      let S := bncSigma Λ (bncCentreDatum q ε) a δ
      EqOn (pullbackRhoT (r ε)) S.1 (deltaJ a δ) ∧
      EqOn (pullbackRhoT (fun p => Real.log (Ω ε p))) S.2.1 (deltaJ a δ) ∧
      EqOn (pullbackRhoT (φ ε)) S.2.2 (deltaJ a δ) := by
    obtain ⟨_,_,_,er,ew,ef,_⟩ :=
      bnc0901B_triangle_all_jets_of_bn05 hq hΛ huIn hJ hX hBn05
        ε hε a δ hδ le_rfl ha hb
    exact ⟨er [],ew [],ef []⟩
  obtain ⟨_,_,_,_,_,⟨hR,hW,hF⟩,_⟩ :=
    bnc0901S hq hΛ hε hJ huIn hδ le_rfl
      (show uIn+δ ≤ Elem.uEps ε/2 by linarith [Elem.uEps_neg hε0]) le_rfl
  have transfer {f g : ℝ × ℝ → ℝ} (eq : EqOn f g (bncStrip uIn hi δ))
      (hc : ContinuousOn g (bncStrip uIn hi δ))
      (hLip : ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ),
        ∀ t ∈ Icc (uIn+ρ) (hi-ρ), |g (ρ,t)-g (ρ,s)| ≤ Kt*|t-s|) :
      ContinuousOn f (bncStrip uIn hi δ) ∧
      ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (uIn+ρ) (hi-ρ),
        ∀ t ∈ Icc (uIn+ρ) (hi-ρ), |f (ρ,t)-f (ρ,s)| ≤ Kt*|t-s| := by
    refine ⟨hc.congr eq,?_⟩
    intro ρ hρ s hs t ht
    rw [eq (show (ρ,t) ∈ bncStrip uIn hi δ from ⟨hρ.1,hρ.2,ht.1,ht.2⟩),
      eq (show (ρ,s) ∈ bncStrip uIn hi δ from ⟨hρ.1,hρ.2,hs.1,hs.2⟩)]
    exact hLip ρ hρ s hs t ht
  refine ⟨?_,?_,?_⟩
  · intro d
    exact transfer (stripJets_eq hδ hwide hr (fun a ha hb => (he a ha hb).1) d)
      (hR d).1 (hR d).2.2
  · intro d
    exact transfer (stripJets_eq hδ hwide hω (fun a ha hb => (he a ha hb).2.1) d)
      (hW d).1 (hW d).2.2
  · intro d
    exact transfer (stripJets_eq hδ hwide hφ (fun a ha hb => (he a ha hb).2.2) d)
      (hF d).1 (hF d).2.2

/-- Graph node BNC09-01B: the exact
BNC09-01S ball and top-jet constants apply to the actual fields on every
admissible closed triangle in the left strip, in the source rho,t chart. -/
theorem bnc0901B_coordinate_bounds_of_bn05
    {q Λ uIn εa εb ε₂ εStar κ₁ : ℝ} {P : ℝ → Prop}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (huIn : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hX : ∀ ε ∈ Icc εa εb, Elem.uEps ε ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    ∀ ε ∈ Icc εa εb, ∀ a δ : ℝ, 0 < δ →
      δ ≤ bncLeftWidth q Λ uIn εa εb → uIn ≤ a → a+δ ≤ Elem.uEps ε →
      let Q := deltaJ a δ
      let R := pullbackRhoT (r ε)
      let W := pullbackRhoT (fun p => Real.log (Ω ε p))
      let F := pullbackRhoT (φ ε)
      let A₂ := bncA2 q εa
      let M := bncFamilyRadius q Λ εa
      let Kt := bncTimeConstant M * bncA3 q εa
      ∀ p ∈ Q,
        (∀ i j k : Bool, |wordPartial Q [i,j,k] (fun x => R x-x.1) p| ≤ M) ∧
        (∀ i j : Bool, |wordPartial Q [i,j] W p| ≤ M) ∧
        (∀ i j : Bool, |wordPartial Q [i,j] F p| ≤ 1+A₂) ∧
        p.1/2 ≤ R p ∧
        |wordPartial Q [true,true,true] F p| ≤ 2*(Kt+bncRadialConstant M*(1+A₂)) ∧
        |wordPartial Q [true,true,true] W p|+|wordPartial Q [true,true,true,true] R p| ≤
          2*Kt+bncRadialConstant M ∧
        (∀ i j : Bool, |wordPartial Q [i,j,false] F p| ≤ Kt) ∧
        (∀ i j k : Bool, |wordPartial Q [i,j,false] W p|+
          |wordPartial Q [i,j,k,false] R p| ≤ Kt) := by
  intro ε hε a δ hδ hwidth ha hb Q R W F A₂ M Kt p hp
  have htop : a+δ ≤ Elem.uEps ε/2 := by linarith [Elem.uEps_neg (hJ hε).1]
  obtain ⟨hr,hw,hf,hlo,_,_,hfr,hmr,hft,hmt,_⟩ :=
    bnc0901S hq hΛ hε hJ huIn hδ ha htop hwidth
  obtain ⟨_,_,_,er,ew,ef,ec⟩ :=
    bnc0901B_triangle_all_jets_of_bn05 hq hΛ huIn hJ hX hBn05
      ε hε a δ hδ hwidth ha hb
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k
    rw [ec [i,j,k] hp]
    simpa only [M,bncFamilyRadius,bnc0901B_word_fold,List.foldr_cons,List.foldr_nil] using hr p hp i j k
  · intro i j
    rw [ew [i,j] hp]
    simpa only [M,bncFamilyRadius,bnc0901B_word_fold,List.foldr_cons,List.foldr_nil] using hw p hp i j
  · intro i j
    rw [ef [i,j] hp]
    simpa only [bnc0901B_word_fold,List.foldr_cons,List.foldr_nil] using hf p hp i j
  · exact (hlo p hp).trans_eq (er [] hp).symm
  · rw [ef [true,true,true] hp]
    exact hfr p hp
  · rw [ew [true,true,true] hp,er [true,true,true,true] hp]
    exact hmr p hp
  · intro i j
    rw [ef [i,j,false] hp]
    simpa only [Kt,M,bncFamilyRadius,bnc0901B_word_fold,List.foldr_cons,List.foldr_nil,pd,ite_false,
      Bool.false_eq_true] using hft p hp i j
  · intro i j k
    rw [ew [i,j,false] hp,er [i,j,k,false] hp]
    simpa only [Kt,M,bncFamilyRadius,bnc0901B_word_fold,List.foldr_cons,List.foldr_nil,pd,ite_false,
      Bool.false_eq_true] using hmt p hp i j k

end CriticalCollapse.BnChainC
