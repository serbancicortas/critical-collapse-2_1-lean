module

public import CriticalCollapse.Proofs.BnChainD.LeftTriangleStability
public import CriticalCollapse.Proofs.BnChainD.JetDomainTransfer
public import CriticalCollapse.Proofs.Bnc04d.ClosedJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 Bnc04b Bnc04d CentreExt GGGou2

private theorem edge_word_shift {S A : Set (ℝ × ℝ)} {s : ℝ}
    (hu : UniqueDiffOn ℝ S) (hv : UniqueDiffOn ℝ A)
    (hm : MapsTo (fun x : ℝ × ℝ => (s+x.1,s+x.2)) S A) (w : List Bool)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ w.length F A) :
    EqOn (wordPartial S w (fun x => F (s+x.1,s+x.2)))
      (fun x => wordPartial A w F (s+x.1,s+x.2))
      S := by
  let L := fun x : ℝ × ℝ => (s+x.1,s+x.2)
  have hd (x : ℝ × ℝ) : HasFDerivAt L (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).const_add ((s,s) : ℝ × ℝ)
  change EqOn (wordPartial S w (F ∘ L)) (wordPartial A w F ∘ L) S
  induction w generalizing F with
  | nil => intro x hx; rfl
  | cons b w ih =>
    have hF' : ContDiffOn ℝ w.length F A := hF.of_le (by exact_mod_cast w.length.le_succ)
    have hw : ContDiffOn ℝ 1 (wordPartial A w F) A :=
      Gt10Ck.contDiffOn_wordPartial hv w 1 (by simpa only [List.length_cons,Nat.add_comm] using hF)
    have he := ih hF'
    intro x hx
    have hder :=
      ((hw.differentiableOn one_ne_zero _ (hm hx)).hasFDerivWithinAt.comp x
        (hd x).hasFDerivWithinAt hm).fderivWithin (hu x hx)
    rw [ContinuousLinearMap.comp_id] at hder
    cases b
    · change partialV S (wordPartial S w (F ∘ L)) x = partialV A (wordPartial A w F) (L x)
      rw [Calc.partialV_congr he hx]
      exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (0,1)) hder
    · change partialU S (wordPartial S w (F ∘ L)) x = partialU A (wordPartial A w F) (L x)
      rw [Calc.partialU_congr he hx]
      exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (1,0)) hder

/-- Graph node BNC09-06.
The whole left edge of the normalized actual quadrant inherits convergence
of the indicated within-quadrant jets from the closed centre triangle.
This supplies the initial mixed and pure ingoing scalar rows for AXC2b. -/
theorem bnc0906_actual_quadrant_left_edge_of_bn05
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ η : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ} {X : ℝ → ℝ}
    {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : a < 0) (ha1 : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hη : 0 < η) (hηL : η ≤ bncLeftWidth q Λ a εa εb)
    (hX : ∀ ε ∈ Icc εa εb, uEps ε + η ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      Bnc181.bnc04Domain a (uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε),
        0 < partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    let δ := bncLeftWidth q Λ a εa εb
    let Q := bncQuadrant δ η
    let E := {p ∈ Q | p.2 = δ}
    let s := fun ε => uEps ε-δ
    let B := fun ε =>
      (fun p : ℝ × ℝ => r ε (s ε+p.1,s ε+p.2),
       fun p : ℝ × ℝ => Real.log (Ω ε (s ε+p.1,s ε+p.2)),
       fun p : ℝ × ℝ => φ ε (s ε+p.1,s ε+p.2))
    (∀ w : List Bool, w.length ≤ 3 → TendstoUniformlyOn
      (fun k => wordPartial Q w (B (εn k)).1) (wordPartial Q w (B ε₀).1) atTop E) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (B (εn k)).2.1) (wordPartial Q w (B ε₀).2.1) atTop E) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (B (εn k)).2.2) (wordPartial Q w (B ε₀).2.2) atTop E) := by
  intro δ Q E s B
  let D := fun ε => Bnc181.bnc04Domain a (uEps ε) (X ε)
  let T := centreTriangle 0 (0+δ)
  let shift := fun ε (p : ℝ × ℝ) => (s ε+p.1,s ε+p.2)
  have hδ : 0 < δ := hη.trans_le hηL
  have hX' (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ≤ X ε := by
    linarith [hX ε hε]
  have hTri := bnc0906_actual_shifted_left_triangle_of_bn05 hq hΛ ha ha1 hJ hε₀ hmem hl hX' hBn05
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,H⟩ := hBn05
    have hm : bncFamilyCutoff (eps1 a) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (H ε ⟨(hJ hε).1,(hJ hε).2.trans_le hm⟩).2.1
  have hstart (ε : ℝ) (hε : ε ∈ Icc εa εb) : a ≤ s ε := by
    have he := (hJ hε).1
    have hu := bn01_strictAntiOn.antitoneOn he (he.trans_le hε.2) hε.2
    have hw : δ ≤ uEps εb-a := min_le_right _ _
    dsimp [s]
    linarith
  have hT (ε : ℝ) (hε : ε ∈ Icc εa εb) : MapsTo (shift ε) T (D ε) := by
    intro p hp
    rcases hp with ⟨h0,h1,h2⟩
    change a ≤ s ε+p.1 ∧ s ε+p.1 ≤ uEps ε ∧
      s ε+p.1 ≤ s ε+p.2 ∧ s ε+p.2 ≤ X ε
    have he : s ε+δ = uEps ε := by dsimp [s]; ring
    exact ⟨by linarith [hstart ε hε],by linarith,by linarith,by linarith [hX' ε hε]⟩
  have hQ (ε : ℝ) (hε : ε ∈ Icc εa εb) : MapsTo (shift ε) Q (D ε) := by
    intro p hp
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hp
    change a ≤ s ε+p.1 ∧ s ε+p.1 ≤ uEps ε ∧
      s ε+p.1 ≤ s ε+p.2 ∧ s ε+p.2 ≤ X ε
    have he : s ε+δ = uEps ε := by dsimp [s]; ring
    exact ⟨by linarith [hstart ε hε],by linarith,by linarith,by linarith [hX ε hε]⟩
  have hET : E ⊆ T := by
    intro p hp
    obtain ⟨⟨⟨h1,h2⟩,_⟩,he⟩ := hp
    exact ⟨by linarith,by linarith,by linarith⟩
  have huT := uniqueDiffOn_centreTriangle (show (0:ℝ) < 0+δ by linarith)
  have huQ := (bnc0904_closed_calculus δ hη).1
  have lift {Y : ℝ → ℝ × ℝ → ℝ} {j : ℕ}
      (hY : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (Y ε) (D ε))
      (hLim : UniformJetLimit j T (fun k => Y (εn k) ∘ shift (εn k)) (Y ε₀ ∘ shift ε₀))
      (w : List Bool) (hw : w.length ≤ j) :
      TendstoUniformlyOn (fun k => wordPartial Q w (Y (εn k) ∘ shift (εn k)))
        (wordPartial Q w (Y ε₀ ∘ shift ε₀)) atTop E := by
    have hEq (ε : ℝ) (hε : ε ∈ Icc εa εb) :
        EqOn (wordPartial T w (Y ε ∘ shift ε)) (wordPartial Q w (Y ε ∘ shift ε)) E := by
      intro p hp
      have hreg : ContDiffOn ℝ w.length (Y ε) (D ε) := (hY ε hε).of_le (by exact_mod_cast hw)
      exact (edge_word_shift huT (hSol ε hε).2.1 (hT ε hε) w hreg (hET hp)).trans
        (edge_word_shift huQ (hSol ε hε).2.1 (hQ ε hε) w hreg hp.1).symm
    have hh := ((bnc0906_uniformJetLimit_iff_words.mp hLim) w hw).mono hET
    exact (hh.congr (Eventually.of_forall (fun k => hEq (εn k) (hmem k)))).congr_right (hEq ε₀ hε₀)
  exact ⟨lift (j := 3) (fun ε hε => (hSol ε hε).2.2.2.1.of_le (by norm_num)) hTri.1,
    lift (j := 2) (fun ε hε => ((hSol ε hε).2.2.1.log
      (fun p hp => ((hSol ε hε).2.2.2.2.2.1 p hp).ne')).of_le (by norm_num)) hTri.2.1,
    lift (j := 2) (fun ε hε => (hSol ε hε).2.2.2.2.1.of_le (by norm_num)) hTri.2.2⟩

end CriticalCollapse.BnChainD
