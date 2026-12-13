module

public import CriticalCollapse.Proofs.C3x213.CentreJet
public import CriticalCollapse.Proofs.Znorm186.JetNorm
public import CriticalCollapse.Proofs.Znorm186.JetBounds
public import CriticalCollapse.Proofs.Loc4Ball156.Slice
public import CriticalCollapse.Proofs.GtCt14d.OperatorJets

@[expose] public section
namespace CriticalCollapse.C3x213
open Set Loc4 Loc4b GtCt14 Abel Loc4Tame157
open _root_.CriticalCollapse.Inv

/-- Graph node C3-X, proof step 4: for a class-`U_J`
solution whose scalar source `N` is `C²` with `|N|₂ ≤ U`, the scalar
correction `ψ = S[N]` has classical `C³` norm at most `2δU`. Orders `≤ 2`
come from S3′ (vanishing case), order 3 from the LOC4-S top estimate, both
using that `N` and `N_ρ` vanish on `Γ`. -/
theorem c3x_scalarCkBound {Λ t₀ δ U : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hX : X ∈ classUJ Λ F t₀ δ)
    (hN : ContDiffOn ℝ 2 (SmallSet2.Unique.scalarSource t₀ δ X) (deltaJ t₀ δ))
    (hU0 : 0 ≤ U)
    (hN2 : fieldOrderNorm 2 (deltaJ t₀ δ) (SmallSet2.Unique.scalarSource t₀ δ X) ≤ U) :
    fieldCkNorm 3 (deltaJ t₀ δ) (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) ≤
      2*δ*U := by
  let D := deltaJ t₀ δ
  let N := SmallSet2.Unique.scalarSource t₀ δ X
  have hc : IsCompact D := isCompact_deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hcl : D ⊆ closure (interior D) := subset_closure_interior_deltaJ t₀ hδ
  have h0 : ∀ t, ((0:ℝ),t) ∈ D → N (0,t) = 0 :=
    SmallSet2.gtCt14Uniqueness_sourceCentre hδ hX
  have h1 : ∀ t, ((0:ℝ),t) ∈ D → partialU D N (0,t) = 0 :=
    c3x_scalarSource_rhoCentre hδ hX
  have h2 : ∀ q ∈ D, ∀ d₁ d₂ : Bool, |pd D d₁ (pd D d₂ N) q| ≤ U := by
    intro q hq d₁ d₂
    have hh := Znorm186.abs_foldr_pd_le_orderNorm hc hu hcl hN [d₁,d₂] rfl hq
    exact hh.trans hN2
  obtain ⟨hfirst, hzero⟩ := Loc4Ball156.vanishing_jet_bounds hδ hN h0 h1 h2
  have hρ : ∀ p ∈ D, p.1 ≤ δ/2 := fun p hp => hp.2.1
  have hρ0 : ∀ p ∈ D, 0 ≤ p.1 := fun p hp => hp.1
  -- first-order bound
  have hfirst' : ∀ p ∈ D, ∀ d : Bool, |pd D d N p| ≤ U*(δ/2) := fun p hp d =>
    (hfirst p hp d).trans (mul_le_mul_of_nonneg_left (hρ p hp) hU0)
  have hN1 : fieldOrderNorm 1 D N ≤ U*(δ/2) := by
    apply orderNorm_le_of_mixed hu hcl (hN.of_le (by norm_num)) (by positivity)
    intro a b hab p hp
    rcases a with _ | _ | a
    · simp at hab; subst hab
      simpa [pd] using hfirst' p hp false
    · simp at hab; subst hab
      simpa [pd] using hfirst' p hp true
    · omega
  -- order three
  have hψ3 : ContDiffOn ℝ 3 (sideS N) D :=
    SmallSet2.loc4S_regularity hδ (m := 3) (by norm_num) hN
  have htop := SmallSet2.loc4S_topNorm hδ (m := 3) (by norm_num) (g := N) hN
  norm_num at htop
  change fieldOrderNorm 3 D (sideS N) ≤ 3/2*(fieldOrderNorm 1 D N +
    2/3*δ*fieldOrderNorm 2 D N) at htop
  have h3 : fieldOrderNorm 3 D (sideS N) ≤ 2*δ*U := by
    refine htop.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hN2 (by positivity : (0:ℝ) ≤ 2/3*δ)]
  -- orders at most two
  have hB : ∀ p ∈ D, |N p| ≤ U*δ/4 * p.1 := by
    intro p hp
    have hz := hzero p hp
    have : U*p.1^2/2 ≤ U*δ/4*p.1 := by
      have := mul_le_mul_of_nonneg_left (hρ p hp) (mul_nonneg hU0 (hρ0 p hp))
      nlinarith
    linarith
  have hC0 : ∀ g : ℝ × ℝ → ℝ, (∀ p ∈ D, |g p| ≤ U*(δ/2)) →
      SideS.sideC0Norm t₀ δ g ≤ U*(δ/2) := by
    intro g hg
    apply Real.sSup_le _ (by positivity)
    rintro z ⟨q, hq, rfl⟩
    exact hg q hq
  have hg : DsS3.sideC1Norm t₀ δ N ≤ U*(δ/2) := by
    unfold DsS3.sideC1Norm
    refine max_le (hC0 N ?_) (max_le (hC0 _ ?_) (hC0 _ ?_))
    · intro p hp
      have hz := hzero p hp
      have hh : U*p.1^2/2 ≤ U*(δ/2) := by
        have a1 := hρ p hp
        have a0 := hρ0 p hp
        have : p.1^2 ≤ δ/2 := by nlinarith
        nlinarith
      linarith
    · intro p hp; exact (by simpa [pd] using hfirst' p hp true : |partialU D N p| ≤ U*(δ/2))
    · intro p hp; exact (by simpa [pd] using hfirst' p hp false : |partialV D N p| ≤ U*(δ/2))
  have hJ := sideS_jetBound_two hδ (by linarith) (by positivity) (by positivity)
    (hN.of_le (by norm_num)) hB hg
  have hJc : (2*(U*δ/4)+2*(U*(δ/2)))*(δ/2) ≤ 2*δ*U := by
    have : δ*δ ≤ δ := by nlinarith
    nlinarith
  apply Real.sSup_le _ (by positivity)
  rintro z ⟨j, hj, d, p, hp, rfl⟩
  by_cases hj2 : j ≤ 2
  · rw [C3Ab3Full.fieldPartial_eq_word hu hψ3 j (by omega) d p hp]
    refine (Znorm186.jetDist_flatWord_le hJ (C3Ab3Full.fieldWord d)
      (by simpa [C3Ab3Full.fieldWord] using hj2) p hp).trans hJc
  · have hj3 : j = 3 := by omega
    subst hj3
    exact (Loc4D3.abs_fieldPartial_le_orderNorm hc hu hψ3 hp d).trans h3

end CriticalCollapse.C3x213
