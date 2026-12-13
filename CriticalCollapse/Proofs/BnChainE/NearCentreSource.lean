module

public import CriticalCollapse.Proofs.BnChainE.NearCentreNull
public import CriticalCollapse.Proofs.BnChainE.ShiftedSolutions

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Loc4 Loc4b GtCt14 CentreExt Bnc181

/-- Graph node BND-NC, actual restrictions to sliding triangles
. The frozen solution and its source
centre normalization supply the complete GT-CT-14 uniqueness
class. All outgoing centre derivatives are restricted internally. -/
theorem bndNc_restrict_class {Λ t δ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hr : ∀ p ∈ D, p ∉ centerLine → 0 < r p)
    (hc : ∀ s, (s,s) ∈ D → r (s,s)=0 ∧ partialV D r (s,s)=1/2 ∧
      Ω (s,s)=1 ∧ φ (s,s)=F s)
    (hsub : centreTriangle t (t+δ) ⊆ D) :
    ContDiffOn ℝ 2 F (Icc t (t+δ)) ∧
      (pullbackRhoT r,(fun q => Real.log (pullbackRhoT Ω q)),pullbackRhoT φ) ∈
        classUJ Λ F t δ := by
  have hab : t < t+δ := by linarith
  have hT := uniqueDiffOn_centreTriangle hab
  have hsT := Model2.isDoubleNullSolution_mono hs hsub hT
  have hcen (s : ℝ) (hsI : s ∈ Icc t (t+δ)) :
      r (s,s)=0 ∧ partialV (centreTriangle t (t+δ)) r (s,s)=1/2 ∧
        Ω (s,s)=1 ∧ φ (s,s)=F s := by
    have hp : (s,s) ∈ centreTriangle t (t+δ) := ⟨hsI.1,le_rfl,hsI.2⟩
    obtain ⟨h0,hv,hΩ,hφ⟩ := hc s (hsub hp)
    refine ⟨h0,?_,hΩ,hφ⟩
    rw [Model2.partialV_subset hsub hT hp
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp))]
    exact hv
  have hrc := bnc04_hasRegularCentre hab hsT
    (fun p hp hlt => hr p (hsub hp) hlt.ne)
    (fun s hs => (hcen s hs).1) (fun s hs => (hcen s hs).2.1)
    (fun s hs => (hcen s hs).2.2.1)
  obtain ⟨hF,hX⟩ := C3Gauge.loc4Gauge_classUJ hΛ hδ hsT hrc
    (fun s hs => (hcen s hs).2.1) (fun s hs => (hcen s hs).2.2.1)
  have he : EqOn (fun s => φ (s,s)) F (Icc t (t+δ)) := fun s hs => (hcen s hs).2.2.2
  exact ⟨hF.congr he.symm, classUJ_congr_datum he hX⟩

/-- Graph node BND-NC, full null-coordinate lower comparison
. Convergent centre data select
one common positive triangle width before the index and starting
point. Every actual normalized frozen solution on a triangle in
both domains then converges through order two. No solution-map,
class-membership, coordinate, or interval-dependent estimate is
assumed. Source domain inclusions are explicit guards. -/
theorem bndNc_source_triangles {Λ a b δMax : ℝ}
    (hΛ : Λ < 0) (hab : a < b) (hδMax : 0 < δMax)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc a b))
    (hG : ContDiffOn ℝ 2 G (Icc a b))
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc a b))
      (iteratedDerivWithin j G (Icc a b)) atTop (Icc a b))
    {D : ℕ → Set (ℝ × ℝ)} {D₀ : Set (ℝ × ℝ)}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop, IsDoubleNullSolution 2 Λ (D n) (Ω n) (r n) (φ n) ∧
      (∀ p ∈ D n, p ∉ centerLine → 0 < r n p) ∧
      (∀ t, (t,t) ∈ D n → r n (t,t)=0 ∧ partialV (D n) (r n) (t,t)=1/2 ∧
        Ω n (t,t)=1 ∧ φ n (t,t)=F n t))
    (hB₀ : IsDoubleNullSolution 2 Λ D₀ Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ D₀, p ∉ centerLine → 0 < r₀ p)
    (hc₀ : ∀ t, (t,t) ∈ D₀ → r₀ (t,t)=0 ∧ partialV D₀ r₀ (t,t)=1/2 ∧
      Ω₀ (t,t)=1 ∧ φ₀ (t,t)=G t) :
    ∃ δ > 0, δ ≤ δMax ∧ ∀ η > 0, ∀ᶠ n in atTop,
      ∀ t, Icc t (t+δ) ⊆ Icc a b →
        centreTriangle t (t+δ) ⊆ D n → centreTriangle t (t+δ) ⊆ D₀ →
        JetDist 2 (centreTriangle t (t+δ)) (r n) r₀ η ∧
        JetDist 2 (centreTriangle t (t+δ)) (fun p => Real.log (Ω n p))
          (fun p => Real.log (Ω₀ p)) η ∧
        JetDist 2 (centreTriangle t (t+δ)) (φ n) φ₀ η := by
  obtain ⟨A,hA,hFA,hGA⟩ := bndNc_common_ball hab hG hjets
  let M := 4*(1+|Λ|+A^2)
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M]; nlinarith [sq_nonneg A]
  have hδ14 := (GtCt14e.gtCt14 Λ hΛ M hM).1
  let δ := min δMax (delta14 M)
  have hδ : 0 < δ := lt_min hδMax hδ14
  have hδM : δ ≤ delta14 M := min_le_right _ _
  have huniform := bndNc_uniform_triangles hΛ hab hδ hδM hF hG hFA hGA le_rfl hjets
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro η hη
  filter_upwards [huniform (η/4) (by positivity),hB] with n hn hBn t hI hTn hT₀
  have hX := (bndNc_restrict_class hΛ hδ hBn.1 hBn.2.1 hBn.2.2 hTn).2
  have hY := (bndNc_restrict_class hΛ hδ hB₀ hr₀ hc₀ hT₀).2
  obtain ⟨hr,hw,hf⟩ := hn t hI _ _ hX hY
  have hnr := (hBn.1.2.2.2.1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).mono hTn
  have hrr := (hB₀.2.2.2.1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).mono hT₀
  have hnw := (hBn.1.2.2.1.log (fun p hp => (hBn.1.2.2.2.2.2.1 p hp).ne')).mono hTn
  have hrw := (hB₀.2.2.1.log (fun p hp => (hB₀.2.2.2.2.2.1 p hp).ne')).mono hT₀
  have hnf := hBn.1.2.2.2.2.1.mono hTn
  have hrf := hB₀.2.2.2.2.1.mono hT₀
  have he : 4*(η/4)=η := by ring
  exact ⟨by simpa only [he] using bndNc_actual_null_jets hδ (by positivity) hnr hrr hr,
    by simpa only [he] using bndNc_actual_null_jets hδ (by positivity) hnw hrw hw,
    by simpa only [he] using bndNc_actual_null_jets hδ (by positivity) hnf hrf hf⟩

/-- Graph node BND-NC, the actual lower-strip inclusions
. The sliding triangle is contained
in both source polygons and its entire centre interval is in I_tot,
including when its starting point is below u_in. -/
theorem bndNc_lower_domains {a c σ s d δ H X t : ℝ}
    (hσ : 0 ≤ σ) (hs : |s| ≤ σ) (hd : 0 < d) (hδ : δ ≤ d/2)
    (hH : c ≤ H) (hX : c ≤ X) (ht : a-s ≤ t) (htc : t ≤ c-d) :
    Icc t (t+δ) ⊆ Icc (a-2*σ) (c-d/4) ∧
      centreTriangle t (t+δ) ⊆ bnc04Domain (a-s) c H ∧
      centreTriangle t (t+δ) ⊆ bnc04Domain (a-σ) c X := by
  have hs' := abs_le.mp hs
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro p hp
    exact ⟨ht.trans hp.1,by linarith [hp.2.1,hp.2.2],hp.2.1,by linarith [hp.2.2]⟩
  · intro p hp
    exact ⟨by linarith [hp.1],by linarith [hp.2.1,hp.2.2],hp.2.1,by linarith [hp.2.2]⟩

end CriticalCollapse.BnChainE
