module

public import CriticalCollapse.Proofs.BnChainE.NearCentreAmbient

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Loc4 Loc4b GtCt14 CentreExt Bnc181 BnChainD

/-- Graph node BND-NC, reference-only common ball
. The late approximants lie in the
fixed ball of radius one plus the reference datum norm. The radius
is explicit and independent of the approximating sequence. -/
theorem bndNc_reference_ball {a b : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hab : a < b) (hG : ContDiffOn ℝ 2 G (Icc a b))
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc a b))
      (iteratedDerivWithin j G (Icc a b)) atTop (Icc a b)) :
    ∀ᶠ n in atTop, fC2Norm a (b-a) (F n) ≤ fC2Norm a (b-a) G+1 := by
  let A := fC2Norm a (b-a) G+1
  have hA : 0 < A := by dsimp [A]; linarith [fC2Norm_nonneg a (b-a) G]
  have hh := (Filter.eventually_all (ι := Fin 3)).mpr (fun j =>
    Metric.tendstoUniformlyOn_iff.mp (hjets j (by omega)) 1 (by norm_num))
  filter_upwards [hh] with n hn
  apply Bnc238.fC2Norm_le_of_pointwise hA.le
  intro j hj x hx
  have hx' : x ∈ Icc a b := by simpa using hx
  have hd : |iteratedDerivWithin j (F n) (Icc a b) x-
      iteratedDerivWithin j G (Icc a b) x| < 1 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hn ⟨j,by omega⟩ x hx'
  have hreg : ContDiffOn ℝ 2 G (Icc a (a+(b-a))) := by simpa using hG
  have hg := abs_iteratedDerivWithin_le_fC2Norm (by linarith : 0 < b-a) hreg hj hx
  simp only [add_sub_cancel] at hg ⊢
  have hi : |iteratedDerivWithin j (F n) (Icc a b) x| ≤
      |iteratedDerivWithin j (F n) (Icc a b) x-iteratedDerivWithin j G (Icc a b) x|+
        |iteratedDerivWithin j G (Icc a b) x| := by
    simpa only [sub_add_cancel] using abs_add_le
      (iteratedDerivWithin j (F n) (Icc a b) x-iteratedDerivWithin j G (Icc a b) x)
      (iteratedDerivWithin j G (Icc a b) x)
  dsimp [A]
  linarith

/-- Graph node BND-NC, fixed-width source triangles
. Any width below the explicit
reference-only GT-CT-14 threshold works for every convergent datum
sequence. Only the late index depends on that sequence. -/
theorem bndNc_fixed_triangles {Λ a b δ : ℝ}
    (hΛ : Λ < 0) (hab : a < b) (hδ : 0 < δ)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc a b))
    (hG : ContDiffOn ℝ 2 G (Icc a b))
    (hδM : δ ≤ delta14 (4*(1+|Λ|+(fC2Norm a (b-a) G+1)^2)))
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
    ∀ η > 0, ∀ᶠ n in atTop,
      ∀ t, Icc t (t+δ) ⊆ Icc a b →
        centreTriangle t (t+δ) ⊆ D n → centreTriangle t (t+δ) ⊆ D₀ →
        JetDist 2 (centreTriangle t (t+δ)) (r n) r₀ η ∧
        JetDist 2 (centreTriangle t (t+δ)) (fun p => Real.log (Ω n p))
          (fun p => Real.log (Ω₀ p)) η ∧
        JetDist 2 (centreTriangle t (t+δ)) (φ n) φ₀ η := by
  let A := fC2Norm a (b-a) G+1
  let M := 4*(1+|Λ|+A^2)
  have hFA := bndNc_reference_ball hab hG hjets
  have hGA : fC2Norm a (b-a) G ≤ A := by dsimp [A]; linarith
  have huniform := bndNc_uniform_triangles (M := M) hΛ hab hδ hδM hF hG hFA hGA le_rfl hjets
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

/-- Graph node BND-NC, reference-only lower-strip width
. The lower comparison works for any
positive width below the displayed reference threshold and d/2.
All triangle, endpoint and ambient-jet transfers are derived. -/
theorem bndNc_fixed_lower_ambient
    {Λ a c H σ d δ : ℝ} (hΛ : Λ < 0) (hσ : 0 < σ) (hd : 0 < d) (hδ : 0 < δ) (hδd : δ ≤ d/2)
    (hab : a-2*σ < c-d/4) (hH : c ≤ H)
    {s Hn : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hHn : ∀ᶠ n in atTop, c ≤ Hn n)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc (a-2*σ) (c-d/4)))
    (hG : ContDiffOn ℝ 2 G (Icc (a-2*σ) (c-d/4)))
    (hδM : δ ≤ delta14 (4*(1+|Λ|+(fC2Norm (a-2*σ) ((c-d/4)-(a-2*σ)) G+1)^2)))
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc (a-2*σ) (c-d/4)))
      (iteratedDerivWithin j G (Icc (a-2*σ) (c-d/4))) atTop (Icc (a-2*σ) (c-d/4)))
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop,
      IsDoubleNullSolution 2 Λ (bnc04Domain (a-s n) c (Hn n)) (Ω n) (r n) (φ n) ∧
      (∀ p ∈ bnc04Domain (a-s n) c (Hn n), p ∉ centerLine → 0 < r n p) ∧
      (∀ t, (t,t) ∈ bnc04Domain (a-s n) c (Hn n) → r n (t,t)=0 ∧
        partialV (bnc04Domain (a-s n) c (Hn n)) (r n) (t,t)=1/2 ∧
        Ω n (t,t)=1 ∧ φ n (t,t)=F n t))
    (hB₀ : IsDoubleNullSolution 2 Λ (bnc04Domain (a-σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < r₀ p)
    (hc₀ : ∀ t, (t,t) ∈ bnc04Domain (a-σ) c H → r₀ (t,t)=0 ∧
      partialV (bnc04Domain (a-σ) c H) r₀ (t,t)=1/2 ∧ Ω₀ (t,t)=1 ∧ φ₀ (t,t)=G t) :
    ∀ η > 0, ∀ᶠ n in atTop,
      ∀ p : ℝ × ℝ, a-s n ≤ p.1 → p.1 ≤ c-d →
        p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) (r n) p-
          bnc05Jet (bnc04Domain (a-σ) c H) r₀ p‖ < η ∧
        ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) (fun p => Real.log (Ω n p)) p-
          bnc05Jet (bnc04Domain (a-σ) c H) (fun p => Real.log (Ω₀ p)) p‖ < η ∧
        ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) (φ n) p-
          bnc05Jet (bnc04Domain (a-σ) c H) φ₀ p‖ < η := by
  have huniform := bndNc_fixed_triangles hΛ hab hδ hF hG hδM hjets hB hB₀ hr₀ hc₀
  intro η hη
  have hsmall : ∀ᶠ n in atTop, |s n| ≤ σ := by
    have hslim : Tendsto (fun n => |s n|) atTop (𝓝 (0:ℝ)) := by simpa using hs.abs
    exact (hslim.eventually (eventually_lt_nhds hσ)).mono (fun _ hn => hn.le)
  filter_upwards [huniform (η/2) (by positivity),hB,hsmall,hHn]
    with n hn hBn hsn hHnn p hp₁ hp₂ hp₃ hp₄
  obtain ⟨hI,hTn,hT₀⟩ := bndNc_lower_domains hσ.le hsn hd hδd hHnn hH hp₁ hp₂
  have hp : p ∈ centreTriangle p.1 (p.1+δ) := ⟨le_rfl,hp₃,hp₄⟩
  obtain ⟨hr,hw,hf⟩ := hn p.1 hI hTn hT₀
  have hu := uniqueDiffOn_centreTriangle (show p.1 < p.1+δ by linarith)
  have hregn := hBn.1
  have hreg₀ := hB₀
  have hnr : ContDiffOn ℝ 2 (r n) (bnc04Domain (a-s n) c (Hn n)) :=
    hregn.2.2.2.1.of_le (by norm_num)
  have hrr : ContDiffOn ℝ 2 r₀ (bnc04Domain (a-σ) c H) := hreg₀.2.2.2.1.of_le (by norm_num)
  have hnw := hregn.2.2.1.log (fun p hp => (hregn.2.2.2.2.2.1 p hp).ne')
  have hrw := hreg₀.2.2.1.log (fun p hp => (hreg₀.2.2.2.2.2.1 p hp).ne')
  have hnf := hregn.2.2.2.2.1
  have hrf := hreg₀.2.2.2.2.1
  have heval {f g : ℝ × ℝ → ℝ}
      (hfn : ContDiffOn ℝ 2 f (bnc04Domain (a-s n) c (Hn n)))
      (hgf : ContDiffOn ℝ 2 g (bnc04Domain (a-σ) c H))
      (hj : JetDist 2 (centreTriangle p.1 (p.1+δ)) f g (η/2)) :
      ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) f p-
        bnc05Jet (bnc04Domain (a-σ) c H) g p‖ < η := by
    have hjn := bnc05_jet_subset hTn hu hregn.2.1 hfn hp
    have hj₀ := bnc05_jet_subset hT₀ hu hreg₀.2.1 hgf hp
    rw [← hjn,← hj₀]
    exact (bndNc_finite_jet (by positivity) hj hp).trans_lt (by linarith)
  exact ⟨heval hnr hrr hr,heval hnw hrw hw,heval hnf hrf hf⟩

end CriticalCollapse.BnChainE
