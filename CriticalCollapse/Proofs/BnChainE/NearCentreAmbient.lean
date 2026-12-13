module

public import CriticalCollapse.Proofs.BnChainE.NearCentreSource
public import CriticalCollapse.Proofs.BnChainD.JetReconstruction

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Loc4 Loc4b GtCt14 CentreExt Bnc181 BnChainD

/-- Graph node BND-NC, all seven ordered null jets
. The finite vector includes both
mixed orders, so the source C2 comparison retains all derivatives. -/
theorem bndNc_finite_jet {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hd : JetDist 2 D f g B) {p : ℝ × ℝ} (hp : p ∈ D) :
    ‖bnc05Jet D f p-bnc05Jet D g p‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  fin_cases i
  · exact hd.zero p hp
  · exact (hd.pd true).zero p hp
  · exact (hd.pd false).zero p hp
  · exact ((hd.pd true).pd true).zero p hp
  · exact ((hd.pd true).pd false).zero p hp
  · exact ((hd.pd false).pd true).zero p hp
  · exact ((hd.pd false).pd false).zero p hp

/-- Graph node BND-NC, uniform actual ambient jets on the
lower near-centre strip. The
common-width triangle construction, source domain inclusions,
normalization and closed-edge derivative restriction are all
performed in the proof. The reference domain extends below a.
Only the data convergence and actual frozen source solutions
remain analytic inputs; no local-comparison estimate is assumed. -/
theorem bndNc_lower_ambient
    {Λ a c H σ d : ℝ} (hΛ : Λ < 0) (hσ : 0 < σ) (hd : 0 < d)
    (hab : a-2*σ < c-d/4) (hH : c ≤ H)
    {s Hn : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hHn : ∀ᶠ n in atTop, c ≤ Hn n)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc (a-2*σ) (c-d/4)))
    (hG : ContDiffOn ℝ 2 G (Icc (a-2*σ) (c-d/4)))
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
    ∃ δ > 0, δ ≤ d/2 ∧ ∀ η > 0, ∀ᶠ n in atTop,
      ∀ p : ℝ × ℝ, a-s n ≤ p.1 → p.1 ≤ c-d →
        p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) (r n) p-
          bnc05Jet (bnc04Domain (a-σ) c H) r₀ p‖ < η ∧
        ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) (fun p => Real.log (Ω n p)) p-
          bnc05Jet (bnc04Domain (a-σ) c H) (fun p => Real.log (Ω₀ p)) p‖ < η ∧
        ‖bnc05Jet (bnc04Domain (a-s n) c (Hn n)) (φ n) p-
          bnc05Jet (bnc04Domain (a-σ) c H) φ₀ p‖ < η := by
  obtain ⟨δ,hδ,hδd,huniform⟩ := bndNc_source_triangles hΛ hab (by positivity : 0 < d/2)
    hF hG hjets hB hB₀ hr₀ hc₀
  refine ⟨δ,hδ,hδd,?_⟩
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
