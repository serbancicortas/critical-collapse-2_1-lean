module

public import CriticalCollapse.Proofs.BnChainE.BulkSource

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Bnc181 BnChainE

set_option autoImplicit false

/-- The bulk stability estimate applies on a different overlap polygon at
each index. Its radius lower bound and Grönwall constant come from the
reference solution on a single compact set. -/
theorem bndThmp_bulk_on_overlap
    {Λ a c H σ w : ℝ} {s Hn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hac : a < c) (hσ : 0 < σ) (hw : 0 < w) (hH : c + w / 2 < H)
    (hs : Tendsto s atTop (𝓝 0)) (hHn : ∀ᶠ n in atTop, c + w / 2 < Hn n)
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a - σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a - σ) c H, p ∉ centerLine → 0 < r₀ p)
    (hB : ∀ᶠ n in atTop,
      let Q := bnc04Domain (a - s n) c (Hn n)
      IsDoubleNullSolution 3 Λ Q (Ω n) (r n) (φ n) ∧
      ∀ p ∈ Q, p ∉ centerLine → 0 < r n p) :
    let Q := fun n => bnc04Domain (a - s n) c (Hn n)
    let Q₀ := bnc04Domain (a - σ) c H
    let P := fun n => bndBulkDomain (a - s n) c (min H (Hn n)) w
    let F := fun n => bndField (Ω n) (r n) (φ n)
    let F₀ := bndField Ω₀ r₀ φ₀
    (∀ β > 0, ∀ᶠ n in atTop, ∀ p ∈ P n, p.2 = p.1 + w / 2 →
      bndJetError (bndJet (Q n) (F n) p) (bndJet Q₀ F₀ p) ≤ β) →
    (∀ β > 0, ∀ᶠ n in atTop, ∀ p ∈ P n, p.1 = c →
      ‖bndL1PairEquiv (bndV (Q n) (F n) p - bndV Q₀ F₀ p)‖ ≤ β) →
    ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ P n,
      bndJetError (bndJet (Q n) (F n) p) (bndJet Q₀ F₀ p) < η := by
  intro Q Q₀ P F F₀ hnear htop η hη
  let P₀ := bndBulkDomain (a - σ) c H w
  have hcalc₀ := bndBulk_domain_calculus (by linarith : a - σ < c) hH
  have hsub₀ : P₀ ⊆ Q₀ := fun _ hp => ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩
  obtain ⟨m, hm, M, _, hbounds⟩ := bndBulk_reference_bounds hB₀ hcalc₀.1
    (hcalc₀.2.2.1.mono interior_subset) hsub₀
    (fun p hp => hr₀ p (hsub₀ hp) (by change p.1 ≠ p.2; linarith [hp.2.2.1]))
  obtain ⟨L, hL, hestimate⟩ := bndBulk_frozen_stability (Λ := Λ) (R₀ := M) hm
  let E := Real.exp ((2 * (2 * L + 1)) * ((c - (a - σ)) + (H - (a - σ))))
  have hE : 0 < E := Real.exp_pos _
  let β := min η (min 1 (m / 2)) / (12 * E)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hfactor : 6 * β * E = min η (min 1 (m / 2)) / 2 := by
    dsimp only [β]
    field_simp; ring
  have hsmall : 6 * β * E ≤ min 1 (m / 2) / 2 := by rw [hfactor]; linarith [min_le_right η (min 1 (m / 2))]
  have htol : 6 * β * E < η := by rw [hfactor]; linarith [min_le_left η (min 1 (m / 2))]
  filter_upwards [hs.eventually (eventually_lt_nhds hσ),
    hs.eventually (eventually_gt_nhds (sub_neg.mpr hac)), hHn, hB, hnear β hβ, htop β hβ]
    with n hsn hleft hwide hsol hnc htc
  have hcalc := bndBulk_domain_calculus (show a - s n < c by linarith) (lt_min hH hwide)
  have hsub : P n ⊆ Q n := fun _ hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2.trans (min_le_right _ _)⟩
  have href : P n ⊆ P₀ := fun _ hp =>
    ⟨by linarith [hp.1], hp.2.1, hp.2.2.1, hp.2.2.2.trans (min_le_left _ _)⟩
  have hsubref := href.trans hsub₀
  have hdiff := hcalc.2.2.2.1
  have hjs (p : ℝ × ℝ) (hp : p ∈ P n) : bndJet (P n) (F n) p = bndJet (Q n) (F n) p :=
    bndBulk_jet_restrict hsub hsol.1.2.1 hdiff ((bndBulk_field_regular hsol.1).of_le (by norm_num)) hp
  have hjr (p : ℝ × ℝ) (hp : p ∈ P n) : bndJet (P n) F₀ p = bndJet Q₀ F₀ p :=
    bndBulk_jet_restrict hsubref hB₀.2.1 hdiff ((bndBulk_field_regular hB₀).of_le (by norm_num)) hp
  have hV (p : ℝ × ℝ) (hp : p ∈ P n) :
      bndV (P n) (F n) p = bndV (Q n) (F n) p ∧ bndV (P n) F₀ p = bndV Q₀ F₀ p :=
    ⟨congrArg (fun j => (j.2.2.1, j.2.2.2.2)) (hjs p hp),
      congrArg (fun j => (j.2.2.1, j.2.2.2.2)) (hjr p hp)⟩
  have hexp : Real.exp ((2 * (2 * L + 1)) *
      ((c - (a - σ)) + (min H (Hn n) - (a - σ)))) ≤ E := by
    apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [min_le_left H (Hn n)]
  have hbound := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 6 * β by positivity)
  intro p hp
  have hres := hestimate (a - σ) (a - s n) c (min H (Hn n)) w (by linarith) hw.le
    Ω₀ r₀ φ₀ (Model2.isDoubleNullSolution_mono hB₀ hsubref hdiff) hcalc.2.2.2.2
    (fun z hz => by rw [hjr z hz]; exact hbounds z (href hz))
    (Ω n) (r n) (φ n) β hβ.le (Model2.isDoubleNullSolution_mono hsol.1 hsub hdiff)
    (fun z hz => hsol.2 z (hsub hz) (by change z.1 ≠ z.2; linarith [hz.2.2.1]))
    (fun z hz he => by rw [hjs z hz, hjr z hz]; exact hnc z hz he)
    (fun z hz he => by rw [(hV z hz).1, (hV z hz).2]; exact htc z hz he)
    (hbound.trans hsmall) p hp
  rw [hjs p hp, hjr p hp] at hres
  exact (hres.trans hbound).trans_lt htol

end CriticalCollapse.Cond
