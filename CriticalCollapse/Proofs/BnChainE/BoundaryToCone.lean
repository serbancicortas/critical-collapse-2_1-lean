module

public import CriticalCollapse.Proofs.BnChainE.UntranslatedJets
public import CriticalCollapse.Proofs.BnChainE.ConeProjection

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-THMp, near/top boundaries to original-cone
jets. For every strict cone segment
the source bulk estimate is applied with a positive endpoint
margin; the near and bulk sets cover the translated polygon.
Translation is removed against the extended reference, and all
closed-interval radius/scalar jets follow. The premises are the
analytic boundary conclusions of BND-NC and BND-DATA, not named
fragments of their full source predecessor contracts. -/
theorem bndThmp_cone_jets_from_boundaries
    {a c H σ δ Λ : ℝ} {s Hn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hac : a < c) (hσ : 0 < σ) (hδ : 0 < δ) (hH : c+δ/2 < H)
    (hs : Tendsto s atTop (𝓝 0)) (hHn : Tendsto Hn atTop (𝓝 H))
    (hB : ∀ n, IsDoubleNullSolution 3 Λ
      (bnc04Domain a (c+s n) (Hn n+s n)) (Ω n) (r n) (φ n))
    (hr : ∀ n, ∀ p ∈ bnc04Domain a (c+s n) (Hn n+s n),
      p ∉ centerLine → 0 < r n p)
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < r₀ p)
    (hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        bndJetError
          (bndJet (bnc04Domain (a-s n) c (Hn n))
            (bndField (fun p => Ω n (p.1+s n,p.2+s n))
              (fun p => r n (p.1+s n,p.2+s n))
              (fun p => φ n (p.1+s n,p.2+s n))) p)
          (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) < ε)
    (htop : ∀ θ > 0, c+δ/2 < H-θ → ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => bndField (Ω n) (r n) (φ n) (c+s n,ξ+s n))
        (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ω₀ r₀ φ₀ (c,ξ))
        (Icc (c+δ/2) (H-θ))) atTop (Icc (c+δ/2) (H-θ))) :
    ∀ b, a < b → b < H →
      (∀ j ≤ 2, TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fun ξ => r n (a,ξ)) (Icc a b))
        (iteratedDerivWithin j (fun ξ => r₀ (a,ξ)) (Icc a b)) atTop (Icc a b)) ∧
      (∀ j ≤ 2, TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fun ξ => φ n (a,ξ)) (Icc a b))
        (iteratedDerivWithin j (fun ξ => φ₀ (a,ξ)) (Icc a b)) atTop (Icc a b)) := by
  let D := fun n => bnc04Domain a (c+s n) (Hn n+s n)
  let Q := fun n => bnc04Domain (a-s n) c (Hn n)
  let K₀ := bnc04Domain (a-σ) c H
  let F := fun n => bndField (Ω n) (r n) (φ n)
  let Fh := fun n => bndField (fun p => Ω n (p.1+s n,p.2+s n))
    (fun p => r n (p.1+s n,p.2+s n)) (fun p => φ n (p.1+s n,p.2+s n))
  let F₀ := bndField Ω₀ r₀ φ₀
  have hshift (n : ℕ) : IsDoubleNullSolution 3 Λ (Q n)
      (fun p => Ω n (p.1+s n,p.2+s n))
      (fun p => r n (p.1+s n,p.2+s n))
      (fun p => φ n (p.1+s n,p.2+s n)) := by
    have himage := bndShift_polygon a (c+s n) (Hn n+s n) (s n)
    simp only [add_sub_cancel_right] at himage
    exact bndShift_solution himage (hB n)
  have hrshift (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Q n) (hoff : p ∉ centerLine) :
      0 < r n (p.1+s n,p.2+s n) := by
    apply hr n _ ⟨by linarith [hp.1],by linarith [hp.2.1],
      by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
    change ¬ p.1+s n=p.2+s n
    exact fun he => hoff (add_right_cancel he)
  intro b hab hbH
  let θ := min ((H-b)/2) ((H-(c+δ/2))/2)
  have hθ : 0 < θ := lt_min (by linarith) (by linarith)
  have hbθ : b < H-θ := by
    have h := min_le_left ((H-b)/2) ((H-(c+δ/2))/2)
    dsimp [θ] at *
    linarith
  have hcθ : c+δ/2 < H-θ := by
    have h := min_le_right ((H-b)/2) ((H-(c+δ/2))/2)
    dsimp [θ] at *
    linarith
  have hcut : ∀ᶠ n in atTop, H-θ ≤ Hn n :=
    (hHn.eventually (eventually_gt_nhds (by linarith : H-θ < H))).mono (fun _ h => h.le)
  have htop' : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun ξ => Fh n (c,ξ)) (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => F₀ (c,ξ)) (Icc (c+δ/2) (H-θ)))
      atTop (Icc (c+δ/2) (H-θ)) := htop θ hθ hcθ
  obtain ⟨_,_,_,_,_,hbulk⟩ := bndBulk_source_assembly
    hac hσ hδ hθ.le hcθ hs hcut hB₀ hr₀
    (Eventually.of_forall (fun n => ⟨hshift n,hrshift n⟩)) hnear htop'
  have hwhole := bndThmp_near_bulk_cover hδ.le hnear
    (fun ε hε => (hbulk ε hε).mono (fun n hn p hp₁ hp₂ hp₃ hp₄ =>
      hn p ⟨hp₁,hp₂,hp₃,hp₄⟩))
  have hW := bndThmp_untranslated_W hac hbθ (by linarith : H-θ ≤ H)
    hσ hs hB hB₀ hcut hwhole
  have hmem : ∀ᶠ n in atTop, MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a b) (D n) := by
    have hupper : Tendsto (fun n => Hn n+s n) atTop (𝓝 H) := by simpa using hHn.add hs
    filter_upwards [hs.eventually (eventually_gt_nhds (by linarith : a-c < (0:ℝ))),
      hupper.eventually (eventually_gt_nhds hbH)] with n hn hu ξ hξ
    exact ⟨le_rfl,by linarith,hξ.1,hξ.2.trans hu.le⟩
  have hmem₀ : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a b) K₀ :=
    fun ξ hξ => ⟨by linarith,hac.le,hξ.1,hξ.2.trans hbH.le⟩
  have hF (n : ℕ) : ContDiffOn ℝ 2 (F n) (D n) :=
    (bndBulk_field_regular (hB n)).of_le (by norm_num)
  have hF₀ : ContDiffOn ℝ 2 F₀ K₀ := (bndBulk_field_regular hB₀).of_le (by norm_num)
  have hv := bndThmp_fibre_jet_limit hab (fun n => (hB n).2.1)
    hB₀.2.1 hF hF₀ hmem hmem₀ hW
  have hreg : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (fun ξ => F n (a,ξ)) (Icc a b) := by
    filter_upwards [hmem] with n hn
    exact (hF n).comp (contDiffOn_const.prodMk contDiffOn_id) hn
  have hreg₀ : ContDiffOn ℝ 2 (fun ξ => F₀ (a,ξ)) (Icc a b) :=
    hF₀.comp (contDiffOn_const.prodMk contDiffOn_id) hmem₀
  let ℓr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let ℓφ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact ⟨bndThmp_projected_jet_limit ℓr hab hreg hreg₀ hv,
    bndThmp_projected_jet_limit ℓφ hab hreg hreg₀ hv⟩

end CriticalCollapse.BnChainE
