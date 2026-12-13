module

public import CriticalCollapse.Proofs.BnChainE.CornerTransfer

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181 GtCt14

/-- Graph node BND-NC, the complete source corner comparison
. The named BNC09-06 input retains
BOTH conclusions, including radius C3 on W-hat and unshifted C2
on the left part. The actual source solutions and extended reference
supply every carrier, positivity and agreement needed for reflection,
translation and logarithm transfer. No corner error is assumed.
The source solution inputs still need their complete BN-05/BND-EXT
instances, so this is a conditional source assembly. -/
theorem bndNc_corner_of_bnc0906
    {a c H σ d δ δL η Λ : ℝ} {cn Xn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ Ωe re φe : ℝ × ℝ → ℝ}
    (hd : 0 < d) (hδL : 0 < δL) (hη : 0 < η)
    (hδδ : δ ≤ (min δL η)) (hσ : 0 ≤ σ)
    (ha : a ≤ c-max d η) (hH : c+η ≤ H)
    (han : ∀ n, a ≤ cn n-max d η) (hHn : ∀ n, cn n+η ≤ Xn n)
    (hB : ∀ n, IsDoubleNullSolution 3 Λ (bnc04Domain a (cn n) (Xn n)) (Ω n) (r n) (φ n))
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain a c H) Ω₀ r₀ φ₀)
    (hBe : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ωe re φe)
    (heq : EqOn Ω₀ Ωe (bnc04Domain a c H) ∧
      EqOn r₀ re (bnc04Domain a c H) ∧ EqOn φ₀ φe (bnc04Domain a c H))
    (hBnc0906 :
      (UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => Ω n ∘ bnc0906Translate (cn n)) (Ω₀ ∘ bnc0906Translate c) ∧
       UniformJetLimit 3 (bndNcWindow d (min δL η) η)
        (fun n => r n ∘ bnc0906Translate (cn n)) (r₀ ∘ bnc0906Translate c) ∧
       UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => φ n ∘ bnc0906Translate (cn n)) (φ₀ ∘ bnc0906Translate c)) ∧
      (let L := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.2-p.1 ≤ δL ∧ p.1 ≤ c-d/2}
       UniformJetLimit 2 L Ω Ω₀ ∧ UniformJetLimit 2 L r r₀ ∧ UniformJetLimit 2 L φ φ₀)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      c-d ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        ‖bnc05Jet (bnc04Domain (a-(cn n-c)) c (Xn n-(cn n-c)))
          (fun q => r n (q.1+(cn n-c),q.2+(cn n-c))) p-
          bnc05Jet (bnc04Domain (a-σ) c H) re p‖ < ε ∧
        ‖bnc05Jet (bnc04Domain (a-(cn n-c)) c (Xn n-(cn n-c)))
          (fun q => Real.log (Ω n (q.1+(cn n-c),q.2+(cn n-c)))) p-
          bnc05Jet (bnc04Domain (a-σ) c H) (fun q => Real.log (Ωe q)) p‖ < ε ∧
        ‖bnc05Jet (bnc04Domain (a-(cn n-c)) c (Xn n-(cn n-c)))
          (fun q => φ n (q.1+(cn n-c),q.2+(cn n-c))) p-
          bnc05Jet (bnc04Domain (a-σ) c H) φe p‖ < ε := by
  have hδStar : 0 < min δL η := lt_min hδL hη
  have hδη : δ ≤ η := hδδ.trans (min_le_right _ _)
  let D := bnc04Domain a c H
  let E := bnc04Domain (a-σ) c H
  let Dn := fun n => bnc04Domain a (cn n) (Xn n)
  let Qn := fun n => bnc04Domain (a-(cn n-c)) c (Xn n-(cn n-c))
  have hDm := bndNc_window_maps (δ := (min δL η)) ha hH hη.le
  have hDnm (n : ℕ) := bndNc_window_maps (δ := (min δL η)) (han n) (hHn n) hη.le
  have hQ (n : ℕ) : UniqueDiffOn ℝ (Qn n) := by
    have hs := bndShift_solution (bndShift_polygon a (cn n) (Xn n) (cn n-c)) (hB n)
    have hc : cn n-(cn n-c)=c := by ring
    simpa only [hc] using hs.2.1
  have hDE : D ⊆ E := fun p hp => ⟨by linarith [hp.1],hp.2⟩
  have hshift (n : ℕ) : MapsTo
      (fun p : ℝ × ℝ => (p.1+(cn n-c),p.2+(cn n-c))) (Qn n) (Dn n) := by
    intro p hp
    exact ⟨by linarith [hp.1],by linarith [hp.2.1],
      by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
  have hstrip : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      c-d ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ → p ∈ Qn n := by
    apply Eventually.of_forall
    intro n p hp₁ hp₂ hp₃ hp₄
    have hmax := le_max_left d η
    have hn := han n
    have hX := hHn n
    exact ⟨by linarith,hp₂,hp₃,by linarith⟩
  have hW := bndNc_window_calculus hd hδStar hη
  have hrc : UniformJetLimit 2 (bndNcWindow d (min δL η) η)
      (fun n => r n ∘ bnc0906Translate (cn n)) (r₀ ∘ bnc0906Translate c) := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    exact bnc0906_uniformJetLimit_iff_words.mp hBnc0906.1.2.1 w (by omega)
  have hrl := bndNc_reflected_jet_limit hW.2 hB₀.2.1 (fun n => (hB n).2.1)
    hDm hDnm (fun n => (hB n).2.2.2.1.of_le (by norm_num))
    (hB₀.2.2.2.1.of_le (by norm_num)) hrc
  have hfl := bndNc_reflected_jet_limit hW.2 hB₀.2.1 (fun n => (hB n).2.1)
    hDm hDnm (fun n => (hB n).2.2.2.2.1.of_le (by norm_num))
    (hB₀.2.2.2.2.1.of_le (by norm_num)) hBnc0906.1.2.2
  have hΩl := bndNc_reflected_jet_limit hW.2 hB₀.2.1 (fun n => (hB n).2.1)
    hDm hDnm (fun n => (hB n).2.2.1.of_le (by norm_num))
    (hB₀.2.2.1.of_le (by norm_num)) hBnc0906.1.1
  have hwl := bndNc_log_jet_limit hW.1 hB₀.2.1 (fun n => (hB n).2.1)
    (hB₀.2.2.1.of_le (by norm_num)) (fun n => (hB n).2.2.1.of_le (by norm_num))
    (by unfold bnc0906Translate; fun_prop) hDm hDnm
    hB₀.2.2.2.2.2.1 (fun n => (hB n).2.2.2.2.2.1) hΩl
  have scalar {fn : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
      (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n)) (hg : ContDiffOn ℝ 2 g E)
      (he : EqOn f g D)
      (hl : TendstoUniformlyOn (fun n p => bnc05Jet (Dn n) (fn n) (bnc0906Translate (cn n) p))
        (fun p => bnc05Jet D f (bnc0906Translate c p)) atTop (bndNcWindow d (min δL η) η)) :=
    bndNc_corner_scalar hδη hδδ hB₀.2.1 (fun n => (hB n).2.1) hQ hBe.2.1
      hDE hg hfn he hDm hshift hstrip hl
  have hr := scalar (fun n => (hB n).2.2.2.1.of_le (by norm_num))
    (hBe.2.2.2.1.of_le (by norm_num)) heq.2.1 hrl
  have hf := scalar (fun n => (hB n).2.2.2.2.1.of_le (by norm_num))
    (hBe.2.2.2.2.1.of_le (by norm_num)) heq.2.2 hfl
  have hw := scalar (fun n => ((hB n).2.2.1.log
    (fun p hp => ((hB n).2.2.2.2.2.1 p hp).ne')).of_le (by norm_num))
    ((hBe.2.2.1.log (fun p hp => (hBe.2.2.2.2.2.1 p hp).ne')).of_le (by norm_num))
    (fun p hp => congrArg Real.log (heq.1 hp)) hwl
  intro ε hε
  filter_upwards [hr ε hε,hw ε hε,hf ε hε] with n hrn hwn hfn p hp₁ hp₂ hp₃ hp₄
  exact ⟨hrn p hp₁ hp₂ hp₃ hp₄,hwn p hp₁ hp₂ hp₃ hp₄,hfn p hp₁ hp₂ hp₃ hp₄⟩

end CriticalCollapse.BnChainE
