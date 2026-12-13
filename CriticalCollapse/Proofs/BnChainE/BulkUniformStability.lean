module

public import CriticalCollapse.Proofs.BnChainE.BulkSource

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-BULK, reference-only moving-family constant
. The Lipschitz constant is chosen
from the fixed reference solution before every shift, boundary-error
sequence and competing solution family. Only the late index depends
on the sequence. The exact factor-six bound uses the untrimmed
reference time T0 and the actual within-domain fifteen-component jets. -/
theorem bndBulk_uniform_moving_solutions
    {uIn uTop Xstar σ δ θ Λ r₀ R₀ : ℝ}
    (hu : uIn < uTop) (hσ : 0 < σ) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hX : uTop+δ/2 < Xstar-θ) (hr₀ : 0 < r₀)
    {Ω₀ rref φ₀ : ℝ × ℝ → ℝ}
    (hs₀ : IsDoubleNullSolution 3 Λ (bndBulkDomain (uIn-σ) uTop Xstar δ) Ω₀ rref φ₀)
    (hreference : ∀ p ∈ bndBulkDomain (uIn-σ) uTop Xstar δ,
      r₀ ≤ rref p ∧ ‖bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p‖ ≤ R₀) :
    ∃ L ≥ 0, ∀ (s β : ℕ → ℝ) (Ω r φ : ℕ → ℝ × ℝ → ℝ),
      Tendsto s atTop (𝓝 0) → (∀ n, 0 ≤ β n) → Tendsto β atTop (𝓝 0) →
      (∀ᶠ n in atTop,
      IsDoubleNullSolution 3 Λ (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (Ω n) (r n) (φ n)) →
      (∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ, 0 < r n p) →
      (∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
      p.2=p.1+δ/2 →
      bndJetError (bndJet (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p)
        (bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p) ≤ β n) →
      (∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
      p.1=uTop →
      ‖bndL1PairEquiv (bndV (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p-
        bndV (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p)‖ ≤ β n) →
      (∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
        bndJetError (bndJet (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p)
          (bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p) ≤
          6*β n*Real.exp ((2*(2*L+1))*((uTop-uIn+σ)+(Xstar-uIn+σ)))) ∧
      ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
        bndJetError (bndJet (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p)
          (bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p) < η := by
  obtain ⟨L,hL,hestimate⟩ := bndBulk_frozen_stability (Λ := Λ) (R₀ := R₀) hr₀
  refine ⟨L,hL,?_⟩
  intro s β Ω r φ hs hβ hβlim hsol hrpos hnearErrors htopErrors
  let D₀ := bndBulkDomain (uIn-σ) uTop Xstar δ
  let D := fun n => bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ
  let X₀ := bndField Ω₀ rref φ₀
  have hX₀ := (bndBulk_field_wave hs₀
    (fun p hp => hr₀.trans_le (hreference p hp).1)).1
  let T₀ := (uTop-uIn+σ)+(Xstar-uIn+σ)
  let T₁ := (uTop-(uIn-σ))+((Xstar-θ)-(uIn-σ))
  have hT : T₁ ≤ T₀ := by dsimp [T₁,T₀]; linarith
  have hexp : Real.exp ((2*(2*L+1))*T₁) ≤ Real.exp ((2*(2*L+1))*T₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT (by positivity))
  have hboundlim : Tendsto (fun n => 6*β n*Real.exp ((2*(2*L+1))*T₀)) atTop (𝓝 0) := by
    simpa using (hβlim.const_mul 6).mul_const (Real.exp ((2*(2*L+1))*T₀))
  have hsmall : ∀ᶠ n in atTop, 6*β n*Real.exp ((2*(2*L+1))*T₀) ≤ min 1 (r₀/2)/2 :=
    (hboundlim.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < min 1 (r₀/2)/2))).mono
      (fun _ h => h.le)
  have hshift : ∀ᶠ n in atTop, s n ≤ σ ∧ uIn-s n < uTop := by
    filter_upwards [hs.eventually (eventually_lt_nhds hσ),
      hs.eventually (eventually_gt_nhds (by linarith : uIn-uTop < (0:ℝ)))] with n h1 h2
    exact ⟨h1.le,by linarith⟩
  have hfinal : ∀ᶠ n in atTop, ∀ p ∈ D n,
      bndJetError (bndJet (D n) (bndField (Ω n) (r n) (φ n)) p) (bndJet D₀ X₀ p) ≤
        6*β n*Real.exp ((2*(2*L+1))*T₀) := by
    filter_upwards [hsol,hrpos,hnearErrors,htopErrors,hsmall,hshift] with n hn hrn hnc htop hsm hsn
    have hcalc := bndBulk_domain_calculus hsn.2 hX
    have hDn : UniqueDiffOn ℝ (D n) := hcalc.2.2.2.1
    have hsub : D n ⊆ D₀ := by
      intro p hp
      exact ⟨by linarith [hp.1,hsn.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
    have hj (p : ℝ × ℝ) (hp : p ∈ D n) : bndJet (D n) X₀ p=bndJet D₀ X₀ p :=
      bndBulk_jet_restrict hsub hs₀.2.1 hDn (hX₀.of_le (by norm_num)) hp
    have hv (p : ℝ × ℝ) (hp : p ∈ D n) : bndV (D n) X₀ p=bndV D₀ X₀ p :=
      congrArg (fun w => (w.2.2.1,w.2.2.2.2)) (hj p hp)
    have hb : uIn-σ ≤ uIn-s n := by linarith [hsn.1]
    have hsref := Model2.isDoubleNullSolution_mono hs₀ hsub hDn
    have href : ∀ p ∈ D n, r₀ ≤ rref p ∧ ‖bndJet (D n) X₀ p‖ ≤ R₀ := by
      intro p hp
      rw [hj p hp]
      exact hreference p (hsub hp)
    have hres := hestimate (uIn-σ) (uIn-s n) uTop (Xstar-θ) δ hb hδ Ω₀ rref φ₀
      hsref hcalc.2.2.2.2 href (Ω n) (r n) (φ n) (β n) (hβ n) hn hrn
      (fun p hp he => by rw [hj p hp]; exact hnc p hp he)
      (fun p hp he => by rw [hv p hp]; exact htop p hp he)
      ((mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num) (hβ n))).trans hsm)
    intro p hp
    have hh := hres p hp
    rw [hj p hp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num) (hβ n)))
  refine ⟨hfinal,?_⟩
  intro η hη
  filter_upwards [hfinal,hboundlim.eventually (eventually_lt_nhds hη)] with n hn hηn p hp
  exact (hn p hp).trans_lt hηn

/-- Graph node BND-BULK, uniform canonical-boundary assembly
. All reference bounds and the one
Lipschitz constant are selected before every competing sequence.
The canonical beta is then constructed from its full near strip and
actual tangential top errors, and tends to zero. The exact factor-six
estimate holds eventually on each moving polygon. The errors here
are analytic inputs; no selected fragment is named as a predecessor. -/
theorem bndBulk_uniform_source_assembly
    {a c H σ δ θ Λ : ℝ}
    (hac : a < c) (hσ : 0 < σ) (hδ : 0 < δ) (hθ : 0 ≤ θ)
    (hH : c+δ/2 < H-θ)
    {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < r₀ p) :
    ∃ L ≥ 0, ∀ (s Hn : ℕ → ℝ) (Ω r φ : ℕ → ℝ × ℝ → ℝ),
      Tendsto s atTop (𝓝 0) → (∀ᶠ n in atTop, H-θ ≤ Hn n) →
      (∀ᶠ n in atTop,
      IsDoubleNullSolution 3 Λ (bnc04Domain (a-s n) c (Hn n)) (Ω n) (r n) (φ n) ∧
        ∀ p ∈ bnc04Domain (a-s n) c (Hn n), p ∉ centerLine → 0 < r n p) →
      (∀ η > 0, ∀ᶠ n in atTop,
      ∀ p : ℝ × ℝ, a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        bndJetError
          (bndJet (bnc04Domain (a-s n) c (Hn n)) (bndField (Ω n) (r n) (φ n)) p)
          (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) < η) →
      (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun ξ => bndField (Ω n) (r n) (φ n) (c,ξ))
        (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ω₀ r₀ φ₀ (c,ξ)) (Icc (c+δ/2) (H-θ)))
      atTop (Icc (c+δ/2) (H-θ))) →
    let N := fun n => {p : ℝ × ℝ | a-s n ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ}
    let β := fun n => sSup ((fun p => bndJetError
      (bndJet (bnc04Domain (a-s n) c (Hn n)) (bndField (Ω n) (r n) (φ n)) p)
      (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p)) '' N n)+
        sSup ((bndTopError (Icc (c+δ/2) (H-θ))
          (fun ξ => bndField (Ω n) (r n) (φ n) (c,ξ))
          (fun ξ => bndField Ω₀ r₀ φ₀ (c,ξ))) '' Icc (c+δ/2) (H-θ))
    (∀ n, 0 ≤ β n) ∧ Tendsto β atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (a-s n) c (H-θ) δ,
          bndJetError
            (bndJet (bnc04Domain (a-s n) c (Hn n)) (bndField (Ω n) (r n) (φ n)) p)
            (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) ≤
              6*β n*Real.exp ((2*(2*L+1))*((c-a+σ)+(H-a+σ)))) ∧
        ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (a-s n) c (H-θ) δ,
          bndJetError
            (bndJet (bnc04Domain (a-s n) c (Hn n)) (bndField (Ω n) (r n) (φ n)) p)
            (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) < η := by
  let K₀ := bnc04Domain (a-σ) c H
  let P₀ := bndBulkDomain (a-σ) c H δ
  let X₀ := bndField Ω₀ r₀ φ₀
  let I := Icc (c+δ/2) (H-θ)
  have hX₀ := bndBulk_field_regular hB₀
  have hP₀ := bndBulk_domain_calculus (by linarith : a-σ < c) (by linarith : c+δ/2 < H)
  have hsub₀ : P₀ ⊆ K₀ := fun p hp => ⟨hp.1,hp.2.1,by linarith [hp.2.2.1],hp.2.2.2⟩
  have hsol₀ := Model2.isDoubleNullSolution_mono hB₀ hsub₀ hP₀.2.2.2.1
  have hj₀ (p : ℝ × ℝ) (hp : p ∈ P₀) : bndJet P₀ X₀ p=bndJet K₀ X₀ p :=
    bndBulk_jet_restrict hsub₀ hB₀.2.1 hP₀.2.2.2.1 (hX₀.of_le (by norm_num)) hp
  obtain ⟨rmin,hrmin,Rmax,_,href⟩ := bndBulk_reference_bounds hB₀ hP₀.1
    (hP₀.2.2.1.mono interior_subset) hsub₀ (fun p hp => hr₀ p (hsub₀ hp) (by
      change ¬ p.1=p.2; linarith [hp.2.2.1]))
  have href' : ∀ p ∈ P₀, rmin ≤ r₀ p ∧ ‖bndJet P₀ X₀ p‖ ≤ Rmax := by
    intro p hp
    rw [hj₀ p hp]
    exact href p hp
  obtain ⟨L,hL,hAll⟩ := bndBulk_uniform_moving_solutions hac hσ hδ.le hθ hH
    hrmin hsol₀ href'
  refine ⟨L,hL,?_⟩
  intro s Hn Ω r φ hs hcut hB hnear htop
  let K := fun n => bnc04Domain (a-s n) c (Hn n)
  let P := fun n => bndBulkDomain (a-s n) c (H-θ) δ
  let X := fun n => bndField (Ω n) (r n) (φ n)
  let N := fun n => {p : ℝ × ℝ | a-s n ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ}
  let β := fun n => sSup ((fun p => bndJetError (bndJet (K n) (X n) p) (bndJet K₀ X₀ p)) '' N n)+
    sSup ((bndTopError I (fun ξ => X n (c,ξ)) (fun ξ => X₀ (c,ξ))) '' I)
  obtain ⟨hβ,hβnear,hβtop,hβlim⟩ := bndBulk_source_beta
    (show ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ N n,
      bndJetError (bndJet (K n) (X n) p) (bndJet K₀ X₀ p) < η from
        fun η hη => (hnear η hη).mono (fun n hn p hp => hn p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)) htop
  have hgeom : ∀ᶠ n in atTop, a-s n < c ∧ s n ≤ σ := by
    filter_upwards [hs.eventually (eventually_gt_nhds (by linarith : a-c < (0:ℝ))),
      hs.eventually (eventually_lt_nhds hσ)] with n hn hn'
    exact ⟨by linarith,hn'.le⟩
  have hsetup : ∀ᶠ n in atTop,
      IsDoubleNullSolution 3 Λ (P n) (Ω n) (r n) (φ n) ∧
      (∀ p ∈ P n, 0 < r n p) ∧
      (∀ p ∈ P n, bndJet (P n) (X n) p=bndJet (K n) (X n) p) := by
    filter_upwards [hB,hcut,hgeom] with n hn hcutn hgn
    have hcalc := bndBulk_domain_calculus hgn.1 hH
    have hsub : P n ⊆ K n := fun p hp =>
      ⟨hp.1,hp.2.1,by linarith [hp.2.2.1],hp.2.2.2.trans hcutn⟩
    exact ⟨Model2.isDoubleNullSolution_mono hn.1 hsub hcalc.2.2.2.1,
      fun p hp => hn.2 p (hsub hp) (by change ¬ p.1=p.2; linarith [hp.2.2.1]),
      fun p hp => bndBulk_jet_restrict hsub hn.1.2.1 hcalc.2.2.2.1
        ((bndBulk_field_regular hn.1).of_le (by norm_num)) hp⟩
  have hnear' : ∀ᶠ n in atTop, ∀ p ∈ P n, p.2=p.1+δ/2 →
      bndJetError (bndJet (P n) (X n) p) (bndJet P₀ X₀ p) ≤ β n := by
    filter_upwards [hsetup,hβnear,hgeom] with n hn hβn hgn p hp he
    have hp₀ : p ∈ P₀ := ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
    rw [hn.2.2 p hp,hj₀ p hp₀]
    exact hβn p ⟨hp.1,hp.2.1,by linarith [hp.2.2.1],by linarith⟩
  have htop' : ∀ᶠ n in atTop, ∀ p ∈ P n, p.1=c →
      ‖bndL1PairEquiv (bndV (P n) (X n) p-bndV P₀ X₀ p)‖ ≤ β n := by
    filter_upwards [hB,hsetup,hβtop,hcut,hgeom] with n hn hsn hβn hcn hgn p hp he
    have hξ : p.2 ∈ I := ⟨by linarith [hp.2.2.1],hp.2.2.2⟩
    have hmapn : MapsTo (fun ξ => (c,ξ)) I (K n) := fun ξ hξ =>
      ⟨hgn.1.le,le_rfl,by linarith [hξ.1],hξ.2.trans hcn⟩
    have hmap₀ : MapsTo (fun ξ => (c,ξ)) I K₀ := fun ξ hξ =>
      ⟨by linarith,le_rfl,by linarith [hξ.1],by linarith [hξ.2]⟩
    have hvn := congrArg (fun w => (w.2.2.1,w.2.2.2.2)) (hsn.2.2 p hp)
    have hp₀ : p ∈ P₀ := ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
    have hv₀ := congrArg (fun w => (w.2.2.1,w.2.2.2.2)) (hj₀ p hp₀)
    change bndV (P n) (X n) p=bndV (K n) (X n) p at hvn
    change bndV P₀ X₀ p=bndV K₀ X₀ p at hv₀
    rw [hvn,hv₀,show p=(c,p.2) from Prod.ext he rfl]
    exact (bndBulk_top_error_controls_V hH hn.1.2.1 hB₀.2.1
      ((bndBulk_field_regular hn.1).of_le (by norm_num))
      (hX₀.of_le (by norm_num)) hmapn hmap₀ hξ).trans (hβn p.2 hξ)
  obtain ⟨hbound,hlim⟩ := hAll s β Ω r φ hs
    hβ hβlim (hsetup.mono (fun _ hn => hn.1))
    (hsetup.mono (fun _ hn => hn.2.1)) hnear' htop'
  refine ⟨hβ,hβlim,?_,?_⟩
  · filter_upwards [hbound,hsetup,hgeom] with n hn hsn hgn p hp
    have hp₀ : p ∈ P₀ := ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
    have H := hn p hp
    rwa [hsn.2.2 p hp,hj₀ p hp₀] at H
  · intro η hη
    filter_upwards [hlim η hη,hsetup,hgeom] with n hn hsn hgn p hp
    have hp₀ : p ∈ P₀ := ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
    have H := hn p hp
    rwa [hsn.2.2 p hp,hj₀ p hp₀] at H


end CriticalCollapse.BnChainE
