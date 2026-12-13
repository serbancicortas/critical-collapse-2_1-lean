module

public import CriticalCollapse.Proofs.BnChainE.BulkTopTrace
public import CriticalCollapse.Proofs.BnChainE.ShiftedSolutions

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-BULK, regularity of the actual field
. Positive lapse is already in the
frozen solution; no positive-radius premise is needed here. -/
theorem bndBulk_field_regular {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ) :
    ContDiffOn ℝ 3 (bndField Ω r φ) D := by
  exact (hs.2.2.2.1.of_le (by norm_num)).prodMk
    ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).prodMk hs.2.2.2.2.1)

/-- Graph node BND-BULK, complete canonical-boundary analytic
assembly. The reference solution
supplies r0,R0 on P_*. The near-centre convergence and actual
tangential top-data convergence construct precisely the source
beta, including its limit. All bulk restrictions and boundary
identifications are derived, giving the factor-six estimate on
late P_k and whole-sequence uniform convergence. The convergence
premises are analytic inputs, not fragments named as predecessors. -/
theorem bndBulk_source_assembly
    {a c H σ δ θ Λ : ℝ}
    (hac : a < c) (hσ : 0 < σ) (hδ : 0 < δ) (hθ : 0 ≤ θ)
    (hH : c+δ/2 < H-θ)
    {s Hn : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hcut : ∀ᶠ n in atTop, H-θ ≤ Hn n)
    {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < r₀ p)
    {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop,
      IsDoubleNullSolution 3 Λ (bnc04Domain (a-s n) c (Hn n)) (Ω n) (r n) (φ n) ∧
        ∀ p ∈ bnc04Domain (a-s n) c (Hn n), p ∉ centerLine → 0 < r n p)
    (hnear : ∀ η > 0, ∀ᶠ n in atTop,
      ∀ p : ℝ × ℝ, a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        bndJetError
          (bndJet (bnc04Domain (a-s n) c (Hn n)) (bndField (Ω n) (r n) (φ n)) p)
          (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) < η)
    (htop : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun ξ => bndField (Ω n) (r n) (φ n) (c,ξ))
        (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ω₀ r₀ φ₀ (c,ξ)) (Icc (c+δ/2) (H-θ)))
      atTop (Icc (c+δ/2) (H-θ))) :
    let N := fun n => {p : ℝ × ℝ | a-s n ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ}
    let β := fun n => sSup ((fun p => bndJetError
      (bndJet (bnc04Domain (a-s n) c (Hn n)) (bndField (Ω n) (r n) (φ n)) p)
      (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p)) '' N n)+
        sSup ((bndTopError (Icc (c+δ/2) (H-θ))
          (fun ξ => bndField (Ω n) (r n) (φ n) (c,ξ))
          (fun ξ => bndField Ω₀ r₀ φ₀ (c,ξ))) '' Icc (c+δ/2) (H-θ))
    (∀ n, 0 ≤ β n) ∧ Tendsto β atTop (𝓝 0) ∧
      ∃ L ≥ 0,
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
  let K := fun n => bnc04Domain (a-s n) c (Hn n)
  let P₀ := bndBulkDomain (a-σ) c H δ
  let P := fun n => bndBulkDomain (a-s n) c (H-θ) δ
  let X₀ := bndField Ω₀ r₀ φ₀
  let X := fun n => bndField (Ω n) (r n) (φ n)
  let N := fun n => {p : ℝ × ℝ | a-s n ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ}
  let I := Icc (c+δ/2) (H-θ)
  let β := fun n => sSup ((fun p => bndJetError (bndJet (K n) (X n) p) (bndJet K₀ X₀ p)) '' N n)+
    sSup ((bndTopError I (fun ξ => X n (c,ξ)) (fun ξ => X₀ (c,ξ))) '' I)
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
  obtain ⟨L,hL,hbound,hlim⟩ := bndBulk_moving_solutions hac hσ hδ.le hθ hH hrmin hs
    hβ hβlim hsol₀ href' (hsetup.mono (fun _ hn => hn.1))
    (hsetup.mono (fun _ hn => hn.2.1)) hnear' htop'
  refine ⟨hβ,hβlim,L,hL,?_,?_⟩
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
