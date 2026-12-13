module

public import CriticalCollapse.Proofs.BnChainE.BulkGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-BULK, the actual moving-polygon sequence
estimate. A single reference
solution on P_* supplies all reference jets on P_k by restriction.
The shifts and beta tend to zero, so the exact factor-six estimate
and uniform convergence hold for all sufficiently large indices.
L is common to the entire sequence and the source T0 uses the
untrimmed reference endpoint. Boundary errors are analytic inputs,
not fragments named as complete NC or DATA predecessors. -/
theorem bndBulk_moving_solutions
    {uIn uTop Xstar σ δ θ Λ r₀ R₀ : ℝ}
    (hu : uIn < uTop) (hσ : 0 < σ) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hX : uTop+δ/2 < Xstar-θ) (hr₀ : 0 < r₀)
    {s β : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hβ : ∀ n, 0 ≤ β n) (hβlim : Tendsto β atTop (𝓝 0))
    {Ω₀ rref φ₀ : ℝ × ℝ → ℝ}
    (hs₀ : IsDoubleNullSolution 3 Λ (bndBulkDomain (uIn-σ) uTop Xstar δ) Ω₀ rref φ₀)
    (hreference : ∀ p ∈ bndBulkDomain (uIn-σ) uTop Xstar δ,
      r₀ ≤ rref p ∧ ‖bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p‖ ≤ R₀)
    {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hsol : ∀ᶠ n in atTop,
      IsDoubleNullSolution 3 Λ (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (Ω n) (r n) (φ n))
    (hrpos : ∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ, 0 < r n p)
    (hnearErrors : ∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
      p.2=p.1+δ/2 →
      bndJetError (bndJet (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p)
        (bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p) ≤ β n)
    (htopErrors : ∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
      p.1=uTop →
      ‖bndL1PairEquiv (bndV (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p-
        bndV (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p)‖ ≤ β n) :
    ∃ L ≥ 0,
      (∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
        bndJetError (bndJet (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p)
          (bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p) ≤
          6*β n*Real.exp ((2*(2*L+1))*((uTop-uIn+σ)+(Xstar-uIn+σ)))) ∧
      ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ,
        bndJetError (bndJet (bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ) (bndField (Ω n) (r n) (φ n)) p)
          (bndJet (bndBulkDomain (uIn-σ) uTop Xstar δ) (bndField Ω₀ rref φ₀) p) < η := by
  let D₀ := bndBulkDomain (uIn-σ) uTop Xstar δ
  let D := fun n => bndBulkDomain (uIn-s n) uTop (Xstar-θ) δ
  let X₀ := bndField Ω₀ rref φ₀
  have hX₀ := (bndBulk_field_wave hs₀
    (fun p hp => hr₀.trans_le (hreference p hp).1)).1
  obtain ⟨L,hL,hestimate⟩ := bndBulk_frozen_stability (Λ := Λ) (R₀ := R₀) hr₀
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
  refine ⟨L,hL,hfinal,?_⟩
  intro η hη
  filter_upwards [hfinal,hboundlim.eventually (eventually_lt_nhds hη)] with n hn hηn p hp
  exact (hn p hp).trans_lt hηn

end CriticalCollapse.BnChainE
