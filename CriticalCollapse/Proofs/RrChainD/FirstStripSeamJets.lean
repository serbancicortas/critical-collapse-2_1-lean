module

public import CriticalCollapse.Proofs.RrChainD.MixedSeamCoverage
public import CriticalCollapse.Proofs.RrChainD.AmbientNullJets

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Geom Gcc258 LocRi191 DoubleNull

/-- Along a closed outgoing segment the Raychaudhuri equation propagates
strict positivity of the terminal radius derivative backwards. This is
the sign used to recover the lapse data in the STRIP2-G source chart
(GT-CONT §2.9). -/
theorem strip2G_outgoingSlope_fromTerminal {P : Set (ℝ × ℝ)}
    {Λ t a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hSol : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hCone : ∀ v ∈ Icc a b, (t,v) ∈ P)
    (hr : ∀ v ∈ Icc a b, 0 ≤ r (t,v))
    (hEnd : 0 < partialV P r (t,b)) :
    ∀ v ∈ Icc a b, 0 < partialV P r (t,v) := by
  let q := fun p => (Ω p)⁻¹ * partialV P r p
  have hq : ContDiffOn ℝ 1 q P := by
    apply ContDiffOn.mul
    · apply (hSol.2.2.1.of_le (by norm_num)).inv
      exact fun p hp => (hSol.2.2.2.2.2.1 p hp).ne'
    · exact contDiffOn_partialV (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1
  have hD (v : ℝ) (hv : v ∈ Icc a b) :
      HasDerivWithinAt (fun w => q (t,w)) (partialV P q (t,v)) (Icc a b) v :=
    GammaCe.trace_hasDerivWithinAt hCone (hq.differentiableOn (by norm_num) _ (hCone v hv))
  have hMono : AntitoneOn (fun w => q (t,w)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun v hv => (hD v hv).continuousWithinAt
    · intro v hv
      have hv' : v ∈ Ioo a b := by simpa only [interior_Icc] using hv
      exact ((hD v (Ioo_subset_Icc_self hv')).hasDerivAt
        (Icc_mem_nhds hv'.1 hv'.2)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv' : v ∈ Icc a b := Ioo_subset_Icc_self hv
      rw [((hD v hv').hasDerivAt (Icc_mem_nhds hv.1 hv.2)).deriv]
      change partialV P q (t,v) ≤ 0
      rw [show partialV P q (t,v) = -((Ω (t,v))⁻¹*r (t,v)*partialV P φ (t,v)^2) from
        (hSol.2.2.2.2.2.2 (t,v) (hCone v hv')).2.2.2.2]
      exact neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (hSol.2.2.2.2.2.1 _ (hCone v hv')).le) (hr v hv'))
        (sq_nonneg _))
  intro v hv
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hqv : 0 < q (t,v) :=
    (mul_pos (inv_pos.mpr (hSol.2.2.2.2.2.1 _ (hCone b hb))) hEnd).trans_le
      (hMono hv hb hv.2)
  exact pos_of_mul_pos_right hqv (inv_nonneg.mpr (hSol.2.2.2.2.2.1 _ (hCone v hv)).le)

/-- STRIP2-G and STRIP2-J source identification at the incoming edge.
Once the truncated mixed solution is realized, terminal slope positivity
suffices for matching the prescribed cone. Compact continuation then
identifies the first-strip fields and incoming derivatives on the entire
closed seam in the ambient development. -/
theorem strip2GJ_firstStripSeamJets {Λ uIn t X seam η : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ O R F : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < seam) (hX : seam ≤ X)
    (hdata : MixedData 3 Λ uIn t X η a XL Ω r φ)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2))
    (hd : IsMaximalBackwardDevelopment d)
    (hSol : IsDoubleNullSolution 3 Λ (kM uIn t seam) O R F)
    (hCentre : HasCenterData (kM uIn t seam) a O R F)
    (hOut : ∀ v ∈ Icc t seam, R (t,v) = (XL v).1 ∧ F (t,v) = (XL v).2.2)
    (hEnd : 0 < partialV (kM uIn t seam) R (t,seam)) :
    kM uIn t seam ⊆ d.domain ∧
    ∀ u ∈ Icc uIn t,
      d.lapse (u,seam) = O (u,seam) ∧ d.radius (u,seam) = R (u,seam) ∧
      d.scalar (u,seam) = F (u,seam) ∧
      partialU d.domain d.lapse (u,seam) = partialU (kM uIn t seam) O (u,seam) ∧
      partialU d.domain d.radius (u,seam) = partialU (kM uIn t seam) R (u,seam) ∧
      partialU d.domain d.scalar (u,seam) = partialU (kM uIn t seam) F (u,seam) ∧
      partialV d.domain d.radius (u,seam) = partialV (kM uIn t seam) R (u,seam) ∧
      partialV d.domain d.scalar (u,seam) = partialV (kM uIn t seam) F (u,seam) := by
  let P := kM uIn t seam
  have hCone (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ P :=
    ⟨hdata.u_lt.le,le_rfl,hv.1,hv.2⟩
  have hSlope := strip2G_outgoingSlope_fromTerminal ht hSol hCone
    (fun v hv => (hCentre.1 (t,v) (hCone v hv)).1) hEnd
  obtain ⟨hCov,hMatch⟩ := strip2GJ_knownPart_fromSourceFields hΛ ht hX hdata d hd
    hSol hCentre hOut hSlope
  have hSub : P ⊆ d.domain := fun p hp =>
    hCov ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩,hp.2.2.2⟩
  refine ⟨hSub,?_⟩
  intro u hu
  have hp : (u,seam) ∈ P := ⟨hu.1,hu.2,hu.2.trans ht.le,le_rfl⟩
  have hIn {f g : ℝ × ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
      (hf : ContDiffOn ℝ k f d.domain) (hg : ContDiffOn ℝ k g P)
      (hEq : EqOn f g P) :
      partialU d.domain f (u,seam) = partialU P g (u,seam) :=
    strip2G_ambientIncomingJet hSub Subset.rfl hSol.2.1
      (hf.differentiableOn (by exact_mod_cast (Nat.ne_of_gt hk)))
      (hg.differentiableOn (by exact_mod_cast (Nat.ne_of_gt hk))) hEq hp
  have hV {f g : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f d.domain)
      (hEq : EqOn f g P) :
      partialV d.domain f (u,seam) = partialV P g (u,seam) :=
    (Model2.partialV_subset hSub hSol.2.1 hp (hf _ (hSub hp))).symm.trans
      (partialV_congr hEq hp)
  exact ⟨(hMatch _ hp).1,(hMatch _ hp).2.1,(hMatch _ hp).2.2,
    hIn (by norm_num) d.solution.2.2.1 hSol.2.2.1 (fun p hp => (hMatch p hp).1),
    hIn (by norm_num) d.solution.2.2.2.1 hSol.2.2.2.1 (fun p hp => (hMatch p hp).2.1),
    hIn (by norm_num) d.solution.2.2.2.2.1 hSol.2.2.2.2.1 (fun p hp => (hMatch p hp).2.2),
    hV (d.solution.2.2.2.1.differentiableOn (by norm_num)) (fun p hp => (hMatch p hp).2.1),
    hV (d.solution.2.2.2.2.1.differentiableOn (by norm_num)) (fun p hp => (hMatch p hp).2.2)⟩

end CriticalCollapse.RrChainD
