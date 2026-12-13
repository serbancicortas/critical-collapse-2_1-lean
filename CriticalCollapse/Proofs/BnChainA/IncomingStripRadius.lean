module

public import CriticalCollapse.Proofs.RrChainD.StandingSecondStripIncomingBounds
public import CriticalCollapse.Proofs.RrChainD.GSourceWidth

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 B0x287 Elem NCData Rrx294 Ri211 Gcc258 Geom LocRi191 MiscBGB RrChainD

/-- At a fixed outgoing label, a chart change preserving the incoming
coordinate preserves the radius and its incoming derivative on the
entire closed trace. -/
theorem bnasm_incoming_radius_trace {a b v w : ℝ} (hab : a < b)
    {D Q : Set (ℝ × ℝ)} {r R : ℝ × ℝ → ℝ}
    (hD : DifferentiableOn ℝ r D) (hQ : DifferentiableOn ℝ R Q)
    (hv : MapsTo (fun u : ℝ => (u,v)) (Icc a b) D)
    (hw : MapsTo (fun u : ℝ => (u,w)) (Icc a b) Q)
    (heq : ∀ u ∈ Icc a b, R (u,w) = r (u,v)) :
    ∀ u ∈ Icc a b, R (u,w) = r (u,v) ∧ partialU Q R (u,w) = partialU D r (u,v) := by
  have hdiff {p : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hf : DifferentiableOn ℝ f S)
      (hp : MapsTo (fun t : ℝ => (t,p)) (Icc a b) S)
      (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun t => f (t,p)) (partialU S f (u,p)) (Icc a b) u := by
    have hline : HasDerivWithinAt (fun t : ℝ => (t,p)) (1,0) (Icc a b) u := by
      simpa using (hasDerivWithinAt_id u (Icc a b)).prodMk
        (hasDerivWithinAt_const u (Icc a b) p)
    exact (hf _ (hp hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u hline hp
  intro u hu
  have hLeft := (hdiff hQ hw u hu).derivWithin (uniqueDiffOn_Icc hab _ hu)
  have hRight := ((hdiff hD hv u hu).congr_of_mem heq hu).derivWithin
    (uniqueDiffOn_Icc hab _ hu)
  exact ⟨heq u hu,hLeft.symm.trans hRight⟩

/-- Incoming radius data for the exterior size calculation, taken at the
actual strip entrance N on the prescribed mixed maximal development.
The radius rows are inherited by any outgoing reparametrization with the
same attained trace, in particular by the integral strip chart. -/
theorem bnasm_incoming_radius_from_prescribed_development
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > (0 : ℝ),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let t := uEps eps
    let c := b0c n
    let v := epsilonSeam c Λ eps
    let a := phiCenterLog (cEps c eps)
    ∀ X : ℝ, v ≤ X →
    ∀ XL : ℝ → ℝ × ℝ × ℝ,
    ∀ {η : ℝ} {OD RD FD : ℝ × ℝ → ℝ},
    MixedData 3 Λ uIn t X η a XL OD RD FD →
    ∀ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d →
    (∀ w ∈ Icc t v,
      d.radius (t,w) = r (t,b0Vchart n w) ∧
      d.scalar (t,w) = (1-eps)*φ (t,b0Vchart n w)) →
    ∀ {Q : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ} {l : ℝ},
      DifferentiableOn ℝ R Q →
      MapsTo (fun u : ℝ => (u,l)) (Icc uIn t) Q →
      (∀ u ∈ Icc uIn t, R (u,l) = d.radius (u,v)) →
      ∀ u ∈ Icc uIn t,
        |R (u,l)-|u|/2| ≤ C*|u|^(c^2+2) ∧
        |partialU Q R (u,l)+1/2| ≤ C*|u|^2 := by
  obtain ⟨U,hU,hU1,e,he,he1,C,hC,rows⟩ := strip2G_standingIncomingBounds hn hΛ
  obtain ⟨UT,hUT,eT,heT,_,seam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U UT,lt_min hU hUT,(min_le_left _ _).trans hU1,
    min e eT,lt_min he heT,(min_le_left _ _).trans he1,C,hC,?_⟩
  intro uIn hu V0 hV0 Ω r φ hBG eps heps t c v a X hX XL η OD RD FD hMix d hMax hTrace
    Q R l hR hSeg hEqual
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U UT)).trans hu.1,hu.2⟩
  have hepsU : eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (min_le_min (min_le_left e eT) le_rfl)⟩
  have hIn : uIn < t := ((bn01_between_iff hu.2
    (by linarith only [huU.1,hU1]) heps.1).mpr
    (heps.2.trans_le (min_le_right _ _))).1
  have huT : |uIn| ≤ UT := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  have htV : t ≤ v :=
    (seam uIn hu.2 huT eps heps.1
      (heps.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))) hIn).1.le
  obtain ⟨hCovered,hIncoming⟩ := rows uIn huU V0 hV0 Ω r φ hBG eps hepsU
    X hX XL hMix d hMax hTrace
  let γ := Model2.renormLapse d.domain d.lapse d.radius
  have hPhysical : MapsTo (fun u : ℝ => (u,v)) (Icc uIn t) d.domain :=
    fun _ hu' => hCovered ⟨hu'.1,hu'.2,hu'.2.trans htV,le_rfl⟩
  have hTransfer := bnasm_incoming_radius_trace hIn
    (d.solution.2.2.2.1.differentiableOn (by norm_num)) hR hPhysical hSeg hEqual
  intro u hu'
  rw [(hTransfer u hu').1,(hTransfer u hu').2]
  have h := hIncoming (fun _ => γ (t,v)) rfl u hu'
  exact ⟨h.2.1,h.2.2.1⟩

/-- The uniform integral strip width supplies the power used to
transport the radius from the incoming edge to zero. -/
theorem bnasm_integral_strip_width_power {n : ℕ} (hn : 4 ≤ n)
    {q K T l : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hWidth : |l| ≤ K*T^((q+2)/(2*(n : ℝ)))) :
    |l|^(2*(n : ℝ)-1+1) ≤ K^(2*(n : ℝ))*T^(q+2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [sub_add_cancel]
  calc
    _ ≤ (K*T^((q+2)/(2*(n : ℝ))))^(2*(n : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg l) hWidth (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK (Real.rpow_nonneg hT _), ← Real.rpow_mul hT]
      congr 2
      field_simp


end CriticalCollapse.BnChainA
