module

public import CriticalCollapse.Proofs.RrChainC.StripRadiusImprovement
public import CriticalCollapse.Proofs.RrChainC.StripA4Past
public import CriticalCollapse.Proofs.RrChainC.StripBootstrapCutoff
public import CriticalCollapse.Proofs.RrChainC.StripBootstrapFunctionals
public import CriticalCollapse.Proofs.RrChainC.StripTestSetEdges

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294 MeasureTheory DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10): the radius wave
equation preserves a positive outgoing radius derivative when followed
backward from the outgoing data. This uses every available incoming
segment, including degenerate segments, before a bootstrap is imposed. -/
theorem strip2B_outgoingSlopePositive {k : ℕ} {Λ uIn uEnd VEnd : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hsol : IsDoubleNullSolution k Λ D Ω r φ)
    (hD : D ⊆ strip2 uIn uEnd VEnd)
    (hpast : ∀ p ∈ D, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ D)
    (hr : ∀ p ∈ D, 0 ≤ r p)
    (hOut : ∀ v ∈ Icc VEnd 0, 0 < partialV D r (uEnd,v)) :
    ∀ p ∈ D, 0 < partialV D r p := by
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1
    exact_mod_cast (by omega : 2 ≤ k+1))
  intro p hp
  have hs := hD hp
  have hmap : MapsTo (fun t => (t,p.2)) (Icc p.1 uEnd) D :=
    fun t ht => hpast p hp (show (t,p.2) ∈ Icc p.1 uEnd ×ˢ Icc VEnd p.2 from
      ⟨ht,hs.2.2.1,le_rfl⟩)
  have hd (t : ℝ) (ht : t ∈ Icc p.1 uEnd) :
      HasDerivWithinAt (fun s => partialV D r (s,p.2))
        (partialU D (partialV D r) (t,p.2)) (Icc p.1 uEnd) t := by
    have hline : HasDerivWithinAt (fun s : ℝ => (s,p.2)) (1,0) (Icc p.1 uEnd) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ p.2)
    exact (differentiableWithinAt_partialV hr2 hsol.2.1 (hmap ht)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t hline hmap
  have hanti : AntitoneOn (fun t => partialV D r (t,p.2)) (Icc p.1 uEnd) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have hm := hmap (interior_subset ht)
    have hw := (hsol.2.2.2.2.2.2 (t,p.2) hm).2.1
    have hΩ := (hsol.2.2.2.2.2.1 (t,p.2) hm).le
    have hsign := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hΛ hΩ) (hr _ hm)
    linarith
  exact (hOut p.2 hs.2.2).trans_le
    (hanti (left_mem_Icc.mpr hs.2.1) (right_mem_Icc.mpr hs.2.1) hs.2.1)

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.7–2.10, incoming BS1):
the improved incoming gamma datum and the incoming zeroth-order radius
comparison yield the incoming radius-log bound by the exact A4 transport.
For any positive common bootstrap constant, shrinking the cone cutoff
establishes all four initial inequalities. Only the scalar energies vanish
on this edge. -/
theorem strip2B_incomingFunctionals {Λ a rho z A C0 M : ℝ}
    (hΛ : Λ ≤ 0) (ha : 0 ≤ a) (hrho : 0 < rho) (hzrho : z < rho)
    (hra : rho ≤ a+1) (hA : 0 ≤ A) (hC0 : 0 ≤ C0) (hM : 0 < M) :
    ∃ U0 > 0, U0 ≤ 1 ∧
    ∀ {D : Set (ℝ × ℝ)} {uIn uEnd VEnd b d1 d2 : ℝ}
      {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ},
      -U0 ≤ uIn → uEnd < 0 → VEnd ≤ 0 → 0 ≤ b →
      IsDoubleNullSolution 2 Λ D Ω r φ →
      D ⊆ strip2 uIn uEnd VEnd →
      (∀ p ∈ D, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ D) →
      (∀ p ∈ D, 0 < partialV D r p) →
      0 < gEnd VEnd → 0 < rVEnd VEnd →
      partialV D r (uEnd,VEnd) = rVEnd VEnd →
      (∀ s, (s,VEnd) ∈ D →
        stripGammaA Λ b uEnd gEnd (s,VEnd) ≤ A*|s|^(-2 : ℝ) ∧
        |r (s,VEnd)-|s|/2| ≤ A*|s|^(a+2) ∧
        |Real.log ((Ω (s,VEnd)/partialV D r (s,VEnd)) /
          stripGammaA Λ b uEnd gEnd (s,VEnd))| ≤ C0*|s|^rho) →
      ∀ s, (s,VEnd) ∈ D →
        ∀ i, stripBootstrapFunctionals D uEnd VEnd Λ a b d1 d2 z M Ω r φ gEnd rVEnd i
          (s,VEnd) ≤ 1 := by
  obtain ⟨R,hR,HA4⟩ := strip2B_A4PastImprovement (rho := rho) (z := rho)
    hΛ ha hrho le_rfl hra hA hC0 (by norm_num : (0 : ℝ) < 1)
  let C4 := (|Λ|/2)*(2*A^2/(a+1)+A*C0/rho)+1
  let C := max C0 C4
  obtain ⟨U1,hU1,hU11,Hhalf⟩ := strip2B_uniformRemainders (fun _ : Unit => C0)
    (fun _ => rho) (fun _ => hrho) (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨U2,hU2,_,Hsmall⟩ := strip2B_uniformRemainders (fun _ : Unit => C)
    (fun _ => rho-z) (fun _ => sub_pos.mpr hzrho) hM
  let U0 := min U1 U2
  refine ⟨U0,lt_min hU1 hU2,(min_le_left _ _).trans hU11,?_⟩
  intro D uIn uEnd VEnd b d1 d2 Ω r φ gEnd rVEnd huIn hEnd hV hb
    hsol hD hpast hrV hG hRend hOut hin s hs
  have hU (t : ℝ) (ht : (t,VEnd) ∈ D) : |t| ∈ Icc 0 U0 := by
    refine ⟨abs_nonneg _,?_⟩
    have ht' := hD ht
    rw [abs_of_neg (ht'.2.1.trans_lt hEnd)]
    linarith only [huIn,ht'.1]
  have hbase (t : ℝ) (ht : (t,VEnd) ∈ D) (B : ℝ) (hB : B ≤ C) :
      B*|t|^rho ≤ M*|t|^z := by
    have ht0 := abs_pos.mpr ((hD ht).2.1.trans_lt hEnd).ne
    have hpow := Hsmall |t| ⟨(hU t ht).1,(hU t ht).2.trans (min_le_right _ _)⟩ ()
    calc
      _ ≤ C*|t|^rho := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (C*|t|^(rho-z))*|t|^z := by
        rw [mul_assoc,← Real.rpow_add ht0,sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hs' := hD hs
  have hseg : ∀ t ∈ Icc s uEnd, (t,VEnd) ∈ D :=
    fun t ht => hpast (s,VEnd) hs ⟨ht,le_rfl,le_rfl⟩
  have hs1 : -1 ≤ s := by
    have h := (hU s hs).2.trans ((min_le_left U1 U2).trans hU11)
    rw [abs_of_neg (hs'.2.1.trans_lt hEnd)] at h
    linarith
  have hA4 := HA4 hsol hb hs1 hs'.2.1 hEnd hseg (fun t ht => hrV _ (hseg t ht))
    hG hRend hOut (fun t ht => by
      obtain ⟨hg,hr,he⟩ := hin t (hseg t ht)
      have hhalf := Hhalf |t| ⟨(hU t (hseg t ht)).1,
        (hU t (hseg t ht)).2.trans (min_le_left _ _)⟩ ()
      exact ⟨he.trans hhalf,hg,hr,he.trans (le_add_of_nonneg_right (by positivity))⟩)
  have hZero := strip2B_testSetEnergyEdges (a := a) (φ := φ) hEnd
    (Subset.rfl : D ⊆ D) hD hpast (s,VEnd) hs (Or.inr rfl)
  apply (strip2B_functionals_iff (t := 1) hM (hs'.2.1.trans_lt hEnd)).mpr
  simp only [one_mul]
  exact ⟨hZero.1.le.trans (by positivity),hZero.2.le.trans (by positivity),
    (hin s hs).2.2.trans (hbase s hs C0 (le_max_left _ _)),
    hA4.trans (hbase s hs C4 (le_max_right _ _))⟩

end CriticalCollapse.RrChainC
