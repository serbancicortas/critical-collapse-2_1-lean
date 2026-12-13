module

public import CriticalCollapse.Proofs.BnChainA.PrescribedConeUniqueness
public import CriticalCollapse.Proofs.Bnc181.CentreRect
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedInterior

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom LocRi191

/-- Two realizations of the frozen paper data agree up to the fixed seam. -/
theorem exteriorPaper_prescribedAgreement {Λ a t v : ℝ} {ψ : ℝ → ℝ}
    (hΛ : Λ < 0) (hat : a < t) (htv : t < v)
    {O R F O' R' F' : ℝ × ℝ → ℝ} :
    let Q := kM a t v
    IsDoubleNullSolution 3 Λ Q O R F → IsDoubleNullSolution 3 Λ Q O' R' F' →
    HasCenterData Q ψ O R F → HasCenterData Q ψ O' R' F' →
    (∀ p ∈ Q, 0 < partialV Q R p) →
    (∀ z ∈ Icc t v, R' (t,z) = R (t,z) ∧ F' (t,z) = F (t,z)) →
    EqOn O O' Q ∧ EqOn R R' Q ∧ EqOn F F' Q := by
  intro Q sol sol' h h' hv htr
  apply BnChainA.bnasm_covered_cone_uniqueness hΛ hat htv sol sol'
  · exact fun p hp off => lt_of_le_of_ne (h.1 p hp).1 (Ne.symm fun e => off ((h.1 p hp).2.mp e))
  · exact fun p hp off => lt_of_le_of_ne (h'.1 p hp).1 (Ne.symm fun e => off ((h'.1 p hp).2.mp e))
  · exact fun p hp => ⟨(h.1 p hp.1).2.mpr hp.2,(h.2 p hp.1 hp.2).1,
      (h.2 p hp.1 hp.2).2.2.2.2.1,(h.2 p hp.1 hp.2).2.1⟩
  · exact fun p hp => ⟨(h'.1 p hp.1).2.mpr hp.2,(h'.2 p hp.1 hp.2).1,
      (h'.2 p hp.1 hp.2).2.2.2.2.1,(h'.2 p hp.1 hp.2).2.1⟩
  · exact fun z hz => hv _ ⟨hat.le,le_rfl,hz⟩
  · exact htr

/-- Agreement of the full exterior and second-strip restrictions, including
the zero ray. Only the values on their common characteristic edges enter. -/
theorem exteriorStrip_prescribedAgreement {Λ a t W : ℝ} (hat : a < t) (hW : W < 0)
    {P S : Set (ℝ × ℝ)} {O R F O' R' F' : ℝ × ℝ → ℝ}
    (hP : IsDoubleNullSolution 3 Λ P O R F) (hS : IsDoubleNullSolution 3 Λ S O' R' F')
    (hPS : S ⊆ P) (hShape : S = Icc a t ×ˢ Icc W 0)
    (hr : ∀ p ∈ S, 0 < R p ∧ 0 < R' p)
    (htop : ∀ z ∈ Icc W 0, O (t,z) = O' (t,z) ∧ R (t,z) = R' (t,z) ∧ F (t,z) = F' (t,z))
    (hleft : ∀ u ∈ Icc a t, O (u,W) = O' (u,W) ∧ R (u,W) = R' (u,W) ∧ F (u,W) = F' (u,W)) :
    ∀ p ∈ S, O p = O' p ∧ R p = R' p ∧ F p = F' p := by
  have hU : UniqueDiffOn ℝ S := hShape ▸ (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc hW)
  have hRect : uIcc t a ×ˢ uIcc W 0 = S := by rw [uIcc_of_ge hat.le,uIcc_of_le hW.le,hShape]
  have h := Bnc181.bnc04_rectangle_eq hat.ne' hW.ne (Model2.isDoubleNullSolution_mono hP hPS hU)
    hS hRect.le (fun p hp => (hr p (hRect.le hp)).1) (fun p hp => (hr p (hRect.le hp)).2)
    (by rwa [uIcc_of_le hW.le]) (by rwa [uIcc_of_ge hat.le])
  rwa [hRect] at h

/-- The radial Bondi bound controls the scalar all the way to the end of the
incoming slice from its value at zero and the range of its radius. -/
theorem exteriorIncoming_value_from_radius {D : Set (ℝ × ℝ)} {R F : ℝ × ℝ → ℝ}
    {a W M B : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hR : DifferentiableOn ℝ R D) (hF : DifferentiableOn ℝ F D)
    (hSlice : MapsTo (fun z => (a,z)) (Icc 0 W) D)
    (hRows : ∀ z ∈ Icc 0 W, 0 ≤ R (a,z) ∧ R (a,z) ≤ B ∧
      0 < partialV D R (a,z) ∧ |bondiDr1 D R F (a,z)| ≤ M) :
    ∀ z ∈ Icc 0 W, |F (a,z)| ≤ |F (a,0)| + M*B := by
  have dR (z : ℝ) (hz : z ∈ Icc 0 W) :=
    (GammaCe.trace_hasDerivWithinAt hSlice (hR _ (hSlice hz))).const_mul M
  have dF (z : ℝ) (hz : z ∈ Icc 0 W) :=
    GammaCe.trace_hasDerivWithinAt hSlice (hF _ (hSlice hz))
  have dabs (z : ℝ) (hz : z ∈ Icc 0 W) :
      |partialV D F (a,z)| ≤ M * partialV D R (a,z) := by
    obtain ⟨_,_,hp,hd⟩ := hRows z hz
    simpa only [bondiDr1,abs_div,abs_of_pos hp,div_le_iff₀ hp] using hd
  have plus := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) W)
    (fun z hz => ((dR z hz).add (dF z hz)).continuousWithinAt)
    (fun z hz => ((dR z (interior_subset hz)).add (dF z (interior_subset hz))).mono interior_subset)
    (fun z hz => by linarith only [(abs_le.mp (dabs z (interior_subset hz))).1])
  have minus := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) W)
    (fun z hz => ((dR z hz).sub (dF z hz)).continuousWithinAt)
    (fun z hz => ((dR z (interior_subset hz)).sub (dF z (interior_subset hz))).mono interior_subset)
    (fun z hz => by linarith only [(abs_le.mp (dabs z (interior_subset hz))).2])
  intro z hz
  have h0 : (0:ℝ) ∈ Icc 0 W := ⟨le_rfl,hW⟩
  have hp := plus h0 hz hz.1
  have hm := minus h0 hz hz.1
  change M*R (a,0)+F (a,0) ≤ M*R (a,z)+F (a,z) at hp
  change M*R (a,0)-F (a,0) ≤ M*R (a,z)-F (a,z) at hm
  have hl := mul_nonneg hM (hRows 0 h0).1
  have hu := mul_le_mul_of_nonneg_left (hRows z hz).2.1 hM
  exact abs_le.mpr ⟨by linarith only [hp,hl,hu,neg_abs_le (F (a,0))],
    by linarith only [hm,hl,hu,le_abs_self (F (a,0))]⟩

end CriticalCollapse.Cond
