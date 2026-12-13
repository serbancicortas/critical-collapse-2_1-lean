module

public import CriticalCollapse.Proofs.RiiOwnerA.CurvilinearContinuity
public import CriticalCollapse.Proofs.Rrx294.StripPointwise
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10): in the affine
part of the global chart, a mixed backward-past set contains
the full characteristic rectangle down to the strip seam for each
point of its intersection with the strip. -/
theorem strip2B_backwardPastRectangle {G : Set (ℝ × ℝ)}
    {uIn uEnd VEnd X2 kappa : ℝ} (hseam : uEnd ≤ VEnd+kappa)
    (hG : Geom.IsBPast (Geom.kM uIn uEnd X2) G) :
    let S := {p ∈ strip2 uIn uEnd VEnd | (p.1,p.2+kappa) ∈ G}
    ∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S := by
  intro S p hp q hq
  obtain ⟨hpStrip,hpG⟩ := hp
  obtain ⟨hqU,hqV⟩ := hq
  have hqp : (q.1,q.2+kappa) ∈ Geom.kM uIn uEnd X2 := by
    refine ⟨hpStrip.1.trans hqU.1,hqU.2,?_,?_⟩
    · exact hqU.2.trans (hseam.trans (add_le_add hqV.1 (le_refl kappa)))
    · exact (add_le_add hqV.2 (le_refl kappa)).trans (hG.1 hpG).2.2.2
  exact ⟨⟨hpStrip.1.trans hqU.1,hqU.2,hqV.1,hqV.2.trans hpStrip.2.2.2⟩,
    hG.2 (p.1,p.2+kappa) hpG (q.1,q.2+kappa) hqp ⟨hqU.1,add_le_add hqV.2 (le_refl kappa)⟩⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10, BS2): the normalized
A1 and A2 energies are continuous on a domain containing each point's
backward characteristic rectangle. The same statement covers the
data edges where an integration interval collapses. -/
theorem strip2B_energyFunctionalsContinuous {S : Set (ℝ × ℝ)}
    {uIn uEnd VEnd a d1 d2 : ℝ} (huEnd : uEnd < 0)
    (hS : S ⊆ strip2 uIn uEnd VEnd)
    (hpast : ∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun p =>
      ((∫ t in VEnd..p.2, g (p.1,t)^2) +
        (∫ s in p.1..uEnd, ∫ t in VEnd..p.2, |s|⁻¹ * g (s,t)^2)) / |p.1|^d1) S ∧
    ContinuousOn (fun p => (∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) / |p.1|^d2) S := by
  have hneg (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < 0 :=
    (hS hp).2.1.trans_lt huEnd
  have hpow (q : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^q) S :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (abs_pos.mpr (hneg p hp).ne).ne')
  have hpownz (q : ℝ) (p : ℝ × ℝ) (hp : p ∈ S) : |p.1|^q ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr (hneg p hp).ne) _).ne'
  have hint {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H S) :=
    RiiOwnerA.curvilinear_integrals_continuous
      (γ := fun _ => VEnd) (χ := fun _ => uEnd)
      continuous_const continuous_const
      (fun _ hp => (hS hp).2.1) (fun _ hp _ _ => (hS hp).2.2.1)
      (fun p hp t ht W hW => hpast p hp (show (t,W) ∈ Icc p.1 uEnd ×ˢ Icc VEnd p.2 from ⟨ht,hW⟩))
      hH
  have hg0 := (hint (hg.pow 2)).1
  have hg1 := (hint ((hpow (-1)).mul (hg.pow 2))).2.2
  have hf1 := (hint ((hpow a).mul (hf.pow 2))).2.1
  change ContinuousOn (fun p => ∫ t in VEnd..p.2, g (p.1,t)^2) S at hg0
  change ContinuousOn (fun p => ∫ s in p.1..uEnd, ∫ t in VEnd..p.2,
    |s|^(-1 : ℝ)*g (s,t)^2) S at hg1
  change ContinuousOn (fun p => ∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) S at hf1
  simp only [Real.rpow_neg_one] at hg1
  exact ⟨(hg0.add hg1).div (hpow d1) (hpownz d1),hf1.div (hpow d2) (hpownz d2)⟩

end CriticalCollapse.RrChainC
