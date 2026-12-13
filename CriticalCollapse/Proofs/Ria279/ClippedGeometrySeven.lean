module

public import CriticalCollapse.Proofs.Ria279.Kernels

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt Ri211

/--; graph R63B-3-SRC-CLIPPED:
the literal clipped domain Delta(u,v), with seam u_epsilon.
Its incoming coordinate is bounded by min(v',u_epsilon). -/
def clippedDelta7 (u v seam : ℝ) : Set (ℝ × ℝ) :=
  {p | u ≤ p.1 ∧ p.1 ≤ min p.2 seam ∧ p.2 ≤ v}

/--; graph R63B-3-SRC-CLIPPED:
the source energy has the full outgoing flux and the truncated incoming
flux. Derivatives are within the original solution domain D. -/
noncomputable def clippedEnergy7 (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (u v seam : ℝ) : ℝ :=
  (∫ t in u..v, (partialV D f (u,t))^2)+
    ∫ s in u..min v seam, (partialU D f (s,v))^2

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L129,L157):
Delta is exactly the source triangle cut by the incoming seam. -/
theorem r63b3srcClipped_domain7 (u v seam : ℝ) :
    clippedDelta7 u v seam = centreTriangle u v ∩ {p | p.1 ≤ seam} := by
  ext p
  simp only [clippedDelta7,centreTriangle,mem_ofPred_eq,mem_inter_iff,le_min_iff]
  tauto

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
every outgoing source segment used in Delta is contained in Delta. -/
theorem r63b3srcClipped_outgoing7 {u v seam s t z : ℝ}
    (hp : (s,t) ∈ clippedDelta7 u v seam) (hz : z ∈ Icc s v) :
    (s,z) ∈ clippedDelta7 u v seam :=
  ⟨hp.1,le_min hz.1 (le_min_iff.mp hp.2.1).2,hz.2⟩

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
every truncated incoming source segment is contained in Delta. -/
theorem r63b3srcClipped_incoming7 {u v seam t s : ℝ}
    (ht : t ∈ Icc u v) (hs : s ∈ Icc u (min t seam)) :
    (s,t) ∈ clippedDelta7 u v seam := ⟨hs.1,hs.2,ht.2⟩

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L129,L157):
the truncated incoming integration interval is nonnegative in orientation
and lies inside the full source interval; no flux outside Delta is used. -/
theorem r63b3srcClipped_interval7 {u v seam t : ℝ}
    (hseam : u ≤ seam) (ht : t ∈ Icc u v) :
    u ≤ min t seam ∧ min t seam ≤ t ∧ Icc u (min t seam) ⊆ Icc u t := by
  refine ⟨le_min ht.1 hseam,min_le_left _ _,?_⟩
  intro s hs
  exact ⟨hs.1,hs.2.trans (min_le_left _ _)⟩

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L129):
below the seam Delta coincides with the uncut triangle. -/
theorem r63b3srcClipped_belowSeam7 {u v seam : ℝ} (hv : v ≤ seam) :
    clippedDelta7 u v seam = centreTriangle u v := by
  rw [r63b3srcClipped_domain7]
  apply inter_eq_left.mpr
  intro p hp
  exact hp.2.1.trans (hp.2.2.trans hv)

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L153–157):
the literal clipped energy is nonnegative on the source parameter range. -/
theorem r63b3srcClipped_energy_nonneg7 {u v seam : ℝ}
    (huv : u ≤ v) (hseam : u ≤ seam) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ clippedEnergy7 D f u v seam := by
  apply add_nonneg
  · exact intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
  · exact intervalIntegral.integral_nonneg (le_min huv hseam) (fun _ _ => sq_nonneg _)

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
a discarded extension of a nonnegative incoming majorant is bounded by
its full source segment integral, without extending a scalar flux. -/
theorem r63b3srcClipped_majorant_extension7 {u t seam : ℝ}
    (hut : u ≤ t) (hseam : u ≤ seam) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume u t) (hw0 : ∀ x ∈ Icc u t, 0 ≤ w x) :
    (∫ s in u..min t seam, w s) ≤ ∫ s in u..t, w s := by
  apply intervalIntegral.integral_mono_interval le_rfl (le_min hut hseam) (min_le_left _ _)
    _ hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hw0 x ⟨hx.1.le,hx.2⟩

end CriticalCollapse.Ria279
