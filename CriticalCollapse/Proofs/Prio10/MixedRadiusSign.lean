module

public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.LocRi191.Radius

@[expose] public section
namespace CriticalCollapse.Prio10
open Set DoubleNull Geom LocRi191 MeasureTheory

/-- STRIP2-CLOSE §2.10, radius sign on the covered backward past.
The normalized centre has incoming radius derivative `-1/2`. The
radius wave equation propagates this upper bound along each covered
outgoing segment, including the first-strip seam. -/
theorem bd_mixed_past_radiusU_le_neg_half {k : ℕ} {Λ uIn t X : ℝ}
    {a : ℝ → ℝ} {Od rd fd : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hu : uIn < t) (hX : t < X)
    (d : BackwardDevelopment k Λ (kM uIn t X) (dataM uIn t X) centerLine a Od rd fd) :
    ∀ p ∈ d.domain, partialU d.domain d.radius p ≤ -(1/2) := by
  have hCl : d.domain ⊆ closure (interior d.domain) := by
    obtain ⟨O,hO,hDomain⟩ := d.relativeOpen
    rw [hDomain]
    exact fun _ hp => GT03.mem_closure_interior_of_convex_inter_open
      (Cext206.bn17_convex uIn t X) (Cext206.bn17_interior_nonempty hu hX) hO hp
  have hCentre (s : ℝ) (hs : s ∈ Icc uIn t) : (s,s) ∈ d.domain :=
    d.contains (Or.inl ⟨rfl,hs.1,hs.2⟩)
  have hTwo := gtContU_solution_two d.solution
  intro p hp
  obtain ⟨hLo,hHi,hUV,hVX⟩ := d.sub hp
  have hSeg (v : ℝ) (hv : v ∈ uIcc p.1 p.2) : (p.1,v) ∈ d.domain := by
    rw [uIcc_of_le hUV] at hv
    exact d.past.2 _ hp _ ⟨hLo,hHi,hv.1,hv.2.trans hVX⟩ ⟨le_rfl,hv.2⟩
  have hD := hCentre p.1 ⟨hLo,hHi⟩
  have hDiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ d.domain} p.1 :=
    (uniqueDiffOn_Icc hu p.1 ⟨hLo,hHi⟩).mono hCentre
  have hIn := CentreExt.partialU_eq_neg_half_of_centre
    (hTwo.2.2.2.1.differentiableOn (by norm_num) _ hD)
    (fun s hs => (d.centre (s,s) ⟨hs,rfl⟩).1) hD hDiag
    (d.centre _ ⟨hD,rfl⟩).2.1
  have hEq := improveA3_partialU_identity hTwo hSeg (fun v hv => hCl (hSeg v hv)) (by linarith only [hIn])
  have hIntegral : 0 ≤ ∫ v in p.1..p.2, d.lapse (p.1,v) * d.radius (p.1,v) := by
    apply intervalIntegral.integral_nonneg hUV
    intro v hv
    have hPt := hSeg v (by rwa [uIcc_of_le hUV])
    refine mul_nonneg (hTwo.2.2.2.2.2.1 _ hPt).le ?_
    by_cases hC : (p.1,v) ∈ centerLine
    · rw [(d.centre _ ⟨hPt,hC⟩).1]
    · exact (d.positive _ hPt hC).le
  have hRhs := mul_nonpos_of_nonpos_of_nonneg (show Λ/2 ≤ 0 by linarith) hIntegral
  linarith only [hEq,hRhs]

/-- STRIP2-CLOSE §2.10, radius on an incoming row. The left edge of a
covered rectangle controls the radius throughout the rectangle, since
the centre gauge propagates a negative incoming radius derivative. -/
theorem bd_mixed_radius_le_left {k : ℕ} {Λ uIn t X : ℝ}
    {a : ℝ → ℝ} {Od rd fd : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hu : uIn < t) (hX : t < X)
    (d : BackwardDevelopment k Λ (kM uIn t X) (dataM uIn t X) centerLine a Od rd fd)
    {p : ℝ × ℝ} (hp : p ∈ d.domain) (hLeft : (uIn,p.2) ∈ d.domain) :
    d.radius p ≤ d.radius (uIn,p.2) := by
  obtain ⟨hLo,hHi,hUV,hVX⟩ := d.sub hp
  have hRow (u : ℝ) (hu : u ∈ Icc uIn p.1) : (u,p.2) ∈ d.domain :=
    d.past.2 _ hLeft _ ⟨hu.1,hu.2.trans hHi,hu.2.trans hUV,hVX⟩ ⟨hu.1,le_rfl⟩
  have hSol := gtContU_solution_two d.solution
  have hFTC := Energy2.integral_partialU_segment hSol.2.1
    (hSol.2.2.2.1.of_le (by norm_num)) (a := uIn) (b := p.1) (V := p.2)
    (by simpa only [uIcc_of_le hLo] using hRow)
  have hI : 0 ≤ ∫ u in uIn..p.1, -partialU d.domain d.radius (u,p.2) :=
    intervalIntegral.integral_nonneg hLo fun u hu' => by
      have h := bd_mixed_past_radiusU_le_neg_half hΛ hu hX d _ (hRow u hu')
      linarith only [h]
  rw [intervalIntegral.integral_neg,hFTC] at hI
  linarith only [hI]

end CriticalCollapse.Prio10
