module

public import CriticalCollapse.Proofs.LocRi191.Stepping
public import CriticalCollapse.Proofs.Model2.Restrict
public import Mathlib.Topology.MetricSpace.Thickening
public import CriticalCollapse.Proofs.Bnc181.CentreRect

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Metric

/--: a stepped classical solution on R_s,
with the prescribed left/bottom traces and radius at least r0/2. This is
the source-defined solution class used to define the stepping supremum. -/
structure RectangleStep (k : ℕ) (Λ u₁ s v₁ v₂ r₀ : ℝ)
    (Ωd rd φd : ℝ × ℝ → ℝ) where
  lapse : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  solution : IsDoubleNullSolution k Λ (Icc u₁ s ×ˢ Icc v₁ v₂) lapse radius scalar
  radiusLower : ∀ p ∈ Icc u₁ s ×ˢ Icc v₁ v₂, r₀/2 ≤ radius p
  left : ∀ v ∈ Icc v₁ v₂, lapse (u₁,v) = Ωd (u₁,v) ∧
    radius (u₁,v) = rd (u₁,v) ∧ scalar (u₁,v) = φd (u₁,v)
  bottom : ∀ u ∈ Icc u₁ s, lapse (u,v₁) = Ωd (u,v₁) ∧
    radius (u,v₁) = rd (u,v₁) ∧ scalar (u,v₁) = φd (u,v₁)

/--: the admissible stepping times in the fixed
rectangle. The strict left inequality excludes the degenerate strip, on
which the frozen two-dimensional unique-derivative carrier is unavailable. -/
def rectangleStepTimes (k : ℕ) (Λ u₁ u₂ v₁ v₂ r₀ : ℝ)
    (Ωd rd φd : ℝ × ℝ → ℝ) : Set ℝ :=
  {s | u₁ < s ∧ s ≤ u₂ ∧ Nonempty (RectangleStep k Λ u₁ s v₁ v₂ r₀ Ωd rd φd)}

/-- Graph node GT-23#stepping-bootstrap:
relative openness and compactness of the left data edge give a nontrivial
initial strip already contained in the development. -/
theorem gt23_initial_strip {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < u₂) (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) :
    ∃ s ∈ Ioc u₁ u₂, Icc u₁ s ×ˢ Icc v₁ v₂ ⊆ D := by
  obtain ⟨O,hO,hDO⟩ := hdev.2.2.1
  have hLO : {u₁} ×ˢ Icc v₁ v₂ ⊆ O := fun p hp => (hDO ▸ hL hp).1
  obtain ⟨ε,hε,hthick⟩ := (isCompact_singleton.prod isCompact_Icc).exists_cthickening_subset_open hO hLO
  let η := min ((u₂-u₁)/2) (ε/2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηU : η ≤ (u₂-u₁)/2 := min_le_left _ _
  have hηε : η ≤ ε/2 := min_le_right _ _
  refine ⟨u₁+η,⟨by linarith,by linarith⟩,?_⟩
  intro p hp
  rw [hDO]
  have hpT : p ∈ domainOfDependence rIn := hRT
    ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  refine ⟨hthick ?_,hpT⟩
  have hc : (u₁,p.2) ∈ {u₁} ×ˢ Icc v₁ v₂ := ⟨rfl,hp.2⟩
  apply mem_cthickening_of_dist_le p (u₁,p.2) ε ({u₁} ×ˢ Icc v₁ v₂) hc
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_self,abs_zero,
    abs_of_nonneg (sub_nonneg.mpr hp.1.1),max_eq_left (sub_nonneg.mpr hp.1.1)]
  linarith [hp.1.2]

/-- Graph node GT-23#stepping-bootstrap:
the source stepping set is nonempty, with the exact positive radius infimum.
No existence assumption for a stepped solution is introduced. -/
theorem gt23_stepTimes_nonempty {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    (rectangleStepTimes k Λ u₁ u₂ v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ).Nonempty := by
  obtain ⟨s,hs,hstrip⟩ := gt23_initial_strip hdev hu hRT hL
  have hQ : UniqueDiffOn ℝ (Icc u₁ s ×ˢ Icc v₁ v₂) :=
    (uniqueDiffOn_Icc hs.1).prod (uniqueDiffOn_Icc hv)
  have hb : BddBelow (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) := by
    refine ⟨0,?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact (hdev.2.2.2.2.2.2.1 p hp.2).1
  refine ⟨s,hs.1,hs.2,⟨{
    lapse := Ω, radius := r, scalar := φ,
    solution := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hstrip hQ,
    radiusLower := ?_, left := fun _ _ => ⟨rfl,rfl,rfl⟩,
    bottom := fun _ _ => ⟨rfl,rfl,rfl⟩ }⟩⟩
  intro p hp
  have hi := csInf_le hb (show r p ∈ r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D) from
    ⟨p,⟨⟨⟨hp.1.1,hp.1.2.trans hs.2⟩,hp.2⟩,hstrip hp⟩,rfl⟩)
  linarith

/-- Graph node GT-23#stepping-bootstrap:
a stepped solution agrees with the original development on their overlap.
This supplies the actual field agreement needed by the source gluing step,
using compact subrectangles and GT-17, without assuming it as an input. -/
theorem gt23_step_overlap {k : ℕ} {Λ rIn u₁ u₂ s v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hs : s ≤ u₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)))
    (X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ) :
    EqOn Ω X.lapse (D ∩ (Icc u₁ s ×ˢ Icc v₁ v₂)) ∧
      EqOn r X.radius (D ∩ (Icc u₁ s ×ˢ Icc v₁ v₂)) ∧
      EqOn φ X.scalar (D ∩ (Icc u₁ s ×ˢ Icc v₁ v₂)) := by
  have hb : BddBelow (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) := by
    refine ⟨0,?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact (hdev.2.2.2.2.2.2.1 p hp.2).1
  have heq : ∀ p ∈ D ∩ (Icc u₁ s ×ˢ Icc v₁ v₂),
      Ω p = X.lapse p ∧ r p = X.radius p ∧ φ p = X.scalar p := by
    intro p hp
    by_cases hu : u₁ = p.1
    · have hh := X.left p.2 hp.2.2
      have hh' : Ω (u₁,p.2) = X.lapse (u₁,p.2) ∧ r (u₁,p.2) = X.radius (u₁,p.2) ∧
          φ (u₁,p.2) = X.scalar (u₁,p.2) := ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩
      simpa only [hu,Prod.mk.eta] using hh' 
    by_cases hv : v₁ = p.2
    · have hh := X.bottom p.1 hp.2.1
      have hh' : Ω (p.1,v₁) = X.lapse (p.1,v₁) ∧ r (p.1,v₁) = X.radius (p.1,v₁) ∧
          φ (p.1,v₁) = X.scalar (p.1,v₁) := ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩
      simpa only [hv,Prod.mk.eta] using hh' 
    have hu' : u₁ < p.1 := lt_of_le_of_ne hp.2.1.1 hu
    have hv' : v₁ < p.2 := lt_of_le_of_ne hp.2.2.1 hv
    let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
    have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu').prod (uniqueDiffOn_Icc hv')
    have hQS : Q ⊆ Icc u₁ s ×ˢ Icc v₁ v₂ := fun q hq =>
      ⟨⟨hq.1.1,hq.1.2.trans hp.2.1.2⟩,hq.2.1,hq.2.2.trans hp.2.2.2⟩
    have hQR : Q ⊆ Icc u₁ u₂ ×ˢ Icc v₁ v₂ := fun q hq =>
      ⟨⟨hq.1.1,hq.1.2.trans (hp.2.1.2.trans hs)⟩,hq.2.1,hq.2.2.trans hp.2.2.2⟩
    have hQD : Q ⊆ D := fun q hq =>
      hdev.2.2.2.1 p hp.1 q (hRT (hQR hq)) hq.1.2 hq.2.2
    have hd := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
    have hx := Model2.isDoubleNullSolution_mono X.solution hQS hQ
    have hdpos : ∀ q ∈ Q, 0 < r q := by
      intro q hq
      have hh := csInf_le hb (show r q ∈ r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D) from
        ⟨q,⟨hQR hq,hQD hq⟩,rfl⟩)
      linarith
    have hxpos : ∀ q ∈ Q, 0 < X.radius q := fun q hq =>
      lt_of_lt_of_le (by linarith : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))/2)
        (X.radiusLower q (hQS hq))
    have hh := Bnc181.bnc04_rectangle_eq hu hv hd hx
      (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using (Subset.rfl : Q ⊆ Q))
      (fun q hq => hdpos q (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using hq))
      (fun q hq => hxpos q (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using hq))
      (fun v hvI => by
        have hvI' : v ∈ Icc v₁ v₂ := by
          rw [uIcc_of_le hv'.le] at hvI
          exact ⟨hvI.1,hvI.2.trans hp.2.2.2⟩
        have hh := X.left v hvI'
        exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩)
      (fun u huI => by
        have huI' : u ∈ Icc u₁ s := by
          rw [uIcc_of_le hu'.le] at huI
          exact ⟨huI.1,huI.2.trans hp.2.1.2⟩
        have hh := X.bottom u huI'
        exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩)
    exact hh p (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using
      (show p ∈ Q from ⟨⟨hp.2.1.1,le_rfl⟩,hp.2.2.1,le_rfl⟩))
  exact ⟨fun p hp => (heq p hp).1,fun p hp => (heq p hp).2.1,fun p hp => (heq p hp).2.2⟩

/-- Graph node GT-23#stepping-bootstrap:
compactness of the bottom data edge gives a whole bottom collar in D.
Restriction to this collar supplies the original bottom trace's GT-11 data
regularity and Ray constraint on every proposed next strip. -/
theorem gt23_bottom_collar {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (hv : v₁ < v₂) (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D) :
    ∃ v ∈ Ioc v₁ v₂, Icc u₁ u₂ ×ˢ Icc v₁ v ⊆ D := by
  obtain ⟨O,hO,hDO⟩ := hdev.2.2.1
  have hBO : Icc u₁ u₂ ×ˢ {v₁} ⊆ O := fun p hp => (hDO ▸ hB hp).1
  obtain ⟨ε,hε,hthick⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hO hBO
  let η := min ((v₂-v₁)/2) (ε/2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηV : η ≤ (v₂-v₁)/2 := min_le_left _ _
  have hηε : η ≤ ε/2 := min_le_right _ _
  refine ⟨v₁+η,⟨by linarith,by linarith⟩,?_⟩
  intro p hp
  rw [hDO]
  have hpT : p ∈ domainOfDependence rIn := hRT
    ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
  refine ⟨hthick ?_,hpT⟩
  have hc : (p.1,v₁) ∈ Icc u₁ u₂ ×ˢ {v₁} := ⟨hp.1,rfl⟩
  apply mem_cthickening_of_dist_le p (p.1,v₁) ε (Icc u₁ u₂ ×ˢ {v₁}) hc
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_self,abs_zero,
    abs_of_nonneg (sub_nonneg.mpr hp.2.1),max_eq_right (sub_nonneg.mpr hp.2.1)]
  linarith [hp.2.2]

end CriticalCollapse.LocRi191
