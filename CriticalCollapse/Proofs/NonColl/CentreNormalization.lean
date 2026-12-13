module

public import CriticalCollapse.Proofs.NonColl.BackwardData
public import CriticalCollapse.Proofs.NonColl.CornerCollar
public import CriticalCollapse.Proofs.Gcc258.Root
public import CriticalCollapse.Proofs.J0c.Calculus
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191

/-- Graph node P:non-collapsing-data-definition (Def. 6.2, centre gauge):
the reduced centre conditions of the landed backward-development carrier
imply every clause of the frozen HasCenterData. The missing scalar and
lapse first jets are derived from the equations and diagonal traces;
they are not extra assumptions. Both endpoints use within derivatives. -/
theorem nonCollapsingDataDefinition_centerNormalization
    {Λ uIn uEps X₂ : ℝ} {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hu : uIn < uEps)
    (ha : ∀ t ∈ Icc uIn uEps, DifferentiableAt ℝ a t)
    (d : BackwardDevelopment 3 Λ (Geom.kM uIn uEps X₂)
      (Geom.dataM uIn uEps X₂) centerLine a Ωd rd φd) :
    HasCenterData d.domain a d.lapse d.radius d.scalar := by
  have hdiag : ∀ t ∈ Icc uIn uEps, (t,t) ∈ d.domain := by
    intro t ht
    exact d.contains (Or.inl ⟨rfl, ht⟩)
  have hcent : ∀ t ∈ Icc uIn uEps,
      d.radius (t,t) = 0 ∧ partialV d.domain d.radius (t,t) = 1/2 ∧
      d.lapse (t,t) = 1 ∧ d.scalar (t,t) = a t := by
    intro t ht
    exact d.centre (t,t) ⟨hdiag t ht, rfl⟩
  have hderiv (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F d.domain)
      (t : ℝ) (ht : t ∈ Icc uIn uEps) :=
    J0c.hasDerivWithinAt_diagonal
      (hF.differentiableOn (by norm_num) _ (hdiag t ht)) hdiag
  have hzero (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F d.domain)
      (val : ℝ) (htrace : ∀ t ∈ Icc uIn uEps, F (t,t) = val)
      (t : ℝ) (ht : t ∈ Icc uIn uEps) :
      partialU d.domain F (t,t) + partialV d.domain F (t,t) = 0 := by
    exact (uniqueDiffOn_Icc hu t ht).eq_deriv _ (hderiv F hF t ht)
      ((hasDerivWithinAt_const t (Icc uIn uEps) val).congr htrace (htrace t ht))
  have hr1 : ContDiffOn ℝ 1 d.radius d.domain := d.solution.2.2.2.1.of_le (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 d.scalar d.domain := d.solution.2.2.2.2.1.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 d.lapse d.domain := d.solution.2.2.1.of_le (by norm_num)
  have hrv1 : ContDiffOn ℝ 1 (partialV d.domain d.radius) d.domain :=
    DoubleNull.contDiffOn_partialV (n := 1)
      (d.solution.2.2.2.1.of_le (by norm_num)) d.solution.2.1
  refine ⟨?_, ?_⟩
  · intro p hp
    by_cases hc : p ∈ centerLine
    · have hh := d.centre p ⟨hp,hc⟩
      exact ⟨by rw [hh.1], ⟨fun _ => hc, fun _ => hh.1⟩⟩
    · have hh := d.positive p hp hc
      exact ⟨hh.le, ⟨fun hz => (hh.ne' hz).elim, fun h => (hc h).elim⟩⟩
  · rintro ⟨t,v⟩ hp he
    change t = v at he
    subst v
    have ht : t ∈ Icc uIn uEps := ⟨(d.sub hp).1, (d.sub hp).2.1⟩
    have hc := hcent t ht
    have hru : partialU d.domain d.radius (t,t) = -1/2 := by
      have hh := hzero d.radius hr1 0 (fun s hs => (hcent s hs).1) t ht
      rw [hc.2.1] at hh
      linarith
    have hφeq : partialU d.domain d.scalar (t,t) = partialV d.domain d.scalar (t,t) := by
      have hh := (d.solution.2.2.2.2.2.2 (t,t) (hdiag t ht)).1
      rw [hc.1, hru, hc.2.1] at hh
      linarith
    have hφsum : partialU d.domain d.scalar (t,t) + partialV d.domain d.scalar (t,t) =
        deriv a t :=
      (uniqueDiffOn_Icc hu t ht).eq_deriv _ (hderiv d.scalar hφ1 t ht)
        ((ha t ht).hasDerivAt.hasDerivWithinAt.congr
          (fun s hs => (hcent s hs).2.2.2) hc.2.2.2)
    have hruv : partialU d.domain (partialV d.domain d.radius) (t,t) = 0 := by
      have hh := (d.solution.2.2.2.2.2.2 (t,t) (hdiag t ht)).2.1
      rw [hc.1] at hh
      linarith
    have hrvv : partialV d.domain (partialV d.domain d.radius) (t,t) = 0 := by
      have hh := hzero (partialV d.domain d.radius) hrv1 (1/2)
        (fun s hs => (hcent s hs).2.1) t ht
      rw [hruv] at hh
      linarith
    have hlogv : partialV d.domain (fun q => Real.log (d.lapse q)) (t,t) = 0 := by
      have hh := (GtMisc.gt22_pureRadius_equations d.solution (hdiag t ht)).2
      rw [hrvv, hc.1, hc.2.1] at hh
      linarith
    have hΩv : partialV d.domain d.lapse (t,t) = 0 := by
      rw [GT03.partialV_log (d.solution.2.1 _ (hdiag t ht))
        (hΩ1.differentiableOn (by norm_num) _ (hdiag t ht))
        (d.solution.2.2.2.2.2.1 _ (hdiag t ht)).ne', hc.2.2.1, inv_one, one_mul] at hlogv
      exact hlogv
    have hΩu : partialU d.domain d.lapse (t,t) = 0 := by
      have hh := hzero d.lapse hΩ1 1 (fun s hs => (hcent s hs).2.2.1) t ht
      rw [hΩv] at hh
      linarith
    exact ⟨hc.2.1, hc.2.2.2, by linarith, by linarith, hc.2.2.1, hΩu, hΩv⟩

/-- Graph node P:non-collapsing-data-definition (Def. 6.2, VP-8):
the specialized local-collar witness gives a maximal backward development
with the actual logarithmic centre datum and all three cone traces.
Maximality is in the landed backward class. Agreement with the forward
development remains the separate agreement/gluing component of the node.
This is a collar-to-maximal conversion lemma, not a claim that the
collar witness is the graph's local-existence SOURCE_CONCLUSION.
No geometric maximal globally hyperbolic development is asserted. -/
theorem nonCollapsingDataDefinition_backwardMaximal_of_inputs
    {c ε Λ uIn uEps X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hu : uIn < uEps) (huEps : uEps < 0)
    (hCollar :
      ∃ δc > 0, ∃ aN > 0,
        ∃ d : BackwardDevelopment 3 Λ (Geom.kM uIn uEps X₂)
          (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
          (fun p => Real.exp (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
          (fun p => (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
          (fun p => (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
          d.domain = Gcc258.mixedCollar uIn uEps X₂ δc aN ∧
          (∃ O, IsOpen O ∧ d.domain = O ∩ Geom.kM uIn uEps X₂) ∧
          Geom.dataM uIn uEps X₂ ⊆ d.domain ∧
          IsDoubleNullSolution 3 Λ d.domain d.lapse d.radius d.scalar) :
    ∃ m : BackwardDevelopment 3 Λ (Geom.kM uIn uEps X₂)
      (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment m ∧
      m.domain = backwardUnionDomain 3 Λ (Geom.kM uIn uEps X₂)
        (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (Gcc258.mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2) ∧
      IsBackwardSolution c ε Λ uEps m.domain m.lapse m.radius m.scalar
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) := by
  obtain ⟨_, _, _, _, d, _⟩ := hCollar
  obtain ⟨_, m, hmU, hm, _, _⟩ := gtContU_mixed_of_nonempty hΛ d
  refine ⟨m, hm, hmU, m.solution, ?_, ?_⟩
  · apply nonCollapsingDataDefinition_centerNormalization hu _ m
    intro t ht
    unfold phiCenterLog
    exact (differentiableAt_id.neg.log (by change -t ≠ 0; linarith [ht.2])).const_mul _
  · intro v hv
    have hvc : (uEps,v) ∈ Geom.dataM uIn uEps X₂ :=
      Or.inr ⟨rfl, (m.sub hv).2.2.1, (m.sub hv).2.2.2⟩
    simpa [Gcc258.mixedDatum] using
      And.intro (m.data.1 hvc) (And.intro (m.data.2.1 hvc) (m.data.2.2 hvc))

end CriticalCollapse.NonColl
