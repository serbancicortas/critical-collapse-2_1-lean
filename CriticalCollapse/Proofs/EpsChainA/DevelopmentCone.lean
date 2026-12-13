module

public import CriticalCollapse.Proofs.EpsChainA.C2Cone
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- Definition 6.1 / P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2330,L2351): the frozen area-gauge development has outgoing radius
one half and second outgoing radius derivative zero on its complete initial
cone. These are consequences of the prescribed trace, including endpoints. -/
theorem development_initialRadius_derivatives
    {Λ R : ℝ} {psi : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (h : IsDevelopment 2 Λ R psi D O r phi) :
    ∀ v ∈ Icc (0 : ℝ) (2*R),
      r (0,v) = v/2 ∧ partialV D r (0,v) = 1/2 ∧
      partialV D (partialV D r) (0,v) = 0 := by
  have hs := h.2.2.2.2.2.1
  have hc : ∀ v ∈ Icc (0 : ℝ) (2*R), (0,v) ∈ D :=
    fun v hv => h.2.2.2.2.1 ⟨rfl,hv.1,hv.2⟩
  have he : ∀ v ∈ Icc (0 : ℝ) (2*R), r (0,v) = v/2 :=
    fun v hv => (h.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv.1,hv.2⟩).1
  have hpv : ∀ v ∈ Icc (0 : ℝ) (2*R), partialV D r (0,v) = 1/2 := by
    intro v hv
    have hd := GammaCe.trace_hasDerivWithinAt hc
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hc v hv))
    have hd' : HasDerivWithinAt (fun t : ℝ => t/2) (1/2) (Icc 0 (2*R)) v :=
      (hasDerivWithinAt_id v (Icc 0 (2*R))).div_const 2
    exact (uniqueDiffOn_Icc (by linarith [h.1]) v hv).eq_deriv _ hd
      (hd'.congr_of_mem he hv)
  intro v hv
  refine ⟨he v hv,hpv v hv,?_⟩
  have hd := GammaCe.trace_hasDerivWithinAt hc
    ((DoubleNull.contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).differentiableOn (by norm_num) _ (hc v hv))
  exact (uniqueDiffOn_Icc (by linarith [h.1]) v hv).eq_deriv _ hd
    ((hasDerivWithinAt_const v (Icc 0 (2*R)) (1/2 : ℝ)).congr_of_mem hpv hv)

/-- Definition 6.1 / P:future-non-collapsing-proposition#du-r-epsilon-interior
(L2317,L2330,L2351): every area-gauge development has unit vertex lapse,
zero vertex radius and mass, and incoming vertex derivative minus one half.
The centre identities and initial radius gauge supply all four conclusions. -/
theorem development_vertex_normalization
    {Λ R : ℝ} {psi : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (h : IsDevelopment 2 Λ R psi D O r phi) :
    O (0,0) = 1 ∧ r (0,0) = 0 ∧
      hawkingMass Λ D O r (0,0) = 0 ∧ partialU D r (0,0) = -1/2 := by
  have hc : (0,0) ∈ initialCone R := ⟨rfl,le_rfl,by linarith [h.1]⟩
  have hp : (0,0) ∈ D := h.2.2.2.2.1 hc
  have hd := development_initialRadius_derivatives h 0 ⟨le_rfl,by linarith [h.1]⟩
  have hg := BPIds2.gt04_centre_firstOrder
    (BPIds2.gt04_regularCentre_of_isDevelopment h) hp
  have hu : partialU D r (0,0) = -1/2 := by linarith only [hg.1,hd.2.1]
  have hO : O (0,0) = 1 := by rw [hg.2.2.1,hd.2.1]; norm_num
  exact ⟨hO,by simpa using hd.1,h.2.2.2.2.2.2.2.1 _ hp rfl,hu⟩

end CriticalCollapse.EpsChainA
