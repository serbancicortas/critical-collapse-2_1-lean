module

public import CriticalCollapse.Proofs.NonColl.CentreNormalization

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Metric LocRi191 Gcc258

/-- Graph node P:non-collapsing-data-definition (L.2371–2383, VP-8):
the complete local-existence predecessor is a solution on an arbitrary
relative neighbourhood of ALL centre and cone data, with the prescribed
traces. Its neighbourhood is not assumed to be a mixed collar or a
backward development. An open ball at the vertex supplies a smaller
mixed corner; GT-CONT-C then constructs the collar internally and
GT-CONT-U gives the maximal backward solution. This is the source-shaped
replacement for the specialized collar conversion in CentreNormalization. -/
theorem nonCollapsingDataDefinition_backwardMaximal_of_neighbourhood
    {c ε Λ uIn uEps X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hu : uIn < uEps) (huEps : uEps < 0) (hX : uEps < X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc uEps X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc uEps X₂))
    (hRay : ∀ v ∈ Icc uEps X₂, GtCore148.edgeRay (Icc uEps X₂) XL v = 0)
    (hvertex : (XL uEps).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc uEps X₂) uEps = 1/2 ∧
      (XL uEps).2.1 = 0)
    (hrpos : ∀ v ∈ Ioc uEps X₂, 0 < (XL v).1)
    (hLocalExistenceNearCorner :
      ∃ (N O : Set (ℝ × ℝ)), IsOpen O ∧ N = O ∩ Geom.kM uIn uEps X₂ ∧
        Geom.dataM uIn uEps X₂ ⊆ N ∧
        ∃ Ω r φ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ N Ω r φ ∧
          HasCenterData N (phiCenterLog ((1-ε)*c)) Ω r φ ∧
          (∀ v ∈ Icc uEps X₂,
            (r (uEps,v),Real.log (Ω (uEps,v)),φ (uEps,v)) = XL v)) :
    ∃ m : BackwardDevelopment 3 Λ (Geom.kM uIn uEps X₂)
      (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment m ∧
      m.domain = backwardUnionDomain 3 Λ (Geom.kM uIn uEps X₂)
        (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2) ∧
      IsBackwardSolution c ε Λ uEps m.domain m.lapse m.radius m.scalar
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) := by
  obtain ⟨N,O,hO,hNO,hdataN,Ω,r,φ,hs,hc,hcone⟩ := hLocalExistenceNearCorner
  have hpcN : (uEps,uEps) ∈ N := hdataN (Or.inr ⟨rfl,le_rfl,hX.le⟩)
  have hpcO : (uEps,uEps) ∈ O := (hNO ▸ hpcN).1
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hO (uEps,uEps) hpcO
  let η := min (ρ/2) (min ((uEps-uIn)/2) ((X₂-uEps)/2))
  have hη : 0 < η := lt_min (by positivity)
    (lt_min (by linarith) (by linarith))
  have hηρ : η < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hηu : η ≤ (uEps-uIn)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηX : η ≤ (X₂-uEps)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let Q := Geom.kM (uEps-η) uEps (uEps+η)
  have hQN : Q ⊆ N := by
    intro p hp
    have hpK : p ∈ Geom.kM uIn uEps X₂ :=
      ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
    have huabs : |p.1-uEps| ≤ η := abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2.1]⟩
    have hvabs : |p.2-uEps| ≤ η := abs_le.mpr
      ⟨by linarith [hp.1,hp.2.2.1],by linarith [hp.2.2.2]⟩
    have hpball : p ∈ ball (uEps,uEps) ρ := by
      rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact max_lt (huabs.trans_lt hηρ) (hvabs.trans_lt hηρ)
    rw [hNO]
    exact ⟨hball hpball,hpK⟩
  have hQ : UniqueDiffOn ℝ Q := gtContU_uniqueDiff_kM (by linarith) (by linarith)
  have hsQ := Model2.isDoubleNullSolution_mono hs hQN hQ
  have hcQ := nonCollapsingData_centerRestrict hs hc hQN hQ
  have ha : ContDiffOn ℝ 4 (phiCenterLog ((1-ε)*c)) (Icc uIn uEps) := by
    unfold phiCenterLog
    apply contDiffOn_const.mul
    apply contDiffOn_id.neg.log
    intro t ht
    change -t ≠ 0
    linarith [ht.2]
  have hm : MixedData 3 Λ uIn uEps X₂ η
      (phiCenterLog ((1-ε)*c)) XL Ω r φ := by
    refine ⟨by norm_num,hu,hη,by linarith,by linarith,
      ha,hXL,hrXL,hRay,hvertex,hrpos,hsQ,?_,?_,?_⟩
    · intro p hp hpc
      have hh := hcQ.1 p hp
      exact lt_of_le_of_ne hh.1 (fun hz => hpc (hh.2.mp hz.symm))
    · intro t ht
      have htQ : (t,t) ∈ Q := ⟨ht.1,ht.2,le_rfl,by linarith [ht.2]⟩
      have hh := hcQ.2 (t,t) htQ rfl
      exact ⟨(hcQ.1 (t,t) htQ).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
    · intro v hv
      exact hcone v ⟨hv.1,by linarith [hv.2]⟩
  obtain ⟨δc,hδc,_,aN,haN,_,d,hd,_⟩ := gtContC hΛ hm
  exact nonCollapsingDataDefinition_backwardMaximal_of_inputs hΛ hu huEps
    ⟨δc,hδc,aN,haN,d,hd,d.relativeOpen,d.contains,d.solution⟩

end CriticalCollapse.NonColl
