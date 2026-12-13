module

public import CriticalCollapse.Proofs.Bpx292.GaugeRegularity
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology DoubleNull

/-- Graph node BP-GAUGE, diffeomorphism clause: the actual common incoming gauge is an increasing C4
within-domain diffeomorphism from [0,vStar) onto [-vStar,0), with the
source inverse. Its transformed incoming radius has the stated normalization. -/
theorem bpGauge_diffeomorphism {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hv : 0 < vStar) (hvr : vStar < 2 * R) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) :
    IsIncrDiffeoOn 4 (incomingGauge r0 vStar) (incomingInverse r0 vStar)
      (Ico 0 vStar) (Ico (-vStar) 0) ∧
    (∀ uBar ∈ Ico (-vStar) 0,
      2 * r0 (incomingInverse r0 vStar uBar, vStar) = -uBar) := by
  obtain ⟨hreg, hder, hzero, -⟩ := bpGauge_regularity hΛ hv hvr hd0 hD₀Dom
  obtain ⟨hmono, hinv, -⟩ := bpGauge_inverse_limit hΛ hv hvr hd0 hD₀Dom
  have hnt : (Ico 0 vStar).Nontrivial :=
    ⟨0, ⟨le_rfl, hv⟩, vStar / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Ico hnt hreg
    (by norm_num : 1 ≤ 4) (fun u hu => (hder u hu).2.2)
  have himage : incomingGauge r0 vStar '' Ico 0 vStar = Ico (-vStar) 0 := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hzero]
        exact hmono.monotoneOn ⟨le_rfl, hv⟩ hu hu.1
      · have hpD : (u, vStar) ∈ D₀ := by
          rw [hD₀Dom]
          exact ⟨⟨hu.1, hu.2.le, hvr.le⟩, hu.2⟩
        have hh := hd0.2.2.2.2.2.2.1 _ hpD
        have hrpos : 0 < r0 (u, vStar) := by
          apply lt_of_le_of_ne hh.1
          intro he
          exact hu.2.ne (hh.2.mp he.symm)
        dsimp only [incomingGauge]
        linarith
    · intro uBar huBar
      exact ⟨incomingInverse r0 vStar uBar, (hinv uBar huBar).1, (hinv uBar huBar).2⟩
  refine ⟨?_, ?_⟩
  · change IsIncrDiffeoOn 4 (incomingGauge r0 vStar)
      (Function.invFunOn (incomingGauge r0 vStar) (Ico 0 vStar)) (Ico 0 vStar) (Ico (-vStar) 0)
    rw [← himage]
    exact hd
  · intro uBar huBar
    have he := (hinv uBar huBar).2
    dsimp only [incomingGauge] at he
    linarith

end CriticalCollapse.Bpx292
