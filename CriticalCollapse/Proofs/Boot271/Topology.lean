module

public import CriticalCollapse.Proofs.Rm267.RootR
public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.Boot271
open Set Geom LocRi191

/-- Graph node GT-CONT-BOOT: finitely many strict
bootstrap bounds on a closed natural region define a relatively open good
set inside the development. Continuity is required only on that region. -/
theorem gtContBoot_goodOpen {K D N : Set (ℝ × ℝ)} {m : ℕ}
    {q : Fin m → (ℝ × ℝ) → ℝ}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ K) (hN : IsClosed N)
    (hq : ∀ i, ContinuousOn (q i) (D ∩ N)) :
    ∃ U, IsOpen U ∧ ∀ p ∈ K,
      p ∈ U ↔ p ∈ D ∧ (p ∈ N → ∀ i, q i p < 1) := by
  classical
  obtain ⟨O,hO,hDO⟩ := hD
  have hv (i : Fin m) : ∃ V, IsOpen V ∧
      (q i) ⁻¹' Iio 1 ∩ (D ∩ N) = V ∩ (D ∩ N) :=
    continuousOn_iff'.mp (hq i) (Iio 1) isOpen_Iio
  choose V hV heq using hv
  refine ⟨O ∩ (Nᶜ ∪ ⋂ i, V i), hO.inter (hN.isOpen_compl.union (isOpen_iInter_of_finite hV)), ?_⟩
  intro p hpK
  have hi (i : Fin m) (hpD : p ∈ D) (hpN : p ∈ N) :
      q i p < 1 ↔ p ∈ V i := by
    have hh := Set.ext_iff.mp (heq i) p
    simpa only [mem_inter_iff, mem_preimage, mem_Iio, hpD, hpN, and_true] using hh
  constructor
  · rintro ⟨hpO,hp⟩
    have hpD : p ∈ D := hDO ▸ ⟨hpO,hpK⟩
    refine ⟨hpD,fun hpN i => ?_⟩
    rcases hp with hn | hv
    · exact False.elim (hn hpN)
    · exact (hi i hpD hpN).mpr (mem_iInter.mp hv i)
  · rintro ⟨hpD,hp⟩
    refine ⟨(hDO ▸ hpD).1, ?_⟩
    by_cases hpN : p ∈ N
    · exact Or.inr (mem_iInter.mpr (fun i => (hi i hpD hpN).mp (hp hpN i)))
    · exact Or.inl hpN

end CriticalCollapse.Boot271
