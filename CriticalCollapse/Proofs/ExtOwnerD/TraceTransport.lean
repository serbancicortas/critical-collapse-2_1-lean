module

public import CriticalCollapse.Proofs.SealP52.DomainTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Filter

/-- Graph node P:main-proposition-exterior-region, Prop. 5.1 background
conversion (L1837–1842, R-MIX): transport the
classical top normal derivative on a compact positive collar to the
original half-open cone. Both normal and mixed words retain their frozen
within-domain meaning. -/
theorem normalTrace_hasDeriv_of_collar {N j : ℕ} {a b S u : ℝ}
    {D O : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hub : u < b) (hu : u ∈ Ico a 0) (hS : 0 < S)
    (hO : IsOpen O) (hsub : Icc a b ×ˢ Icc (-S) 0 ⊆ D ∩ O)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ N f D)
    (hM : ContDiffOn ℝ (N-1 : ℕ) (partialU D (partialV D f)) (D ∩ O))
    (hN : 2 ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) :
    HasDerivWithinAt (fun s => ((partialV D)^[j] f) (s,0))
      (((partialV D)^[j-1] (partialU D (partialV D f))) (u,0)) (Ico a 0) u := by
  let Q := Icc a b ×ˢ Icc (-S) 0
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hQD : Q ⊆ D := hsub.trans inter_subset_left
  have hp : (u,0) ∈ Q := ⟨⟨hu.1,hub.le⟩,by constructor <;> linarith⟩
  have hIn : (Icc a b).Nontrivial :=
    ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc (-S) 0).Nontrivial :=
    ⟨-S,⟨le_rfl,by linarith⟩,0,⟨by linarith,le_rfl⟩,by linarith⟩
  have hn : EqOn ((partialV Q)^[j] f) ((partialV D)^[j] f) Q :=
    P51x289.normal_subset hQD hQ hD j (hf.of_le (by exact_mod_cast hjN))
  have hm := SealP52.mixedWord_subset hO hsub hD hQ
    (hf.of_le (by exact_mod_cast hN)) hM (by omega : j-1 ≤ N-1) hp
  have hmix : ContDiffOn ℝ (N-1 : ℕ) (partialU Q (partialV Q f)) Q :=
    (hM.mono hsub).congr (fun p hp => by
      simpa only [Function.iterate_one] using
        P51x289.mixed_subset hQD hQ hD 1 (hf.of_le (by exact_mod_cast hN)) hp)
  have hd : HasDerivWithinAt (fun s => ((partialV Q)^[j] f) (s,0))
      (((partialV Q)^[j-1] (partialU Q (partialV Q f))) (u,0)) (Icc a b) u := by
    by_cases hj1 : j = 1
    · subst j
      simp only [Function.iterate_one]
      exact Calc.hasDerivWithinAt_slice_partialU hp.2
        ((Calc.contDiffOn_partialV hQ (hf.mono hQD |>.of_le (by exact_mod_cast hN))).differentiableOn
          one_ne_zero (u,0) hp)
    · have hh := Ode4.bn08_top_transverse_transport ordConnected_Icc ordConnected_Icc
        hIn hJn (j-2)
        (show ContDiffOn ℝ (j-2+2 : ℕ) f Q from
          (hf.mono hQD).of_le (by exact_mod_cast (show j-2+2 ≤ N by omega)))
        (hmix.of_le (by exact_mod_cast (show j-2+1 ≤ N-1 by omega)))
        (show EqOn (partialU Q (partialV Q f)) (partialU Q (partialV Q f)) Q from fun _ _ => rfl)
        (u,0) hp
      simpa only [show j-2+2 = j by omega,show j-2+1 = j-1 by omega] using hh
  have hdD : HasDerivWithinAt (fun s => ((partialV D)^[j] f) (s,0))
      (((partialV D)^[j-1] (partialU D (partialV D f))) (u,0)) (Icc a b) u :=
    (hd.congr_of_mem (fun s hs => (hn (show (s,0) ∈ Q from ⟨hs,hp.2⟩)).symm) hp.1).congr_deriv hm
  apply hdD.mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hub)))
    (fun s hs => ⟨hs.1.1,hs.2.le⟩)

end CriticalCollapse.ExtOwnerD
