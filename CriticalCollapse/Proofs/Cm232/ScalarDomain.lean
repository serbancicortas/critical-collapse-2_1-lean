module

public import CriticalCollapse.Proofs.Cm232.LocalDomain
public import CriticalCollapse.Proofs.Cm232.ScalarResidual

@[expose] public section
namespace CriticalCollapse.Cm232.ScalarOnly
open Set Filter Topology

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2019–2032): Taylor substitution on the actual auxiliary domain, which
may be a proper relatively open subset of the exterior rectangle.
The mixed derivative is taken within its actual u slice. Local rectangular
calculus is transferred back to the frozen derivatives on the full domain;
there is no continuation or extra smoothness assumption. -/
theorem renormalized_residual_domain_taylor {a b T : ℝ} {k i : ℕ} (hk : 2 ≤ k)
    (hab : a < b) (hT : 0 < T) {D : Set (ℝ × ℝ)}
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    {r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hR : ContDiffOn ℝ (k+1 : ℕ) r D) (hPhi : ContDiffOn ℝ k φ D)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p =
      -(partialU D r p*partialV D φ p) - partialV D r p*partialU D φ p)
    (hr : ∀ p ∈ D, 0 < r p) (c : ℕ → ℝ → ℝ)
    (hc : ∀ n ≤ k, DifferentiableOn ℝ (c n) (Icc a b)) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let I := {u : ℝ | (u,p.2) ∈ D}
    renormalizedForcing I D r (fun q => φ q - Ren227.taylorVPart k c 0 q) i p =
      -2 * Ren227.taylorVPart k (fun n u => derivWithin (c n) (Icc a b) u) (i+1) p -
      ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (partialU D ((partialV D)^[l] (fun q => Real.log (r q))) p *
          Ren227.taylorVPart k c (i-l+1) p +
        ((partialV D)^[l+1] (fun q => Real.log (r q))) p *
          Ren227.taylorVPart k (fun n u => derivWithin (c n) (Icc a b) u) (i-l) p) := by
  obtain ⟨a',b',c',d',hab',hcd',hA,hJ,hpQ,hQD,hN⟩ :=
    exists_local_rectangle hab hT hrel hp
  let A := Icc a' b'
  let J := Icc c' d'
  let Q := A ×ˢ J
  let I := {u : ℝ | (u,p.2) ∈ D}
  let ψ := fun q => φ q - Ren227.taylorVPart k c 0 q
  have hAU : UniqueDiffOn ℝ A := uniqueDiffOn_Icc hab'
  have hQU : UniqueDiffOn ℝ Q := hAU.prod (uniqueDiffOn_Icc hcd')
  have hAn : A.Nontrivial := ⟨a',⟨le_rfl,hab'.le⟩,b',⟨hab'.le,le_rfl⟩,hab'.ne⟩
  have hJn : J.Nontrivial := ⟨c',⟨le_rfl,hcd'.le⟩,d',⟨hcd'.le,le_rfl⟩,hcd'.ne⟩
  have hDsub : D ⊆ Icc a b ×ˢ Icc 0 T := by
    obtain ⟨O,_,hDO⟩ := hrel
    intro q hq
    rw [hDO] at hq
    exact hq.2
  have hRQ : ContDiffOn ℝ (k+1 : ℕ) r Q := hR.mono hQD
  have hPhiQ : ContDiffOn ℝ k φ Q := hPhi.mono hQD
  have hWaveQ : ∀ q ∈ Q, 2*r q*partialU Q (partialV Q φ) q =
      -(partialU Q r q*partialV Q φ q) - partialV Q r q*partialU Q φ q := by
    have hφV : EqOn (partialV Q φ) (partialV D φ) Q := fun q hq =>
      Model2.partialV_subset hQD hQU hq
        (hPhi.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega)) q (hQD hq))
    have hφVd : DifferentiableOn ℝ (partialV D φ) D :=
      (Calc.contDiffOn_partialV hD (hPhi.of_le (by exact_mod_cast hk))).differentiableOn one_ne_zero
    have hrd : DifferentiableOn ℝ r D :=
      hR.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
    have hφd : DifferentiableOn ℝ φ D :=
      hPhi.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega))
    intro q hq
    rw [Calc.partialU_congr hφV hq,
      Model2.partialU_subset hQD hQU hq (hφVd q (hQD hq)),
      Model2.partialU_subset hQD hQU hq (hrd q (hQD hq)), hφV hq,
      Model2.partialV_subset hQD hQU hq (hrd q (hQD hq)),
      Model2.partialU_subset hQD hQU hq (hφd q (hQD hq))]
    exact hWave q (hQD hq)
  have hrQ : ∀ q ∈ Q, 0 < r q := fun q hq => hr q (hQD hq)
  have hcA : ∀ n ≤ k, DifferentiableOn ℝ (c n) A := fun n hn => (hc n hn).mono hA
  have hφnormal {n : ℕ} (hn : n ≤ k) : EqOn
      ((partialV Q)^[n] φ) ((partialV D)^[n] φ) Q :=
    Ren227.iterate_partialV_subset hQD hQU hD hPhi hn
  have hψQ {n : ℕ} (hn : n ≤ k) : EqOn ((partialV Q)^[n] ψ)
      (fun q => ((partialV Q)^[n] φ) q - Ren227.taylorVPart k c n q) Q :=
    Ren227.iterate_partialV_sub_taylor
      (fun q hq => ⟨hA hq.1,mem_univ _⟩) hQU hPhiQ c hc hn
  have hψD {n : ℕ} (hn : n ≤ k) : EqOn ((partialV D)^[n] ψ)
      (fun q => ((partialV D)^[n] φ) q - Ren227.taylorVPart k c n q) D :=
    Ren227.iterate_partialV_sub_taylor
      (fun q hq => ⟨(hDsub hq).1,mem_univ _⟩) hD hPhi c hc hn
  have hψnormal {n : ℕ} (hn : n ≤ k) : EqOn ((partialV Q)^[n] ψ) ((partialV D)^[n] ψ) Q := by
    intro q hq
    rw [hψQ hn hq, hψD hn (hQD hq)]
    change ((partialV Q)^[n] φ) q - _ = ((partialV D)^[n] φ) q - _
    rw [hφnormal hn hq]
  have hψdiff {n : ℕ} (hn : n ≤ k) : DifferentiableWithinAt ℝ
      (fun u => ((partialV Q)^[n] ψ) (u,p.2)) A p.1 := by
    have hdφ := scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hAn hJn hk hQU hRQ hPhiQ hWaveQ hrQ hn hpQ
    have hdT := taylor_hasDeriv_u hAU k c hcA n hpQ.1
    exact ((hdφ.hasDerivWithinAt.sub hdT).congr
      (fun u hu => hψQ hn (show (u,p.2) ∈ Q from ⟨hu,hpQ.2⟩))
        (hψQ hn hpQ)).differentiableWithinAt
  have hψmixed {n : ℕ} (hn : n ≤ k) :
      mixedV I D n ψ p = mixedV A Q n ψ p :=
    mixedV_local_eq hAU hQD hpQ hN (hψnormal hn) (hψdiff hn)
  have hlog : ContDiffOn ℝ (k+1 : ℕ) (fun q => Real.log (r q)) D :=
    hR.log (fun q hq => (hr q hq).ne')
  have hlognormal {n : ℕ} (hn : n ≤ k+1) : EqOn
      ((partialV Q)^[n] (fun q => Real.log (r q)))
      ((partialV D)^[n] (fun q => Real.log (r q))) Q :=
    Ren227.iterate_partialV_subset hQD hQU hD hlog hn
  have hlogmixed {n : ℕ} (hn : n ≤ k) :
      partialU D ((partialV D)^[n] (fun q => Real.log (r q))) p =
      partialU Q ((partialV Q)^[n] (fun q => Real.log (r q))) p := by
    have hd := Calc.contDiffOn_iterate_partialV hD n 1
      (hlog.of_le (by exact_mod_cast (show 1+n ≤ k+1 by omega)))
    calc
      _ = partialU Q ((partialV D)^[n] (fun q => Real.log (r q))) p :=
        (Model2.partialU_subset hQD hQU hpQ (hd.differentiableOn one_ne_zero p hp)).symm
      _ = _ := Calc.partialU_congr (fun q hq => (hlognormal (by omega) hq).symm) hpQ
  have hcomm : waveCommutator I D r ψ i p = waveCommutator A Q r ψ i p := by
    unfold waveCommutator
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.mem_range.mp hj
    rw [hlogmixed (show j+1 ≤ k by omega),
      ← hψnormal (show i-(j+1)+1 ≤ k by omega) hpQ,
      ← hlognormal (show j+2 ≤ k+1 by omega) hpQ,
      hψmixed (show i-(j+1) ≤ k by omega)]
  have hrd : DifferentiableOn ℝ r D :=
    hR.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
  have hUr : partialU D r p = partialU Q r p :=
    (Model2.partialU_subset hQD hQU hpQ (hrd p hp)).symm
  have hVr : partialV D r p = partialV Q r p :=
    (Model2.partialV_subset hQD hQU hpQ (hrd p hp)).symm
  have hF : renormalizedForcing I D r ψ i p = renormalizedForcing A Q r ψ i p := by
    unfold renormalizedForcing
    rw [hψmixed hi, ← hψnormal hi hpQ, hψmixed (show i ≤ k by omega), hUr,hVr,hcomm]
  have hdu (n : ℕ) :
      Ren227.taylorVPart k (fun j u => derivWithin (c j) A u) n p =
      Ren227.taylorVPart k (fun j u => derivWithin (c j) (Icc a b) u) n p := by
    unfold Ren227.taylorVPart
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    dsimp only
    rw [derivWithin_subset hA (hAU p.1 hpQ.1) (hc j hjk p.1 (hA hpQ.1))]
  have he := renormalized_residual_taylor ordConnected_Icc ordConnected_Icc hAn hJn hk hQU hRQ hPhiQ hWaveQ hrQ c hcA hi hpQ
  dsimp only
  rw [hF,he,hdu]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hli : l ≤ i := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl
  rw [← hlogmixed (show l ≤ k by omega), hlognormal (show l+1 ≤ k+1 by omega) hpQ, hdu]

end CriticalCollapse.Cm232.ScalarOnly
