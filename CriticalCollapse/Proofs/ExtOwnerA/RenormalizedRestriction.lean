module

public import CriticalCollapse.Proofs.ExtOwnerA.Restriction
public import CriticalCollapse.Proofs.Cm232.DomainResidual

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A3/A4: restriction of normal renormalized jets to
a bootstrap rectangle. Taylor coefficients require only one u derivative. -/
theorem renormalized_normal_subset {k j : ℕ} {I : Set ℝ} {D Q : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    (hQD : Q ⊆ D) (hDI : D ⊆ I ×ˢ (univ : Set ℝ))
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hφ : ContDiffOn ℝ k φ D) (hc : ∀ n ≤ k, DifferentiableOn ℝ (c n) I)
    (hj : j ≤ k) {p : ℝ × ℝ} (hp : p ∈ Q) :
    ((partialV Q)^[j] (fun q => φ q-Ren227.taylorVPart k c 0 q)) p =
      ((partialV D)^[j] (fun q => φ q-Ren227.taylorVPart k c 0 q)) p := by
  rw [Ren227.iterate_partialV_sub_taylor (hQD.trans hDI) hQ (hφ.mono hQD) c hc hj hp,
    Ren227.iterate_partialV_sub_taylor hDI hD hφ c hc hj (hQD hp)]
  dsimp only
  rw [normal_jet_subset j hQD hD hQ (hφ.of_le (by exact_mod_cast hj)) hp]

/-- Graph node P5IMP-A3: frozen mixed renormalized jets of lower order
restrict to Q despite the limited u regularity of the top coefficients. -/
theorem renormalized_mixed_subset {k j : ℕ} {I : Set ℝ} {D Q : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    (hQD : Q ⊆ D) (hDI : D ⊆ I ×ˢ (univ : Set ℝ))
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hφ : ContDiffOn ℝ k φ D) (hc : ∀ n ≤ k, DifferentiableOn ℝ (c n) I)
    (hj : j+1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q ((partialV Q)^[j] (fun q => φ q-Ren227.taylorVPart k c 0 q)) p =
      partialU D ((partialV D)^[j] (fun q => φ q-Ren227.taylorVPart k c 0 q)) p := by
  have he := Ren227.iterate_partialV_sub_taylor hDI hD hφ c hc (show j ≤ k by omega)
  have hd := ((Calc.contDiffOn_iterate_partialV hD j 1
    (hφ.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))).differentiableOn one_ne_zero).sub
    (Ren227.taylorVPart_differentiable hDI k c hc j)
  have hd' := hd.congr he
  rw [Calc.partialU_congr
    (fun q hq => renormalized_normal_subset hQD hDI hD hQ hφ hc (by omega) hq) hp]
  exact Model2.partialU_subset hQD hQ hp (hd' p (hQD hp))

/-- Graph nodes P5IMP-A3/A4: the actual source residual restricts to Q.
The compact Taylor residual formulas transfer the top classical mixed
jet without assuming an unavailable extra joint derivative. -/
theorem renormalized_forcing_subset {a₀ a b T₀ T Λ : ℝ} {k i : ℕ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    (hab₀ : a₀ < b) (hab : a < b) (hT₀ : 0 < T₀) (hT : 0 < T)
    (ha : a₀ ≤ a) (_hTT : T ≤ T₀)
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a₀ b ×ˢ Icc 0 T₀))
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p)
    (hQD : Icc a b ×ˢ Icc 0 T ⊆ D)
    (hc : ∀ n ≤ k, DifferentiableOn ℝ (c n) (Icc a₀ b))
    (hi : i+1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    Cm232.renormalizedForcing (Icc a b) (Icc a b ×ˢ Icc 0 T) r
      (fun q => φ q-Ren227.taylorVPart k c 0 q) i p =
    Cm232.renormalizedForcing {u | (u,p.2) ∈ D} D r
      (fun q => φ q-Ren227.taylorVPart k c 0 q) i p := by
  let Q := Icc a b ×ˢ Icc 0 T
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hsub : Icc a b ⊆ Icc a₀ b := Icc_subset_Icc ha le_rfl
  have hcQ : ∀ n ≤ k, DifferentiableOn ℝ (c n) (Icc a b) := fun n hn => (hc n hn).mono hsub
  rw [Cm232.renormalized_residual_domain_taylor hab₀ hT₀ hrel hs hr c hc hi (hQD hp),
    Cm232.renormalized_residual_taylor ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hsQ (fun p hp => hr p (hQD hp)) c hcQ hi hp]
  have hdc (j : ℕ) :
      Ren227.taylorVPart k (fun n u => derivWithin (c n) (Icc a b) u) j p =
      Ren227.taylorVPart k (fun n u => derivWithin (c n) (Icc a₀ b) u) j p := by
    unfold Ren227.taylorVPart
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab p.1 hp.1)
      (hc n (by have := Finset.mem_range.mp hn; omega) p.1 (hsub hp.1))]
  have hlog := hs.2.2.2.1.log (fun p hp => (hr p hp).ne')
  rw [hdc]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [hdc,mixed_jet_subset l hQD hs.2.1 hQ
    (hlog.of_le (by exact_mod_cast (show l+1 ≤ k+1 by have := Finset.mem_range.mp hl; omega))) hp,
    normal_jet_subset (l+1) hQD hs.2.1 hQ
      (hlog.of_le (by exact_mod_cast (show l+1 ≤ k+1 by have := Finset.mem_range.mp hl; omega))) hp]

end CriticalCollapse.ExtOwnerA
