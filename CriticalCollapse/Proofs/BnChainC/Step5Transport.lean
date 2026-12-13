module

public import CriticalCollapse.Proofs.BnChainC.Transport
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc04b Ode2

/-- Graph node BNC-08#step-5, source identity: twice commuting the lapse source uses exactly the third
scalar and second mixed scalar derivatives available in (D). -/
theorem bnc08_step5_source {Λ a b c d : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hcd : c < d)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc c d) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc c d) :
    let D := Icc a b ×ˢ Icc c d
    partialV D (partialV D (Ode4.bn08LogSource Λ D Ω φ)) p =
      -(partialV D (partialV D (partialU D φ)) p*partialV D φ p+
        2*partialV D (partialU D φ) p*partialV D (partialV D φ) p+
        partialU D φ p*partialV D (partialV D (partialV D φ)) p)+
        Λ/2*partialV D (partialV D Ω) p := by
  intro D
  have hJn : (Icc c d).Nontrivial := ⟨c,⟨le_rfl,hcd.le⟩,d,⟨hcd.le,le_rfl⟩,hcd.ne⟩
  have he := auxiliaryNormal_log_hierarchy ordConnected_Icc hJn hs
    (n := 2) (by norm_num) hp
  dsimp only at he
  norm_num [auxiliaryJetProduct,Finset.sum_range_succ,Function.iterate_succ_apply] at he
  change partialV D (partialV D (Ode4.bn08LogSource Λ D Ω φ)) p = _
  dsimp only [D]
  simp only [Icc_prod_Icc]
  linear_combination he

/-- Graph node BNC-08#step-5, quantitative source bound
: the explicit source is bounded by
4 C squared plus the lapse term. Every input jet has its actual
within-rectangle meaning. -/
theorem bnc08_step5_source_bound {Λ a b c d C : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hcd : c < d) (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc c d) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc c d)
    (hu : |partialU (Icc a b ×ˢ Icc c d) φ p| ≤ C)
    (hv : |partialV (Icc a b ×ˢ Icc c d) φ p| ≤ C)
    (hvu : |partialV (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d) φ) p| ≤ C)
    (hvv : |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) φ) p| ≤ C)
    (hvvu : |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d)
      (partialU (Icc a b ×ˢ Icc c d) φ)) p| ≤ C)
    (hvvv : |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d)
      (partialV (Icc a b ×ˢ Icc c d) φ)) p| ≤ C)
    (hΩvv : |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) Ω) p| ≤ C) :
    |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d)
      (Ode4.bn08LogSource Λ (Icc a b ×ˢ Icc c d) Ω φ)) p| ≤ 4*C^2+|Λ|/2*C := by
  rw [bnc08_step5_source hcd hs hp]
  calc
    _ ≤ |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d)
            (partialU (Icc a b ×ˢ Icc c d) φ)) p| *|partialV (Icc a b ×ˢ Icc c d) φ p|+
        2*|partialV (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d) φ) p| *
          |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) φ) p|+
        |partialU (Icc a b ×ˢ Icc c d) φ p| *
          |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d)
            (partialV (Icc a b ×ˢ Icc c d) φ)) p|+
        |Λ|/2*|partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) Ω) p| := by
      grw [abs_add_le,abs_neg,abs_add_le,abs_add_le]
      norm_num [abs_mul,abs_div]
    _ ≤ C*C+2*C*C+C*C+|Λ|/2*C := by gcongr
    _ = 4*C^2+|Λ|/2*C := by ring

/-- Graph node BNC-08#step-5, actual backward transport estimate
: the third lapse jet is integrated
from the outgoing cone. Its tangential derivative follows from
Schwarz–Peano at exactly C3, rather than from an extra fourth-order
regularity or transport hypothesis. Bounds on the right are the
xi-heavy scalar and lapse jets supplied by (D). -/
theorem bnc08_step5_rectangle {Λ a b c d C A L : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hC : 0 ≤ C) (hL : b-a ≤ L)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc c d) Ω r φ)
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < r p)
    (hUφ : ∀ p ∈ Icc a b ×ˢ Icc c d, ∀ j ≤ 2,
      |((partialV (Icc a b ×ˢ Icc c d))^[j]
        (partialU (Icc a b ×ˢ Icc c d) φ)) p| ≤ C)
    (hVφ : ∀ p ∈ Icc a b ×ˢ Icc c d, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((partialV (Icc a b ×ˢ Icc c d))^[j] φ) p| ≤ C)
    (hΩvv : ∀ p ∈ Icc a b ×ˢ Icc c d,
      |partialV (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) Ω) p| ≤ C)
    (hinit : ∀ v ∈ Icc c d,
      |((partialV (Icc a b ×ˢ Icc c d))^[3] (fun p => Real.log (Ω p))) (b,v)| ≤ A) :
    ∀ p ∈ Icc a b ×ˢ Icc c d,
      |((partialV (Icc a b ×ˢ Icc c d))^[3] (fun q => Real.log (Ω q))) p| ≤
        A+(4*C^2+|Λ|/2*C)*L := by
  let D := Icc a b ×ˢ Icc c d
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc c d).Nontrivial := ⟨c,⟨le_rfl,hcd.le⟩,d,⟨hcd.le,le_rfl⟩,hcd.ne⟩
  have derivs := auxiliaryVanishingJets_transverseDerivatives
    ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos
  have hsource (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialV D (partialV D (Ode4.bn08LogSource Λ D Ω φ)) p| ≤ 4*C^2+|Λ|/2*C := by
    apply bnc08_step5_source_bound hcd hC hs hp
    · simpa using hUφ p hp 0 (by norm_num)
    · simpa using hVφ p hp 1 (by norm_num) (by norm_num)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero,id_eq] using hUφ p hp 1 (by norm_num)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero,id_eq] using hVφ p hp 2 (by norm_num) (by norm_num)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero,id_eq] using hUφ p hp 2 (by norm_num)
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero,id_eq] using hVφ p hp 3 (by norm_num) (by norm_num)
    · exact hΩvv p hp
  intro p hp
  have hd : ∀ u ∈ Icc a b,
      HasDerivWithinAt
        (fun u => ((partialV D)^[3] (fun q => Real.log (Ω q))) (u,p.2))
        (partialV D (partialV D (Ode4.bn08LogSource Λ D Ω φ)) (u,p.2)) (Icc a b) u := by
    intro u hu
    simpa only [Function.iterate_succ_apply,Function.iterate_zero,id_eq] using
      (derivs.1 2 (by norm_num) (u,p.2) ⟨hu,hp.2⟩).2
  exact bnc08_lapse_integration (by positivity) hL hab.le hd
    (fun u hu => hsource (u,p.2) ⟨hu,hp.2⟩) (hinit p.2 hp.2) p.1 hp.1

end CriticalCollapse.BnChainC
