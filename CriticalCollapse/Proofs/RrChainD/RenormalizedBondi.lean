module

public import CriticalCollapse.Proofs.RiiEps.StripBondi
public import CriticalCollapse.Proofs.RiiEps.StripJets
public import CriticalCollapse.Proofs.Rrx294.BondiJets

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set RiiEps Rrx294 Gt36

/-- RIIE2-CLOSE §4 and review C4. Convert the frozen outgoing jets
to the one-sided slice jets used by the four Bondi transport estimates.
The estimates use the actual area-radius image, including both endpoints. -/
theorem rr655_renormalizedStrip {n Λ C C_Z : ℝ} (hn : 4 ≤ n) (hC : 1 ≤ C) :
    ∃ U₀ > 0, U₀ ≤ 1 ∧ ∃ K > 0,
    ∀ uIn uEnd wEnd : ℝ, -U₀ ≤ uIn → uIn < uEnd → uEnd < 0 →
      -1 ≤ wEnd → wEnd < 0 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := RiiEps.strip uIn uEnd wEnd
      let a := 1-1/(2*n)
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ RiiEps.strip uIn uEnd wEnd,
        C⁻¹*(|p.1|^(a+2)+|p.2|^(2*n-1)) ≤ partialV (RiiEps.strip uIn uEnd wEnd) r p ∧
        partialV (RiiEps.strip uIn uEnd wEnd) r p ≤ C*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
        C⁻¹*(|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*n-1))) ≤ (Ω p / (partialV (RiiEps.strip uIn uEnd wEnd) r p)) ∧
        (Ω p / (partialV (RiiEps.strip uIn uEnd wEnd) r p)) ≤ C*(|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*n-1))) ∧
        C⁻¹*|p.1|^a ≤ Ω p ∧ Ω p ≤ C*|p.1|^a ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) (fun q => Real.log (Ω q)) p| ≤ C*(|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) r) p| ≤ C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2)) ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) φ) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(n-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) (fun q => Real.log (Ω q))) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(n-2-n/(a+2))) ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) r)) p| ≤ C*(|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(n-2-n/(a+2))+|p.2|^(2*n-3)) ∧
        |partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) (partialV (RiiEps.strip uIn uEnd wEnd) φ)) p| ≤ C*(|p.1|^(3*a+3)+|p.2|^(n-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(n-2-n/(a+2))*|p.1|^(a+1)) ∧
        |partialU (RiiEps.strip uIn uEnd wEnd) φ p| ≤ C*|p.1|^(-1 : ℝ)) →
      (∀ p ∈ D, |r p-|p.1|/2| ≤ C_Z*|p.1|^(a+2) ∧
        |partialU D r p+1/2| ≤ C_Z*|p.1|^(a+1)) →
      ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet D r (bondiGamma D Ω r) j p| ≤
          K*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (bondiGammabar D r) j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (bondiGammabar D r) 0 p| ≤ K ∧
        |sourceRadialJet D r φ j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (partialU D φ) j p| ≤
          K*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (partialU D φ) 0 p| ≤ K*|p.1|^(-(1 : ℝ)) := by
  let M := max C C_Z
  have hCM : C ≤ M := le_max_left _ _
  have hM : 1 ≤ M := hC.trans hCM
  obtain ⟨K,hK,HK⟩ := strip_bondi_estimates (L := Λ) hM
  let U₀ := min 1 (1/(8*M))
  have hM₀ : 0 < M := one_pos.trans_le hM
  have hC₀ : 0 < C := one_pos.trans_le hC
  refine ⟨U₀,lt_min one_pos (by positivity),min_le_left _ _,K,hK,?_⟩
  intro uIn uEnd wEnd hIn hu ht hw₁ hw Ω r φ D a hSol hG hZ
  have huAbs : |uIn| ≤ U₀ := by rw [abs_of_neg (hu.trans ht)]; exact neg_le.mp hIn
  have hSmall : M*|uIn| ≤ 1/8 := by
    calc
      _ ≤ M*(1/(8*M)) := mul_le_mul_of_nonneg_left (huAbs.trans (min_le_right _ _)) hM₀.le
      _ = 1/8 := by field_simp
  have h₂ : a+2 = 3-1/(2*n) := by dsimp only [a]; ring
  have h₁ : a+1 = 2-1/(2*n) := by dsimp only [a]; ring
  have hRows (p : ℝ × ℝ) (hp : p ∈ D) :
      (|p.1|^(3-1/(2*n))+|p.2|^(2*n-1))/M ≤ partialV D r p ∧
      |bondiGamma D Ω r p| ≤ M*|p.1|^(1-1/(2*n))/(|p.1|^(3-1/(2*n))+|p.2|^(2*n-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun w => φ (p.1,w)) (Icc wEnd 0) p.2| ≤
          M*stripScalarWeight n |p.1| |p.2| j) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun w => r (p.1,w)) (Icc wEnd 0) p.2| ≤
          M*stripRadiusWeight n |p.1| |p.2| j) ∧
      |partialU D φ p| ≤ M*|p.1|^(-1 : ℝ) := by
    obtain ⟨hRlo,hRhi,hGlo,hGhi,_,_,hφ1,_,hr2,hφ2,_,hr3,hφ3,hφu⟩ := hG p hp
    have hU : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt ht).ne
    have hRpos : 0 < partialV D r p := lt_of_lt_of_le (by positivity) hRlo
    have hΓ : 0 < bondiGamma D Ω r p := div_pos (hSol.2.2.2.2.2.1 p hp) hRpos
    have hF := strip_outgoing_jets hu hw hp.1 hSol.2.2.2.2.1
    have hR := strip_outgoing_jets hu hw hp.1 (hSol.2.2.2.1.of_le (by norm_num))
    dsimp only [a] at hφ1 hφ2 hφ3 hr2 hr3
    have up {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ C*y) : x ≤ M*y :=
      h.trans (mul_le_mul_of_nonneg_right hCM hy)
    refine ⟨?_,?_,?_,?_,up (by positivity) hφu⟩
    · rw [← h₂]
      exact (div_le_div_of_nonneg_left (by positivity) hC₀ hCM).trans
        (by simpa only [div_eq_mul_inv,mul_comm] using hRlo)
    · rw [abs_of_pos hΓ,← h₂,mul_div_assoc]
      exact up (by positivity) hGhi
    · intro j hj0 hj3
      interval_cases j
      · rw [hF.1 p.2 hp.2]
        apply up (by norm_num [stripScalarWeight]; positivity)
        simpa only [stripScalarWeight, Nat.cast_one, one_mul, ite_eq_right (by decide : ¬ (1:ℕ) = 3),
          add_zero] using hφ1
      · rw [hF.2.1 p.2 hp.2]
        apply up (by norm_num [stripScalarWeight]; positivity)
        simp only [stripScalarWeight, Nat.cast_ofNat, ite_eq_right (by decide : ¬ (2:ℕ) = 3), add_zero]
        convert hφ2 using 5 <;> ring
      · rw [hF.2.2 p.2 hp.2]
        apply up (by norm_num [stripScalarWeight]; positivity)
        norm_num [stripScalarWeight]
        convert hφ3 using 5 <;> ring
    · intro j hj2 hj3
      interval_cases j
      · rw [hR.2.1 p.2 hp.2]
        apply up (by unfold stripRadiusWeight; positivity)
        simp only [stripRadiusWeight, Nat.cast_ofNat]
        convert hr2 using 5 <;> ring
      · rw [hR.2.2 p.2 hp.2]
        apply up (by unfold stripRadiusWeight; positivity)
        simp only [stripRadiusWeight, Nat.cast_ofNat]
        convert hr3 using 5 <;> ring
  have out := HK n uIn uEnd wEnd Ω r φ hn hu ht hw₁ hw (huAbs.trans (min_le_left _ _))
    hSmall hSol hRows (fun p hp => by
      rw [← h₂,← h₁]
      exact ⟨(hZ p hp).1.trans (mul_le_mul_of_nonneg_right (le_max_right C C_Z) (by positivity)),
        (hZ p hp).2.trans (mul_le_mul_of_nonneg_right (le_max_right C C_Z) (by positivity))⟩)
  intro p hp j hj1 hj3
  obtain ⟨hg,hb,hb0,hf,hN,hN0⟩ := out p hp
  exact ⟨hg j hj1 hj3,hb j hj1 hj3,hb0,hf j hj1 hj3,hN j hj1 hj3,hN0⟩

end CriticalCollapse.RrChainD
