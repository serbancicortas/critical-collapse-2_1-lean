module

public import CriticalCollapse.Proofs.GtCore148.HigherRadius
public import CriticalCollapse.Proofs.BnChainB.Algebra

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set

/-- Graph nodes BNC-08#steps-1-3 and BN-05f
(BNCD-CLOSE §3.7): the radius xi-heavy
rows follow everywhere, including the centre, from the first rows
and the scalar/log-lapse second xi rows. Ray v and wave r have no
inverse radius in this calculation. The constant precedes all fields,
domains and points. -/
theorem bn05f_radius_xi_closure (Λ C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N) :
    ∃ K > 0, ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
      ∀ p ∈ D,
        |r p| ≤ C → |Ω p| ≤ C → |partialU D r p| ≤ C →
        |partialV D r p| ≤ C → |partialV D φ p| ≤ C →
        |partialV D (fun q => Real.log (Ω q)) p| ≤ C →
        |partialV D (partialV D φ) p| ≤ N →
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ N →
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU D)^[i] ((partialV D)^[j] r)) p| ≤ K := by
  let Q := C^2+C^3
  let T := N*C+C*Q+C^3+2*C^2*N
  let R := |Λ|/2*C^2
  let S := |Λ|/2*C*(C^2+C)
  let K := 1+C+Q+T+R+S
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hCK : C ≤ K := by dsimp [K]; linarith
  have hQK : Q ≤ K := by dsimp [K]; linarith
  have hTK : T ≤ K := by dsimp [K]; linarith
  have hRK : R ≤ K := by dsimp [K]; linarith
  have hSK : S ≤ K := by dsimp [K]; linarith
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro D Ω r φ hs hcl p hp hr hΩ hru hrv hpv hwv hpp hww i hi j hij
  have h2 : |partialV D (partialV D r) p| ≤ Q := by
    rw [(GtMisc.gt22_pureRadius_equations hs hp).2]
    calc
      _ ≤ |partialV D (fun q => Real.log (Ω q)) p| *|partialV D r p|+
          |r p| *|partialV D φ p|^2 := by
            have he : |partialV D (fun q => Real.log (Ω q)) p*partialV D r p-
                r p*(partialV D φ p)^2| ≤
                |partialV D (fun q => Real.log (Ω q)) p*partialV D r p|+
                |r p*(partialV D φ p)^2| := abs_sub _ _
            simpa only [abs_mul,abs_pow] using he
      _ ≤ C*C+C*C^2 := by gcongr
      _ = Q := by dsimp [Q]; ring
  have h3 : |partialV D (partialV D (partialV D r)) p| ≤ T := by
    rw [(GtCore148.gt22_radiusThird_pure_equations hs hp).2]
    calc
      _ ≤ |partialV D (partialV D (fun q => Real.log (Ω q))) p| *|partialV D r p|+
          |partialV D (fun q => Real.log (Ω q)) p| *|partialV D (partialV D r) p|+
          |partialV D r p| *|partialV D φ p|^2+
          2*|r p| *|partialV D φ p| *|partialV D (partialV D φ) p| := by
        have h₁ := abs_sub
          (partialV D (partialV D (fun q => Real.log (Ω q))) p*partialV D r p+
           partialV D (fun q => Real.log (Ω q)) p*partialV D (partialV D r) p-
           partialV D r p*(partialV D φ p)^2)
          (2*r p*partialV D φ p*partialV D (partialV D φ) p)
        have h₂ := abs_sub
          (partialV D (partialV D (fun q => Real.log (Ω q))) p*partialV D r p+
           partialV D (fun q => Real.log (Ω q)) p*partialV D (partialV D r) p)
          (partialV D r p*(partialV D φ p)^2)
        have h₃ := abs_add_le
          (partialV D (partialV D (fun q => Real.log (Ω q))) p*partialV D r p)
          (partialV D (fun q => Real.log (Ω q)) p*partialV D (partialV D r) p)
        simp only [abs_mul,abs_pow,show |(2:ℝ)|=2 by norm_num] at h₁ h₂ h₃
        linarith only [h₁,h₂,h₃]
      _ ≤ N*C+C*Q+C*C^2+2*C*C*N := by gcongr
      _ = T := by dsimp [T]; ring
  have h11 : |partialU D (partialV D r) p| ≤ R := by
    have he := (hs.2.2.2.2.2.2 p hp).2.1
    have he' : partialU D (partialV D r) p=Λ/2*Ω p*r p := by linarith
    rw [he',abs_mul,abs_mul,abs_div,show |(2:ℝ)|=2 by norm_num]
    calc
      _ ≤ |Λ|/2*C*C := by gcongr
      _ = R := by dsimp [R]; ring
  have h12 : |partialU D (partialV D (partialV D r)) p| ≤ S := by
    rw [BnChainB.bncdALG_radius_second hs hcl hp,abs_mul,abs_mul,
      abs_div,show |(2:ℝ)|=2 by norm_num]
    calc
      _ ≤ |Λ|/2*|Ω p| *(|r p| *|partialV D (fun q => Real.log (Ω q)) p|+|partialV D r p|) := by
        gcongr
        simpa only [abs_mul] using abs_add_le
          (r p*partialV D (fun q => Real.log (Ω q)) p) (partialV D r p)
      _ ≤ |Λ|/2*C*(C*C+C) := by gcongr
      _ = S := by dsimp [S]; ring
  interval_cases i
  · have hj : j ≤ 3 := by omega
    interval_cases j
    · exact hr.trans hCK
    · exact hrv.trans hCK
    · exact h2.trans hQK
    · exact h3.trans hTK
  · have hj : j ≤ 2 := by omega
    interval_cases j
    · exact hru.trans hCK
    · exact h11.trans hRK
    · exact h12.trans hSK

end CriticalCollapse.BnChainC
