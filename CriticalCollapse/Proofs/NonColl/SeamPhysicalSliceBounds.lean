module

public import CriticalCollapse.Proofs.NonColl.SeamActualForcingPullback
public import CriticalCollapse.Proofs.NonColl.SeamMovingMajorant

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory EpsChainB RrChainB

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, domination on actual slices).
The physical and corrected charts have the same incoming coordinate.
Consequently a common bound for the corrected active-slice indicators
and first-order sources bounds the four physical active-slice indicators
on the very same integration interval. -/
theorem seamC3S1_physicalSliceDominators
    {a b l h β Λ : ℝ} {H : ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hβ : 0 < β) (hb : b < 0) (hlh : l < h)
    (hH : ContDiffOn ℝ 1 H (Icc a b)) (hI : Icc l h ⊆ Icc a b)
    (hSmooth : ContDiffOn ℝ 3 H (Icc l h))
    (hNeg : ∀ p ∈ S, p.2 < 0)
    (hMap : ∀ p ∈ S, negativePowerChart β p.2 ∈ Icc l h)
    (hSol : IsDoubleNullSolution 3 Λ S Ω r φ) :
    let P := negativePowerChart β
    let χ := renormalizedV H b
    let inv := Function.invFunOn χ (Icc a b)
    let g := χ ∘ P
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    let T := F '' S
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart β⁻¹ (inv q.2))
    let R := r ∘ back
    let Φ := φ ∘ back
    let O := fun q => Ω (back q)/(β*(-(back q).2)^(β-1))*Real.exp (-H (inv q.2))
    let v := partialV S
    let V := partialV T
    let u := partialU S
    let U := partialU T
    let M := U (V Φ)
    let N := U (V R)
    let m := u (v φ)
    let n := u (v r)
    let G₁ := fun q => -(V R q * U Φ q) / (2 * Real.sqrt (R q))
    let G₂ := fun q => (-3*V R q*M q - N q*V Φ q - V (V R) q*U Φ q) /
      (2 * Real.sqrt (R q))
    let G₃ := fun q => (-5*V R q*V M q - 4*V (V R) q*M q - 2*N q*V (V Φ) q -
      V N q*V Φ q - V (V (V R)) q*U Φ q) / (2 * Real.sqrt (R q))
    let L₁ := fun q => -(U Φ q*V Φ q) + Λ/2*O q
    let L₂ := fun q => -(U Φ q*V (V Φ) q + M q*V Φ q) + Λ/2*V O q
    let L₃ := fun q => -(U Φ q*V (V (V Φ)) q + 2*M q*V (V Φ) q +
      V M q*V Φ q) + Λ/2*V (V O) q
    let g₂ := fun p => (-3*v r p*m p - n p*v φ p - v (v r) p*u φ p) / (2 * Real.sqrt (r p))
    let l₂ := fun p => -(u φ p*v (v φ) p + m p*v φ p) + Λ/2*v Ω p
    let g₃ := fun p => (-5*v r p*v m p - 4*v (v r) p*m p - 2*n p*v (v φ) p -
      v n p*v φ p - v (v (v r)) p*u φ p) / (2 * Real.sqrt (r p))
    let l₃ := fun p => -(u φ p*v (v (v φ)) p + 2*m p*v (v φ) p + v m p*v φ p) + Λ/2*v (v Ω) p
    ∀ K₁ K : ℝ, 0 ≤ K₁ → 0 ≤ K →
    (∀ q ∈ T, |G₁ q| ≤ K₁ ∧ |L₁ q| ≤ K₁) →
    (∀ x y w : ℝ, (∀ s ∈ Ioc x y, (s,w) ∈ T) → ∀ s : ℝ,
      ‖(Ioc x y).indicator (fun t => G₂ (t,w)) s‖ ≤ K ∧
      ‖(Ioc x y).indicator (fun t => L₂ (t,w)) s‖ ≤ K ∧
      ‖(Ioc x y).indicator (fun t => G₃ (t,w)) s‖ ≤ K ∧
      ‖(Ioc x y).indicator (fun t => L₃ (t,w)) s‖ ≤ K) →
    ∃ C ≥ 0, (∀ x y : ℝ, IntervalIntegrable (fun _ : ℝ => C) volume x y) ∧
    ∀ x y w : ℝ, (∀ s ∈ Ioc x y, (s,w) ∈ S) → ∀ s : ℝ,
      ‖(Ioc x y).indicator (fun t => g₂ (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => l₂ (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => g₃ (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => l₃ (t,w)) s‖ ≤ C := by
  intro P χ inv g F T back R Φ O v V u U M N m n G₁ G₂ G₃ L₁ L₂ L₃ g₂ l₂ g₃ l₃
  intro K₁ K hK₁ hK hFirst hCorrected
  obtain ⟨J,hJ,hPull⟩ := seamC3S1_forcingOnCorrectedSide hab hβ hb hlh hH hI hSmooth hNeg hMap hSol
  let B := max K₁ K
  let C := max ((J^2+J)*B) ((J^3+3*J^2+J)*B)
  have hB : 0 ≤ B := hK₁.trans (le_max_left _ _)
  have hC : 0 ≤ C := (show 0 ≤ (J^2+J)*B by positivity).trans (le_max_left _ _)
  refine ⟨C,hC,fun _ _ => intervalIntegrable_const,?_⟩
  intro x y w hSlice s
  by_cases hs : s ∈ Ioc x y
  · have hp := hSlice s hs
    have hImage : ∀ t ∈ Ioc x y, (t,g w) ∈ T :=
      fun t ht => mem_image_of_mem F (hSlice t ht)
    obtain ⟨hg₂,hl₂,hg₃,hl₃⟩ := hCorrected x y (g w) hImage s
    simp only [indicator_of_mem hs, Real.norm_eq_abs] at hg₂ hl₂ hg₃ hl₃ ⊢
    obtain ⟨hg₁,hl₁⟩ := hFirst (F (s,w)) (mem_image_of_mem F hp)
    obtain ⟨h₂,k₂,h₃,k₃⟩ := (hPull (s,w) hp).2 B hB
      (hg₁.trans (le_max_left _ _)) (hl₁.trans (le_max_left _ _))
      (hg₂.trans (le_max_right _ _)) (hl₂.trans (le_max_right _ _))
      (hg₃.trans (le_max_right _ _)) (hl₃.trans (le_max_right _ _))
    exact ⟨h₂.trans (le_max_left _ _),k₂.trans (le_max_left _ _),
      h₃.trans (le_max_right _ _),k₃.trans (le_max_right _ _)⟩
  · simp only [indicator_of_notMem hs, norm_zero]
    exact ⟨hC,hC,hC,hC⟩

end CriticalCollapse.NonColl
