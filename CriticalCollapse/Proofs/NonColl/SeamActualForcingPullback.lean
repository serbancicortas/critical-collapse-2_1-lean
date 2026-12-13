module

public import CriticalCollapse.Proofs.NonColl.SeamPhysicalForcingPullback
public import CriticalCollapse.Proofs.NonColl.SeamPhysicalChartJacobian
public import CriticalCollapse.Proofs.NonColl.SeamPhysicalMajorantTransfer
public import CriticalCollapse.Proofs.NonColl.SeamCorrectedSideRestriction

@[expose] public section

namespace CriticalCollapse.NonColl

open Set EpsChainB RrChainB DoubleNull

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
For a physical open side and the corrected image read with the global
inverse, the four commuted physical sources are the stated
polynomials in the corrected sources. Their coefficients are bounded
on the closed smooth outgoing coordinate interval, up to the seam. -/
theorem seamC3S1_forcingOnCorrectedSide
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
    let J := Icc (negativePowerChart β⁻¹ l) (negativePowerChart β⁻¹ h)
    let g := χ ∘ P
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    let T := F '' S
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart β⁻¹ (inv q.2))
    let R := r ∘ back
    let Φ := φ ∘ back
    let O := fun q => Ω (back q)/(β*(-(back q).2)^(β-1))*Real.exp (-H (inv q.2))
    let j := derivWithin g J
    let j₁ := derivWithin j J
    let j₂ := derivWithin j₁ J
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
    ∃ C ≥ 0, ∀ p ∈ S,
      (g₂ p = j p.2^2 * G₂ (F p) + j₁ p.2 * G₁ (F p) ∧
        l₂ p = j p.2^2 * L₂ (F p) + j₁ p.2 * L₁ (F p) ∧
        g₃ p = j p.2^3 * G₃ (F p) + 3*j p.2*j₁ p.2 * G₂ (F p) + j₂ p.2 * G₁ (F p) ∧
        l₃ p = j p.2^3 * L₃ (F p) + 3*j p.2*j₁ p.2 * L₂ (F p) + j₂ p.2 * L₁ (F p)) ∧
      ∀ K ≥ 0, |G₁ (F p)| ≤ K → |L₁ (F p)| ≤ K →
        |G₂ (F p)| ≤ K → |L₂ (F p)| ≤ K → |G₃ (F p)| ≤ K → |L₃ (F p)| ≤ K →
        |g₂ p| ≤ (C^2+C)*K ∧ |l₂ p| ≤ (C^2+C)*K ∧
        |g₃ p| ≤ (C^3+3*C^2+C)*K ∧ |l₃ p| ≤ (C^3+3*C^2+C)*K := by
  intro P χ inv J g F T back R Φ O j j₁ j₂ v V u U M N m n G₁ G₂ G₃ L₁ L₂ L₃ g₂ l₂ g₃ l₃
  have hNt : (Icc l h).Nontrivial := ⟨l,⟨le_rfl,hlh.le⟩,h,⟨hlh.le,le_rfl⟩,hlh.ne⟩
  obtain ⟨hCorr,hBack⟩ := seamC3S1_correctedSideRestriction hab hβ hH hI
    ordConnected_Icc hNt hSmooth hNeg hMap hSol
  obtain ⟨hJU,hg,_,_,hMem,hJac,C,hC,hBound⟩ :=
    seamC3S1_physicalChartJacobian hβ hb hlh hI hH hSmooth
  have hJmap : MapsTo Prod.snd S J := fun p hp => hMem p.2 (hNeg p hp) (hMap p hp)
  have hF : MapsTo F S T := fun p hp => mem_image_of_mem F hp
  have hRadius : EqOn r (R ∘ F) S := fun p hp => (congrArg r (hBack p hp)).symm
  have hScalar : EqOn φ (Φ ∘ F) S := fun p hp => (congrArg φ (hBack p hp)).symm
  have hLapse : EqOn Ω (fun p => j p.2*O (F p)) S := by
    intro p hp
    have hBackp : back (F p) = p := hBack p hp
    have hInv : inv (F p).2 = P p.2 :=
      (rrF1ChDef_diffeomorphism hab 1 hH).leftInvOn (hI (hMap p hp))
    have hj : j p.2 = (β*(-p.2)^(β-1))*Real.exp (H (P p.2)) := hJac p.2 (hJmap hp)
    change Ω p = j p.2 * (Ω (back (F p))/(β*(-(back (F p)).2)^(β-1)) *
      Real.exp (-H (inv (F p).2)))
    rw [hj,hBackp,hInv,Real.exp_neg]
    have hPow : (-p.2)^(β-1) ≠ 0 :=
      (Real.rpow_pos_of_pos (neg_pos.mpr (hNeg p hp)) _).ne'
    field_simp [hβ.ne',hPow,Real.exp_ne_zero]
  have hCorr' : IsDoubleNullSolution 3 Λ T O R Φ := hCorr
  have hR : ContDiffOn ℝ 3 R T := hCorr'.2.2.2.1.of_le (by norm_num)
  have hPull := seamC3S1_physicalForcingPullback (Λ := Λ) hSol.2.1 hCorr'.2.1
    hJU hg hJmap hR hCorr'.2.2.2.2.1 hCorr'.2.2.1 hF hRadius hScalar hLapse
  refine ⟨C,hC,fun p hp => ⟨hPull p hp,?_⟩⟩
  intro K hK hG₁ hL₁ hG₂ hL₂ hG₃ hL₃
  obtain ⟨hj,hj₁,hj₂⟩ := hBound p.2 (hJmap hp)
  obtain ⟨eG₂,eL₂,eG₃,eL₃⟩ := hPull p hp
  have hg₂ : g₂ p = _ := eG₂
  have hl₂ : l₂ p = _ := eL₂
  have hg₃ : g₃ p = _ := eG₃
  have hl₃ : l₃ p = _ := eL₃
  rw [hg₂,hl₂,hg₃,hl₃]
  obtain ⟨s₂,s₃⟩ := seamC3S1_physicalSourceMajorant hC hK hj hj₁ hj₂ hG₁ hG₂ hG₃
  obtain ⟨l₂',l₃'⟩ := seamC3S1_physicalSourceMajorant hC hK hj hj₁ hj₂ hL₁ hL₂ hL₃
  exact ⟨s₂,l₂',s₃,l₃'⟩

end CriticalCollapse.NonColl
