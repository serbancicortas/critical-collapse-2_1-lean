module

public import CriticalCollapse.Proofs.P66ExtA.IncomingStripAsymptotics

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set
set_option autoImplicit false

/-- P66-B, P66-CLOSE §5.2 and STRIP2-CLOSE §3.2. At the matching label,
the strip-width comparison implies precisely the integrated weight
needed for the ( |w|^{2n-1} ) part of the radius slope. -/
theorem incomingRadius_integrated_width {n : ℕ} (hn : 4 ≤ n)
    {lo q K T : ℝ} (hlo : lo < 0) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hWidth : |lo| ≤ K*T^((q+2)/(2*(n : ℝ)))) :
    (-lo)^(2*(n : ℝ)-1+1) ≤ K^(2*(n : ℝ))*T^(q+2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (2*(n : ℝ)) ≠ 0 := by linarith
  rw [show 2*(n : ℝ)-1+1 = 2*(n : ℝ) by ring, ← abs_of_neg hlo]
  calc
    _ ≤ (K*T^((q+2)/(2*(n : ℝ))))^(2*(n : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg _) hWidth (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK (Real.rpow_nonneg hT _), ← Real.rpow_mul hT]
      rw [div_mul_cancel₀ _ hm]

/-- P66-B, P66-CLOSE §5.2. A change in the outgoing coordinate leaves
the lower-edge tangential derivative equal to the derivative of the
same closed incoming trace. -/
theorem incomingRadius_lowerTrace_partialU
    {a b l₁ l₂ h₁ h₂ : ℝ} (hab : a < b)
    (hl₁ : l₁ ≤ h₁) (hl₂ : l₂ ≤ h₂) {r₁ r₂ : ℝ × ℝ → ℝ}
    (hr₁ : DifferentiableOn ℝ r₁ (Icc a b ×ˢ Icc l₁ h₁))
    (hr₂ : DifferentiableOn ℝ r₂ (Icc a b ×ˢ Icc l₂ h₂))
    (hTrace : EqOn (fun u => r₁ (u,h₁)) (fun u => r₂ (u,l₂)) (Icc a b)) :
    ∀ u ∈ Icc a b, partialU (Icc a b ×ˢ Icc l₁ h₁) r₁ (u,h₁) =
      partialU (Icc a b ×ˢ Icc l₂ h₂) r₂ (u,l₂) := by
  intro u hu
  have hD₁ := Calc.hasDerivWithinAt_slice_partialU
    (show h₁ ∈ Icc l₁ h₁ from ⟨hl₁,le_rfl⟩) (hr₁ (u,h₁) ⟨hu,hl₁,le_rfl⟩)
  have hD₂ := Calc.hasDerivWithinAt_slice_partialU
    (show l₂ ∈ Icc l₂ h₂ from ⟨le_rfl,hl₂⟩) (hr₂ (u,l₂) ⟨hu,le_rfl,hl₂⟩)
  exact ((hD₁.congr hTrace.symm (hTrace hu).symm).derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
    (hD₂.derivWithin (uniqueDiffOn_Icc hab u hu))

/-- P66-B, P66-CLOSE §5.2. The incoming radius and scalar bounds used
by P52P follow from the matching trace and the second-strip transport.
The closed-strip radius is positive by its lower-edge radius bound and
the sign of its outgoing derivative. -/
theorem incomingRadius_asymptotics_from_matched_trace
    {n : ℕ} (hn : 4 ≤ n) {a lo Λ q A₀ B K ε : ℝ}
    (hε : ε ∈ Ioc 0 1) (ha : a < Elem.uEps ε) (hla : |a| ≤ 1)
    (hlo : lo < 0) (hwidth : |lo| ≤ 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hWidth : |lo| ≤ K*|Elem.uEps ε|^((q+2)/(2*(n : ℝ))))
    {Ω r φ : ℝ × ℝ → ℝ} {rBelow : ℝ → ℝ} :
    let b := Elem.uEps ε
    let I := Icc a b
    let D := I ×ˢ Icc lo 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, 0 ≤ partialV D r p ∧
      partialV D r p ≤ B*(|p.1|^(q+2)+|p.2|^(2*(n : ℝ)-1)) ∧
      Ω p ≤ B*|p.1|^q ∧ |partialU D φ p| ≤ B*|p.1|^(-1 : ℝ)) →
    (∀ u ∈ I, r (u,lo) = rBelow u) →
    (∀ u ∈ I,
      |rBelow u+u/2| ≤ A₀*|u|^((1-ε)^2*q+2) ∧
      |derivWithin rBelow I u+1/2| ≤ A₀*|u|^(2 : ℝ)) →
    let A := A₀*(4 : ℝ)^q
    let M := K^(2*(n : ℝ))
    let R := A+B*(1+M)
    let C := max B (max R (A+(|Λ|/2)*B*(R+1)))
    C*|a| ≤ 1/4 →
    (∀ p ∈ D, 0 < r p) ∧
    ∀ u ∈ I,
      |partialU D φ (u,0)| ≤ C*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ C*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ C*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4 := by
  intro b I D hSol hRows hTrace hBelow A M R C hSmall
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ 2*(n : ℝ)-1 := by linarith
  have hb := Elem.uEps_neg hε.1
  have hAC : A ≤ C := by
    have hAR : A ≤ R := by dsimp [R]; exact le_add_of_nonneg_right (by positivity)
    exact hAR.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hData (u : ℝ) (hu : u ∈ I) :
      |r (u,lo)+u/2| ≤ A₀*|u|^((1-ε)^2*q+2) ∧
      |partialU D r (u,lo)+1/2| ≤ A₀*|u|^(2 : ℝ) := by
    have hDerivative := Calc.hasDerivWithinAt_slice_partialU
      (show lo ∈ Icc lo (0 : ℝ) from ⟨le_rfl,hlo.le⟩)
      (hSol.2.2.2.1.differentiableOn (by norm_num) (u,lo) ⟨hu,le_rfl,hlo.le⟩)
    have hEq : derivWithin rBelow I u = partialU D r (u,lo) :=
      ((hDerivative.congr (fun x hx => (hTrace x hx).symm) (hTrace u hu).symm).derivWithin
        (uniqueDiffOn_Icc ha u hu))
    exact ⟨hTrace u hu ▸ (hBelow u hu).1, hEq ▸ (hBelow u hu).2⟩
  have hPos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < r p := by
    obtain ⟨u,v⟩ := p
    have hu : u ∈ I := hp.1
    have hu0 : u < 0 := hu.2.trans_lt hb
    have hU := abs_pos.mpr hu0.ne
    have hUa : |u| ≤ |a| := by rw [abs_of_neg hu0,abs_of_neg (ha.trans hb)]; linarith [hu.1]
    have hU1 := hUa.trans hla
    have hPower : |u|^(q+1) ≤ |u| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU hU1
        (by linarith [hq.1] : (1 : ℝ) ≤ q+1)
    have hLower : |u|/4 ≤ r (u,lo) := by
      have hErr := (hData u hu).1.trans (mul_le_mul_of_nonneg_left
        (incomingRadius_perturbed_weight hε hq.1 hu.2) hA₀)
      have hSmallU := (mul_le_mul hAC (hPower.trans hUa) (by positivity)
        (by positivity)).trans hSmall
      rw [show q+2 = q+1+1 by ring,Real.rpow_add hU,Real.rpow_one] at hErr
      have hErr' : |r (u,lo)+u/2| ≤ A*|u|^(q+1)*|u| :=
        hErr.trans_eq (by dsimp [A]; ring)
      have hQuarter := (neg_le_abs (r (u,lo)+u/2)).trans
        (hErr'.trans (mul_le_mul_of_nonneg_right hSmallU hU.le))
      rw [abs_of_neg hu0] at hQuarter ⊢
      linarith
    have hD (w : ℝ) (hw : w ∈ Icc lo (0 : ℝ)) :
        HasDerivWithinAt (fun t => r (u,t)) (partialV D r (u,w)) (Icc lo 0) w :=
      Calc.hasDerivWithinAt_slice_partialV hu
        (hSol.2.2.2.1.differentiableOn (by norm_num) (u,w) ⟨hu,hw⟩)
    have hMon := monotoneOn_of_deriv_nonneg (convex_Icc lo (0 : ℝ))
      (fun w hw => (hD w hw).continuousWithinAt)
      (fun w hw => ((hD w (interior_subset hw)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hw)).differentiableAt.differentiableWithinAt)
      (fun w hw => ((hD w (interior_subset hw)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hw)).deriv.symm ▸ (hRows (u,w) ⟨hu,interior_subset hw⟩).1)
    exact (div_pos hU (by norm_num : (0 : ℝ) < 4)).trans_le
      (hLower.trans (hMon ⟨le_rfl,hlo.le⟩ hp.2 hp.2.1))
  refine ⟨hPos, ?_⟩
  exact incomingRadius_asymptotics_from_perturbed_trace hε ha hlo hla
    (by simpa only [abs_of_neg hlo] using hwidth) hq hm hA₀ hB (by positivity)
    (incomingRadius_integrated_width hn hlo hK (abs_nonneg _) hWidth)
    hSol hPos (fun p hp => by
      obtain ⟨hSign,hSlope,hLapse,hScalar⟩ := hRows p hp
      rw [abs_of_nonneg hSign]
      exact ⟨hSlope,hLapse,hScalar⟩) hData hSmall

end CriticalCollapse.P66ExtA
