module

public import CriticalCollapse.Proofs.RrChainB.TruncatedIntegration

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
the source wave equation gives exactly the good-sign density identity. -/
theorem rr63C_energyAlgebra {r A B p q F M : ℝ} (hr : r ≠ 0)
    (hw : 2*r*M+q*A+p*B = F) :
    (2*B*M-2*A*M)+(A-B)^2/(2*r) =
      (A-B)*((q+1/2)*A+(p-1/2)*B-F)/r := by
  apply (eq_div_iff hr).2
  field_simp [hr]
  linear_combination -2*(A-B)*hw

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
Young's inequality retains the exact source factor two in the cubic error
and factor one in the forcing square. -/
theorem rr63C_energyCoercivity {r A B p q F J : ℝ} (hr : 0 < r)
    (hj : J+(A-B)^2/(2*r) = (A-B)*(q*A+p*B-F)/r) :
    J ≤ 2*(|p|+|q|)*(A^2+B^2)/r+F^2/r := by
  have hAB : |(A-B)*A| ≤ 2*(A^2+B^2) := by
    calc
      _ = |A-B| * |A| := abs_mul _ _
      _ ≤ (|A|+|B|)*|A| := mul_le_mul_of_nonneg_right (abs_sub A B) (abs_nonneg _)
      _ ≤ _ := by nlinarith [sq_abs A,sq_abs B,sq_nonneg (|A|-|B|)]
  have hBA : |(A-B)*B| ≤ 2*(A^2+B^2) := by
    calc
      _ = |A-B| * |B| := abs_mul _ _
      _ ≤ (|A|+|B|)*|B| := mul_le_mul_of_nonneg_right (abs_sub A B) (abs_nonneg _)
      _ ≤ _ := by nlinarith [sq_abs A,sq_abs B,sq_nonneg (|A|-|B|)]
  have hq : (A-B)*q*A ≤ 2*|q| * (A^2+B^2) := by
    calc
      _ ≤ |(A-B)*q*A| := le_abs_self _
      _ = |q| * |(A-B)*A| := by rw [abs_mul,abs_mul,abs_mul]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hAB (abs_nonneg q)]
  have hp : (A-B)*p*B ≤ 2*|p| * (A^2+B^2) := by
    calc
      _ ≤ |(A-B)*p*B| := le_abs_self _
      _ = |p| * |(A-B)*B| := by rw [abs_mul,abs_mul,abs_mul]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hBA (abs_nonneg p)]
  have hF : -(A-B)*F ≤ (A-B)^2/4+F^2 := by nlinarith [sq_nonneg (A-B+2*F)]
  have hmul := (eq_div_iff hr.ne').mp hj
  have hgood : ((A-B)^2/(2*r))*r = (A-B)^2/2 := by field_simp
  rw [← add_div]
  apply (le_div_iff₀ hr).2
  nlinarith only [hmul,hgood,hq,hp,hF,sq_nonneg (A-B)]

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
the coercive identity concerns the actual within-domain energy divergence,
not formally supplied jet variables. -/
theorem rr63C_energyDensity {D : Set (ℝ × ℝ)} {f r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {z : ℝ × ℝ} (hz : z ∈ D) (hzi : z ∈ closure (interior D))
    (hr : 0 < r z)
    (hw : 2*r z*partialU D (partialV D f) z+
      partialU D r z*partialV D f z+partialV D r z*partialU D f z = F z) :
    partialV D (fun q => (partialU D f q)^2) z-
        partialU D (fun q => (partialV D f q)^2) z ≤
      2*(|partialV D r z-1/2|+|partialU D r z+1/2|)*
        ((partialV D f z)^2+(partialU D f z)^2)/r z+(F z)^2/r z := by
  rw [partialV_sq (hD z hz) (differentiableWithinAt_partialU hf hD hz),
    partialU_sq (hD z hz) (differentiableWithinAt_partialV hf hD hz),
    ← partialU_partialV_comm hf hD hz hzi]
  apply rr63C_energyCoercivity hr
  exact rr63C_energyAlgebra hr.ne' hw

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
a continuous pointwise divergence majorant integrates on the actual
truncated triangle, with all source integrability proved inside the lemma. -/
theorem rr63C_energyMajorant {D : Set (ℝ × ℝ)} {u v uE : ℝ}
    {f G : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hc : ∀ s ∈ Icc u (min v uE),
      partialU D f (s,s) = 0 ∧ partialV D f (s,s) = 0)
    (hcone : ∀ t ∈ Icc uE v, partialV D f (uE,t) = 0)
    (hG : ContinuousOn G (deltaTriangle uE (u,v)))
    (hpoint : ∀ z ∈ deltaTriangle uE (u,v),
      partialV D (fun q => (partialU D f q)^2) z-
        partialU D (fun q => (partialV D f q)^2) z ≤ G z) :
    deltaEnergy D f uE (u,v) ≤ ∫ s in u..min v uE, ∫ t in s..v, G (s,t) := by
  let J := fun z => partialV D (fun q => (partialU D f q)^2) z-
    partialU D (fun q => (partialV D f q)^2) z
  have hA : ContDiffOn ℝ 1 (fun q => (partialU D f q)^2) D :=
    (contDiffOn_partialU (n := 1) hf hD).pow 2
  have hB : ContDiffOn ℝ 1 (fun q => (partialV D f q)^2) D :=
    (contDiffOn_partialV (n := 1) hf hD).pow 2
  have hJ : ContinuousOn J (deltaTriangle uE (u,v)) :=
    (((contDiffOn_partialV (n := 0) hA hD).continuousOn).sub
      ((contDiffOn_partialU (n := 0) hB hD).continuousOn)).mono hsub
  rw [rr63C_truncatedEnergyDivergence hD hf huv huE hsub hc hcone]
  apply intervalIntegral.integral_mono_on (le_min huv huE)
    (rr63C_truncatedIntegrable huv huE hJ) (rr63C_truncatedIntegrable huv huE hG)
  intro s hs
  have hm : MapsTo (fun t : ℝ => (s,t)) (Icc s v) (deltaTriangle uE (u,v)) :=
    fun _ ht => ⟨hs.1,hs.2.trans (min_le_right _ _),ht.1,ht.2⟩
  exact intervalIntegral.integral_mono_on (hs.2.trans (min_le_left _ _))
    ((hJ.comp (by fun_prop) hm).intervalIntegrable_of_Icc (hs.2.trans (min_le_left _ _)))
    ((hG.comp (by fun_prop) hm).intervalIntegrable_of_Icc (hs.2.trans (min_le_left _ _)))
    (fun t ht => hpoint (s,t) (hm ht))

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3 (E), RR-63D-C2 §2.5):
the source wave equation, zero boundary jets and coefficient/forcing
majorants imply the integrated energy inequality. Mixed partial symmetry,
the good sign, Young's inequality, integrability and degenerate triangles
are discharged here. L and G are analytic coefficient/source majorants,
not assumptions of an energy estimate. -/
theorem rr63C_truncatedEnergyInequality {D : Set (ℝ × ℝ)} {u v uE L : ℝ}
    {f r F G : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hc : ∀ s ∈ Icc u (min v uE),
      partialU D f (s,s) = 0 ∧ partialV D f (s,s) = 0)
    (hcone : ∀ t ∈ Icc uE v, partialV D f (uE,t) = 0)
    (hw : ∀ z ∈ deltaTriangle uE (u,v),
      2*r z*partialU D (partialV D f) z+
        partialU D r z*partialV D f z+partialV D r z*partialU D f z = F z)
    (hr : ∀ z ∈ deltaTriangle uE (u,v), z.1 < z.2 → 0 < r z)
    (hL : ∀ z ∈ deltaTriangle uE (u,v), z.1 < z.2 →
      2*(|partialV D r z-1/2|+|partialU D r z+1/2|)/r z ≤ L)
    (hG : ContinuousOn G (deltaTriangle uE (u,v)))
    (hG0 : ∀ z ∈ deltaTriangle uE (u,v), 0 ≤ G z)
    (hF : ∀ z ∈ deltaTriangle uE (u,v), z.1 < z.2 → (F z)^2/r z ≤ G z) :
    deltaEnergy D f uE (u,v) ≤
      ∫ s in u..min v uE, ∫ t in s..v,
        (L*((partialV D f (s,t))^2+(partialU D f (s,t))^2)+G (s,t)) := by
  by_cases hnd : u < min v uE
  · apply rr63C_energyMajorant hD hf huv huE hsub hc hcone
      (G := fun z => L*((partialV D f z)^2+(partialU D f z)^2)+G z)
    · exact ((((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).add
        ((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2)).const_mul L).mono hsub |>.add hG
    intro z hz
    by_cases hlt : z.1 < z.2
    · have H := rr63C_energyDensity hD hf (hsub hz)
        (closure_mono (interior_mono hsub) (rr63C_triangleAccumulation hnd hz))
        (hr z hz hlt) (hw z hz)
      calc
        _ ≤ _ := H
        _ = (2*(|partialV D r z-1/2|+|partialU D r z+1/2|)/r z)*
            ((partialV D f z)^2+(partialU D f z)^2)+(F z)^2/r z := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (hL z hz hlt) (by positivity)) (hF z hz hlt)
    · have heq : z.1 = z.2 := le_antisymm hz.2.2.1 (not_lt.mp hlt)
      have hs : z.1 ∈ Icc u (min v uE) :=
        ⟨hz.1,le_min (hz.2.2.1.trans hz.2.2.2) hz.2.1⟩
      have hpt : z = (z.1,z.1) := Prod.ext rfl heq.symm
      have hU : partialU D f z = 0 := hpt ▸ (hc z.1 hs).1
      have hV : partialV D f z = 0 := hpt ▸ (hc z.1 hs).2
      rw [partialV_sq (hD _ (hsub hz)) (differentiableWithinAt_partialU hf hD (hsub hz)),
        partialU_sq (hD _ (hsub hz)) (differentiableWithinAt_partialV hf hD (hsub hz)),hU,hV]
      simpa using hG0 z hz
  · have hm : min v uE = u := le_antisymm (not_lt.mp hnd) (le_min huv huE)
    rw [rr63C_truncatedEnergyDivergence hD hf huv huE hsub hc hcone,hm]
    simp only [intervalIntegral.integral_same,le_refl]

end CriticalCollapse.RrChainB
