module

public import CriticalCollapse.Proofs.P51x289.Geometry
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P51E3-H11, intermediate (P51-E3-ROWS L232–253): propagate
an initial logarithmic u-slope through the lapse wave equation. The only
bounds used are the source base rows H2, H3(j=1), H10. The proof uses
ContDiffOn and derivatives within the product throughout. -/
theorem lapse_u_bound {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {k : ℕ} {Λ T V_E u V x w C_B A : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hTE : T ≤ V_E) (hu : u ∈ I) (hV : V ∈ Icc 0 T)
    (hx : 0 < x) (hx1 : x ≤ 1) (hw : 0 ≤ w) (hB : 0 ≤ C_B) (_hA : 0 ≤ A)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ Icc 0 T) Ω2 r φ)
    (hUφ : ∀ t ∈ Icc 0 T, |partialU (I ×ˢ Icc 0 T) φ (u,t)| ≤ C_B*x^(-1:ℝ))
    (hVφ : ∀ t ∈ Icc 0 T, |partialV (I ×ˢ Icc 0 T) φ (u,t)| ≤ C_B*x^w)
    (hΩ : ∀ t ∈ Icc 0 T, Ω2 (u,t) ≤ C_B*x^(w-1))
    (htrace : |partialU (I ×ˢ Icc 0 T) (fun p => Real.log (Ω2 p)) (u,0)| ≤ A*x^(-1:ℝ)) :
    |partialU (I ×ˢ Icc 0 T) Ω2 (u,V)| ≤
      C_B*(A+V_E*(C_B^2+|Λ| *C_B/2))*x^(w-2) := by
  let D := I ×ˢ Icc 0 T
  let l := fun p => Real.log (Ω2 p)
  let g := fun t => partialU D l (u,t)
  let G := fun t => -(partialU D φ (u,t)*partialV D φ (u,t))+(Λ/2)*Ω2 (u,t)
  let M := C_B^2+|Λ| *C_B/2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hVE : 0 ≤ V_E := hT.le.trans hTE
  have hlog2 : ContDiffOn ℝ 2 l D :=
    (hs.2.2.1.of_le (by exact_mod_cast hs.1)).log
      (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hgc : ContDiffOn ℝ 1 (partialU D l) D := Calc.contDiffOn_partialU hs.2.1 hlog2
  have hint : (interior D).Nonempty := by
    rw [interior_prod_eq]
    exact (Calc.interior_nonempty_of_ordConnected hI hIn).prod
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr hT)
  have hconv : Convex ℝ D := hI.convex.prod (convex_Icc 0 T)
  have hcl : D ⊆ closure (interior D) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (G t) (Icc 0 T) t := by
    intro t ht
    have hp : (u,t) ∈ D := ⟨hu,ht⟩
    have hh := Calc.hasDerivWithinAt_slice_partialV hu
      (hgc.differentiableOn one_ne_zero (u,t) hp)
    have hswap := Calc.partialV_partialU_comm hs.2.1 hcl hlog2 hp
    have heq := (hs.2.2.2.2.2.2 (u,t) hp).2.2.1
    have he : partialV D (partialU D l) (u,t) = G t := by
      rw [hswap]
      dsimp only [G,l] at *
      linarith
    rwa [he] at hh
  have hG : ∀ t ∈ Icc 0 T, |G t| ≤ M*x^(w-1) := by
    intro t ht
    have hprod : |partialU D φ (u,t)*partialV D φ (u,t)| ≤ C_B^2*x^(w-1) := by
      calc
        _ = |partialU D φ (u,t)| *|partialV D φ (u,t)| := abs_mul _ _
        _ ≤ (C_B*x^(-1:ℝ))*(C_B*x^w) :=
          mul_le_mul (hUφ t ht) (hVφ t ht) (abs_nonneg _) (by positivity)
        _ = C_B^2*x^(w-1) := by
          rw [show w-1 = (-1:ℝ)+w by ring,Real.rpow_add hx]
          ring
    have hpot : |(Λ/2)*Ω2 (u,t)| ≤ (|Λ| *C_B/2)*x^(w-1) := by
      rw [abs_mul,abs_div,abs_of_pos (hs.2.2.2.2.2.1 (u,t) ⟨hu,ht⟩)]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hh := mul_le_mul_of_nonneg_left (hΩ t ht) (show 0 ≤ |Λ|/2 by positivity)
      nlinarith
    calc
      |G t| ≤ |partialU D φ (u,t)*partialV D φ (u,t)|+|(Λ/2)*Ω2 (u,t)| := by
        dsimp [G]; simpa only [abs_neg] using abs_add_le
          (-(partialU D φ (u,t)*partialV D φ (u,t))) ((Λ/2)*Ω2 (u,t))
      _ ≤ M*x^(w-1) := by dsimp [M]; linarith
  have hvariation := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hG t ht)
    (convex_Icc 0 T) (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩) hV
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1] at hvariation
  have hpower : x^(w-1) ≤ x^(-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hslope : |g V| ≤ (A+V_E*M)*x^(-1:ℝ) := by
    have hV0 := hV.1
    have hVle := hV.2.trans hTE
    have hm := mul_le_mul hpower hVle hV0 (Real.rpow_nonneg hx.le (-1))
    have hm' := mul_le_mul_of_nonneg_left hm hM
    have ht := abs_add_le (g V-g 0) (g 0)
    have hz : |g 0| ≤ A*x^(-1:ℝ) := htrace
    have he : g V-g 0+g 0 = g V := by ring
    rw [he] at ht
    nlinarith
  have hp : (u,V) ∈ D := ⟨hu,hV⟩
  have hlog := GT03.partialU_log (hs.2.1 _ hp)
    (hs.2.2.1.differentiableOn (by norm_cast; have := hs.1; omega) _ hp)
    (hs.2.2.2.2.2.1 _ hp).ne'
  have hidentity : partialU D Ω2 (u,V) = Ω2 (u,V)*g V := by
    dsimp [g,l]
    rw [hlog]
    field_simp [(hs.2.2.2.2.2.1 _ hp).ne']
    rfl
  rw [hidentity,abs_mul,abs_of_pos (hs.2.2.2.2.2.1 _ hp)]
  calc
    _ ≤ (C_B*x^(w-1))*((A+V_E*M)*x^(-1:ℝ)) :=
      mul_le_mul (hΩ V hV) hslope (abs_nonneg _) (by positivity)
    _ = C_B*(A+V_E*(C_B^2+|Λ| *C_B/2))*x^(w-2) := by
      rw [show w-2 = (w-1)+(-1:ℝ) by ring,Real.rpow_add hx]
      dsimp [M]
      ring

/-- Graph node P51E3-H11, tangential E1-prime step (P51-E3-ROWS L232–244):
order-zero agreement on a characteristic edge implies equality of its
classical tangential derivatives, each computed in its own domain. -/
theorem partialU_trace_eq {I : Set ℝ} {D E : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {u V : ℝ}
    (hI : UniqueDiffOn ℝ I) (hu : u ∈ I)
    (hD : ∀ s ∈ I, (s,V) ∈ D) (hE : ∀ s ∈ I, (s,V) ∈ E)
    (hf : DifferentiableWithinAt ℝ f D (u,V))
    (hg : DifferentiableWithinAt ℝ g E (u,V))
    (he : ∀ s ∈ I, f (s,V) = g (s,V)) : partialU D f (u,V) = partialU E g (u,V) := by
  have hline : HasDerivWithinAt (fun s : ℝ => (s,V)) (1,0) I u :=
    (hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I V)
  have hfd := hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hline hD
  have hgd := hg.hasFDerivWithinAt.comp_hasDerivWithinAt u hline hE
  have hfv := hfd.derivWithin (hI u hu)
  have hgv := hgd.derivWithin (hI u hu)
  calc
    partialU D f (u,V) = derivWithin (fun s => f (s,V)) I u := hfv.symm
    _ = derivWithin (fun s => g (s,V)) I u := derivWithin_congr he (he u hu)
    _ = partialU E g (u,V) := hgv

/-- Graph node P51E3-H11, initial-logarithmic-slope estimate
(P51-E3-ROWS L245–250): H10 and H11 imply the CH-squared logarithmic bound. -/
theorem log_slope_bound {Ω dΩ C x w : ℝ} (hΩ : 0 < Ω) (hC : 0 < C) (hx : 0 < x)
    (hlo : C⁻¹*x^(w-1) ≤ Ω) (hdu : |dΩ| ≤ C*x^(w-2)) :
    |Ω⁻¹*dΩ| ≤ C^2*x^(-1:ℝ) := by
  rw [abs_mul,abs_inv,abs_of_pos hΩ]
  rw [show Ω⁻¹*|dΩ| = |dΩ|/Ω by ring]
  apply (div_le_iff₀ hΩ).2
  have he : (C^2*x^(-1:ℝ))*(C⁻¹*x^(w-1)) = C*x^(w-2) := by
    rw [show w-2 = (-1:ℝ)+(w-1) by ring,Real.rpow_add hx]
    field_simp
  have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ C^2*x^(-1:ℝ) by positivity)
  rw [he] at hh
  exact hdu.trans hh

end CriticalCollapse.P51x289
