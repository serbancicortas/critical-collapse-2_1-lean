module

public import CriticalCollapse.Proofs.ExtOwnerB.ScalarCrossBounds
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceLapseSource
public import CriticalCollapse.Proofs.ExtOwnerB.RectangleLinear

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA2, bulk estimate
(P51-P52-IMPROVE section 4.3; source L2240–2244): integrate the
actual commuted lapse-source difference using A3d, A4d and D2. Both
scalar cross terms, the top allowed index and degenerate integration
rectangles are included. This is an analytic intermediate, with
projections of the source estimates as inputs. -/
theorem difference_lapse_bulk_bound {a₀ a ε T t u V Λ w χ η₂ η₃ η₄ P Q C_D : ℝ}
    {k i : ℕ} {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha₀ : a₀ < -ε) (ha₀1 : |a₀| ≤ 1) (hT : 0 < T)
    (ha : a ∈ Icc a₀ (-ε)) (ht : t ∈ Icc 0 T)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 t)
    (hw : 1 ≤ w) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃) (hη₄ : 0 < η₄)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hCD : 0 ≤ C_D) (hi : i ≤ k-1)
    (hsδ : IsDoubleNullSolution k Λ (Icc a₀ (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hsε : IsDoubleNullSolution k Λ (Icc a₀ (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a₀ (-ε) ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a₀ (-ε) ×ˢ Icc 0 T, 0 < rε p)
    (hdu : ∀ s ∈ Icc a (-ε), ∀ v ∈ Icc 0 t, ∀ j ≤ k-1,
      |partialU (Icc a₀ (-ε) ×ˢ Icc 0 T)
        ((partialV (Icc a₀ (-ε) ×ˢ Icc 0 T))^[j] φδ) (s,v)| ≤ Q*|s|^((j:ℝ)*w-1))
    (hpure : ∀ s ∈ Icc a (-ε), ∀ v ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc a₀ (-ε) ×ˢ Icc 0 T))^[j] φε) (s,v)| ≤ P*|s|^((j:ℝ)*w))
    (hA3 : ∀ v ∈ Icc 0 t, ∀ j ≤ k-1,
      P51x289.incomingDifferenceEnergy (Icc a₀ (-ε) ×ˢ Icc 0 T) (fun p => φδ p-φε p) a₀ ε j u v ≤
        ε^(2*χ)*v^2*|u|^(2*(j:ℝ)*w+2*η₃))
    (hA4 : ∀ s ∈ Icc a (-ε), ∀ j ≤ k-1,
      P51x289.outgoingDifferenceEnergy (Icc a₀ (-ε) ×ˢ Icc 0 T) (fun p => φδ p-φε p) ε j s V ≤
        ε^(2*χ)*V^2*|s|^(2*(j:ℝ)*w+2*η₄))
    (hD2 : ∀ s ∈ Icc a (-ε), ∀ v ∈ Icc 0 t,
      |((partialV (Icc a₀ (-ε) ×ˢ Icc 0 T))^[i] (fun p => Ωδ p-Ωε p)) (s,v)| ≤
        C_D*ε^χ*v*|s|^((i:ℝ)*w+(w-1)+η₂)) :
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
    |∫ s in u..(-ε), ∫ v in 0..V,
      ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωδ φδ)) (s,v)-
        ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωε φε)) (s,v)| ≤
    ((2:ℝ)^i*(Q/η₄+P)+|Λ|/2*C_D)*ε^χ*
      (V^2*|u|^(((i:ℝ)+1)*w)+V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) := by
  dsimp only
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let R := Icc u (-ε) ×ˢ Icc 0 V
  let Φ := fun p => φδ p-φε p
  let O := ((partialV D)^[i] (fun p => Ωδ p-Ωε p))
  let X := fun p => ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωδ φδ)) p-
    ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωε φε)) p
  let f := fun j p => partialU D ((partialV D)^[j] φδ) p*((partialV D)^[i-j+1] Φ) p
  let g := fun j p => ((partialV D)^[i-j+1] φε) p*partialU D ((partialV D)^[j] Φ) p
  have hk := hsδ.1
  have hD := hsδ.2.1
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hR : R ⊆ D := fun p hp => ⟨⟨ha.1.trans (hu.1.trans hp.1.1),hp.1.2⟩,
    hp.2.1,hp.2.2.trans (hV.2.trans ht.2)⟩
  have hRQ : R ⊆ Icc a (-ε) ×ˢ Icc 0 t := fun p hp =>
    ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hnormal (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ k F D) (j : ℕ) (hj : j ≤ k) :
      ContinuousOn ((partialV D)^[j] F) R :=
    (Calc.contDiffOn_iterate_partialV hD j 0 (hF.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn.mono hR
  have hmixed (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ k F D) (j : ℕ) (hj : j+1 ≤ k) :
      ContinuousOn (partialU D ((partialV D)^[j] F)) R :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD j 1
      (hF.of_le (by exact_mod_cast (show 1+j ≤ k by omega))))).continuousOn.mono hR
  have hf : ∀ j ≤ i, ContinuousOn (f j) R := fun j hj =>
    (hmixed φδ hsδ.2.2.2.2.1 j (by omega)).mul (hnormal Φ hΦ (i-j+1) (by omega))
  have hg : ∀ j ≤ i, ContinuousOn (g j) R := fun j hj =>
    (hnormal φε hsε.2.2.2.2.1 (i-j+1) (by omega)).mul (hmixed Φ hΦ j (by omega))
  have hO : ContinuousOn O R := hnormal _ (hsδ.2.2.1.sub hsε.2.2.1) i (by omega)
  have hX : ContinuousOn X R :=
    ((Calc.contDiffOn_iterate_partialV hD i 0
      ((Bnc04b.auxiliarySources hsδ hrδ).2.1.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.sub
    (Calc.contDiffOn_iterate_partialV hD i 0
      ((Bnc04b.auxiliarySources hsε hrε).2.1.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn).mono hR
  have hcross (j : ℕ) (hj : j ≤ i) := difference_scalar_cross_bounds hε ha₀ ha₀1 hT ha ht hu hV
    hw hη₃ hη₄ hP hQ hk hi hj hD hsδ.2.2.2.2.1 hsε.2.2.2.2.1 hΦ
    (fun s hs v hv => hdu s hs v hv j (by omega))
    (fun s hs v hv => hpure s hs v hv (i-j+1) (by omega) (by omega))
    (fun v hv => hA3 v hv j (by omega))
    (fun s hs => hA4 s hs (i-j) (by omega))
  have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0,abs_of_neg (ha₀.trans (neg_neg_of_pos hε))] at *
    linarith [ha.1,hu.1]
  have hPot : |∫ s in u..(-ε), ∫ v in 0..V, O (s,v)| ≤
      C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w) := by
    have hq : 1 ≤ ((i:ℝ)+1)*w+η₂ := by nlinarith [(show (0:ℝ) ≤ i from Nat.cast_nonneg i)]
    have hh := potential_cross_integral hu.2 (neg_neg_of_pos hε) hV.1
      (show 0 ≤ C_D*ε^χ by positivity) hq hO
      (by
        intro s hs v hv
        have hh := hD2 s ⟨hu.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hV.2⟩
        convert hh using 1
        congr 2
        ring)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)) (by positivity))
  have heq : ∀ p ∈ R,
      X p = -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(f j p+g j p))+(Λ/2)*O p := by
    intro p hp
    have hh := difference_lapse_source_convolution ha₀ hT hsδ hsε hi (hR hp)
    dsimp only at hh
    change X p = _ at hh
    rw [hh]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f,g,Φ]
    ring
  have hh := rectangle_convolution_bound (Λ := Λ) i X O f g hu.2 hV.1 hX hO hf hg heq
    (fun j hj => (hcross j hj).1) (fun j hj => (hcross j hj).2) hPot
  change |∫ s in u..(-ε), ∫ v in 0..V, X (s,v)| ≤ _
  apply hh.trans
  have hV0 := hV.1
  have h1 : 0 ≤ (Q/η₄)*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) := by positivity
  have h2 : 0 ≤ P*ε^χ*V^2*|u|^(((i:ℝ)+1)*w) := by positivity
  have h3 : 0 ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w) := by positivity
  nlinarith [Real.rpow_nonneg hV.1 (3/2:ℝ),Real.rpow_nonneg hx.le ((i:ℝ)*w+η₄),
    mul_nonneg (by positivity : 0 ≤ (2:ℝ)^i*(Q/η₄))
      (show 0 ≤ ε^χ*V^2*|u|^(((i:ℝ)+1)*w) by positivity),
    mul_nonneg (by positivity : 0 ≤ (2:ℝ)^i*P+|Λ|/2*C_D)
      (show 0 ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) by positivity)]

end CriticalCollapse.ExtOwnerB
