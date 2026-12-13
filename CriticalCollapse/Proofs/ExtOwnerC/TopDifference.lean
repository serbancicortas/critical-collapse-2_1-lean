module

public import CriticalCollapse.Proofs.Cm232.Difference
public import CriticalCollapse.Proofs.Cm232.Residual
public import CriticalCollapse.Proofs.P51x289.TopResidual
public import CriticalCollapse.Proofs.P51x289.TopTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk,
actual-field residual step (main-2026-12-04.tex L2278–2280): the full
commuted difference equation and the source low/coefficient estimates
imply the top transport residual for the actual within-domain jets. -/
theorem difference_top_residual_of_bounds (k : ℕ) {a ε T Λ χ w η₁ η₄ B C_low C_du C_F : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha : a < -ε) (ha1 : |a| ≤ 1) (hT : 0 < T) (hT1 : T ≤ 1)
    (hδ : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hεsol : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rε p)
    (hη : η₁ ≤ η₄) (hB : 0 ≤ B) (hlow : 0 ≤ C_low) (hdu : 0 ≤ C_du) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    let C := C_F+B*C_du+(∑ j ∈ Finset.Icc 1 (k-1), (Nat.choose (k-1) j:ℝ))*B*(C_low+C_du)
    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) p| ≤ C_low*ε^χ*p.2^(3/2:ℝ)*|p.1|^((i:ℝ)*w+η₄)) →
    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |Cm232.mixedV (Icc a (-ε)) D i Φ p| ≤ C_du*ε^χ*p.2^(3/2:ℝ)*|p.1|^((i:ℝ)*w+η₄-1)) →
    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p| ≤ C_F*ε^χ*p.2*|p.1|^(((i:ℝ)+1)*w+η₁-1)) →
    (∀ p ∈ D,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun q => Real.log (rδ q))) p| ≤ B*|p.1|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (rδ q))) p| ≤ B*|p.1|^((j:ℝ)*w))) →
    ∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
        partialU D (fun q => Real.log (rδ q)) p*((partialV D)^[k] Φ) p| ≤
          C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) := by
  dsimp only
  intro hLow hDu hF hCoeff p hp
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  have hk : 2 ≤ k := hδ.1
  have htop : k-1+1 = k := by omega
  have hcast : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast htop
  have hIn : (Icc a (-ε)).Nontrivial := ⟨a,⟨le_rfl,ha.le⟩,-ε,⟨ha.le,le_rfl⟩,ha.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have he := Cm232.difference_commuted ordConnected_Icc ordConnected_Icc hIn hJn hδ hεsol hrδ hrε
    (show k-1+1 ≤ k by omega) hp
  dsimp only at he
  rw [htop] at he
  obtain ⟨hU,hV⟩ := Cm232.log_coefficients hδ.2.1
    (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hrδ hp
  have hpu : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hε)
  have ha0 : a < 0 := ha.trans (neg_neg_of_pos hε)
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hpu,abs_of_neg ha0] at *
    linarith [hp.1.1]
  have heq : 2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
      partialU D (fun q => Real.log (rδ q)) p*((partialV D)^[k] Φ) p =
      ((partialV D)^[k-1] (Cm232.differenceForcing D rδ rε φε)) p-
      partialV D (fun q => Real.log (rδ q)) p*Cm232.mixedV (Icc a (-ε)) D (k-1) Φ p-
      ∑ j ∈ Finset.Icc 1 (k-1), (Nat.choose (k-1) j:ℝ)*
        (partialU D ((partialV D)^[j] (fun q => Real.log (rδ q))) p*((partialV D)^[k-1-j+1] Φ) p+
          ((partialV D)^[j+1] (fun q => Real.log (rδ q))) p*Cm232.mixedV (Icc a (-ε)) D (k-1-j) Φ p) := by
    rw [hU,hV]
    unfold Cm232.waveCommutator at he
    have hsum : (∑ j ∈ Finset.Icc 1 (k-1), (Nat.choose (k-1) j:ℝ)*
        (partialU D ((partialV D)^[j] (fun q => Real.log (rδ q))) p*((partialV D)^[k-1-j+1] Φ) p+
          ((partialV D)^[j+1] (fun q => Real.log (rδ q))) p*Cm232.mixedV (Icc a (-ε)) D (k-1-j) Φ p)) =
      Cm232.waveCommutator (Icc a (-ε)) D rδ Φ (k-1) p := by
      unfold Cm232.waveCommutator
      apply Finset.sum_bij (fun j _ => j-1)
      · intro j hj
        have hmem := Finset.mem_Icc.mp hj
        apply Finset.mem_range.mpr
        omega
      · intro j hj l hl heq
        have hmemj := Finset.mem_Icc.mp hj
        have hmeml := Finset.mem_Icc.mp hl
        omega
      · intro j hj
        have hjk := Finset.mem_range.mp hj
        exact ⟨j+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro j hj
        have hmem := Finset.mem_Icc.mp hj
        simp only [show j-1+1 = j by omega,show j-1+2 = j+1 by omega]
    rw [hsum]
    dsimp only [D,Φ,Cm232.waveCommutator] at *
    linarith
  have hh := P51x289.top_residual_bound (k-1)
    (fun i => ((partialV D)^[i] Φ) p) (fun i => Cm232.mixedV (Icc a (-ε)) D i Φ p)
    (fun j => partialU D ((partialV D)^[j] (fun q => Real.log (rδ q))) p)
    (fun j => ((partialV D)^[j] (fun q => Real.log (rδ q))) p)
    (abs_pos.mpr hpu.ne) hx1 hp.2.1 (hp.2.2.trans hT1) hε hη hB hlow hdu
    (hF p hp (k-1) (by omega))
    (by simpa only [Nat.cast_one,one_mul,Function.iterate_one] using (hCoeff p hp).2 1 le_rfl (by omega))
    (fun i hi => hLow p hp i (by omega)) (fun i hi => hDu p hp i (by omega))
    (fun j hj => (hCoeff p hp).1 j (Finset.mem_Icc.mp hj).2)
    (fun j hj => by
      have hh := (hCoeff p hp).2 (j+1) (by omega) (by have := (Finset.mem_Icc.mp hj).2; omega)
      simpa only [Nat.cast_add,Nat.cast_one] using hh) heq
  simpa only [hcast] using hh

end CriticalCollapse.ExtOwnerC
