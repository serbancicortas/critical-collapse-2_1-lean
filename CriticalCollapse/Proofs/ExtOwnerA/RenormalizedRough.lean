module

public import CriticalCollapse.Proofs.ExtOwnerA.MixedIncrement
public import CriticalCollapse.Proofs.ExtOwnerA.PureIntegral
public import CriticalCollapse.Proofs.ExtOwnerA.TaylorOffset
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.Cm232.Residual

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A3/A4: A4, the characteristic coefficients and the
preliminary logarithmic radius bounds imply the V-linear lower normal
and mixed weights of the actual renormalized scalar. -/
theorem renormalized_rough_from_flux (k : ℕ) (w L H : ℝ)
    (hk : 2 ≤ k) (hw : 0 ≤ w) (hL : 0 ≤ L) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T Λ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (c : ℕ → ℝ → ℝ), a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 →
    let D := Icc a b ×ˢ Icc 0 T
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ → (∀ p ∈ D, 0 < r p) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,V)| ≤
        L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun p => Real.log (r p))) (u,V)| ≤ L*|u|^((j:ℝ)*w))) →
    (∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b)) →
    (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k → |c j u| ≤ H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k,
      |derivWithin (c j) (Icc a b) u| ≤ H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] φ) (u,0) = c j u) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] ψ) (u,V)| ≤ C*V*|u|^(((j:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |Cm232.mixedV (Icc a b) D j ψ (u,V)| ≤ C*V*|u|^(((j:ℝ)+1)*w-1)) := by
  let Cl := 2+(k+1)*H
  let P := H+Cl+(k+1)*H+2
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨Cd,hCd,hdu⟩ := scalar_mixed_increments_of_coefficients k w L P H hk hw hL hP hH
  let C := Cl+Cd+(k+1)*H+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a b T Λ Ω r φ c hab hb ha1 hT hT1
  dsimp only
  intro hs hr hlog hc hcoef hdc hjets hflux
  let D := Icc a b ×ˢ Icc 0 T
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  let dc := fun j u => derivWithin (c j) (Icc a b) u
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1,mem_univ _⟩
  have hLow := P5a288.pointwise_scalarJets_of_flux c hT hT1 hw hH
    (show (0:ℝ) ≤ 1 by norm_num) hs.2.1 hDI (Subset.refl D) hs.2.2.2.2.1 hc hcoef hjets
    (by simpa only [one_mul] using hflux)
  have hPure := scalar_pure_integral_of_taylor_flux c hT1 hw hH
    (show (0:ℝ) ≤ 1 by norm_num) hs.2.1 hDI (Subset.refl D) hs.2.2.2.2.1 hc hcoef
    (by simpa only [one_mul] using hflux)
  have hmix (j : ℕ) (hj : j+1 ≤ k) (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T) :
      Cm232.mixedV (Icc a b) D j φ (u,V) = partialU D ((partialV D)^[j] φ) (u,V) :=
    Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast hj)) ⟨hu,hV⟩
  have hbottom (j : ℕ) (hj : j ≤ k) (u : ℝ) (hu : u ∈ Icc a b) :
      Cm232.mixedV (Icc a b) D j φ (u,0) = dc j u :=
    derivWithin_congr (fun s hs' => hjets s hs' j hj) (hjets u hu j hj)
  have hDu := hdu a b T Λ Ω r φ hab hb ha1 hT hT1 hs hr hlog
    (by
      intro u hu V hV j hj hjk
      have hi := hLow u hu (hx u hu).1 (hx u hu).2 V hV j (by omega)
      have hi' : |((partialV D)^[j] φ) (u,V)-c j u| ≤ Cl*V*|u|^(((j:ℝ)+1)*w) := by
        simpa only [Cl,one_add_one_eq_two] using hi
      have hh := ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2 ⟨hV.1,hV.2.trans hT1⟩ hw hCl
        (hcoef u hu j hj (by omega)) hi'
      exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [P]; nlinarith : H+Cl ≤ P) (by positivity)))
    (by
      intro u hu V hV j hj hjk
      have hh := hPure u hu (hx u hu).1 (hx u hu).2 V hV j hj hjk
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [P]; linarith : (k+1)*H+1+1 ≤ P) hV.1) (by positivity)))
    (by
      intro u hu
      have he : partialU D φ (u,0) = dc 0 u := by
        simpa only [Function.iterate_zero,id_eq] using
          (hmix 0 (by omega) u hu 0 ⟨le_rfl,hT.le⟩).symm.trans (hbottom 0 (by omega) u hu)
      rw [he]
      simpa only [Nat.cast_zero,zero_mul,zero_sub] using hdc u hu 0 (by omega))
  constructor
  · intro u hu V hV j hj hjk
    rw [Ren227.iterate_partialV_sub_taylor hDI hs.2.1 hs.2.2.2.2.1 c hc (by omega) ⟨hu,hV⟩]
    dsimp only
    have hl := hLow u hu (hx u hu).1 (hx u hu).2 V hV j (by omega)
    have ht := taylor_increment_weight_offset k (fun l => c l u) (i := j) (e := 0)
      (hx u hu).1 (hx u hu).2 hw hH (by simpa only [add_zero] using hcoef u hu)
      ⟨hV.1,hV.2.trans hT1⟩
    rw [← Ren227.taylorVPart_eq k c j (u,V),← Ren227.taylorVPart_eq k c j (u,0),
      Ren227.taylorVPart_zero k c (by omega) u] at ht
    rw [abs_sub_comm] at ht
    have ht' := abs_add_le (((partialV D)^[j] φ) (u,V)-c j u)
      (c j u-Ren227.taylorVPart k c j (u,V))
    rw [sub_add_sub_cancel] at ht'
    have hcoefC : Cl+(k+1)*H ≤ C := by dsimp [C]; linarith
    simp only [add_zero] at ht
    have hl' : |((partialV D)^[j] φ) (u,V)-c j u| ≤ Cl*V*|u|^(((j:ℝ)+1)*w) := by
      simpa only [Cl,one_add_one_eq_two] using hl
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoefC hV.1)
      (Real.rpow_nonneg (abs_nonneg u) (((j:ℝ)+1)*w))]
  · intro u hu V hV j hj
    rw [Cm232.mixed_sub_taylor (uniqueDiffOn_Icc hab) hs.2.1 hs.2.2.2.2.1 c hc (by omega)
      ⟨hu,hV⟩ (Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc
        ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
        ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hs hr (by omega) ⟨hu,hV⟩)]
    have hi := hDu u hu V hV j hj
    rw [← hmix j (by omega) u hu V hV,← hmix j (by omega) u hu 0 ⟨le_rfl,hT.le⟩,
      hbottom j (by omega) u hu] at hi
    have ht := taylor_increment_weight_offset k (fun l => dc l u) (i := j) (e := -1)
      (hx u hu).1 (hx u hu).2 hw hH
      (by intro l hl hlk; simpa only [dc,sub_eq_add_neg] using hdc u hu l hlk)
      ⟨hV.1,hV.2.trans hT1⟩
    rw [← Ren227.taylorVPart_eq k dc j (u,V),← Ren227.taylorVPart_eq k dc j (u,0),
      Ren227.taylorVPart_zero k dc (by omega) u,abs_sub_comm] at ht
    have hh := abs_add_le (Cm232.mixedV (Icc a b) D j φ (u,V)-dc j u)
      (dc j u-Ren227.taylorVPart k dc j (u,V))
    rw [sub_add_sub_cancel] at hh
    have hcoefC : Cd+(k+1)*H ≤ C := by dsimp [C]; linarith
    have hmexp : ((j:ℝ)+1)*w+(-1:ℝ) = ((j:ℝ)+1)*w-1 := by ring
    rw [hmexp] at ht
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoefC hV.1)
      (Real.rpow_nonneg (abs_nonneg u) (((j:ℝ)+1)*w-1))]

end CriticalCollapse.ExtOwnerA
