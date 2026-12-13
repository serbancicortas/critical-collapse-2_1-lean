module

public import CriticalCollapse.Proofs.ExtOwnerA.TopAlgebra
public import CriticalCollapse.Proofs.Ext252.RenormalizedPhi
public import CriticalCollapse.Proofs.P51x289.TopTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-phi,
analytic intermediate for source L2145–2150: for an actual classical scalar
solution, the logarithmic radius coefficients and lower scalar/mixed jets
give both P17 and the top scalar estimate. The mixed derivative at order k
comes from the PDE. The radius integrating factor is applied internally;
no transport residual or integrated estimate is a hypothesis. The remaining
node assembly must supply these bounds from its named source predecessors. -/
theorem scalar_top_of_coefficient_bounds (k : ℕ) (w L P Q H : ℝ)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b T Λ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → 0 < T →
    IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω2 r φ →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |u|/4 ≤ r (u,V) ∧ r (u,V) ≤ |u|) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (u,V)| ≤
          L*|u|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1,
        |partialU (Icc a b ×ˢ Icc 0 T)
          ((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (u,V)| ≤
          L*|u|^((j:ℝ)*w-1))) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) j φ (u,V)| ≤ Q*|u|^((j:ℝ)*w-1)) →
    (∀ V ∈ Icc 0 T,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[k] φ) (b,V)| ≤ H*|b|^((k:ℝ)*w)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) k φ (u,V)+
        partialU (Icc a b ×ˢ Icc 0 T) r (u,V)/r (u,V)*
          ((partialV (Icc a b ×ˢ Icc 0 T))^[k] φ) (u,V)| ≤ C*|u|^((k:ℝ)*w-1) ∧
      |((partialV (Icc a b ×ˢ Icc 0 T))^[k] φ) (u,V)| ≤ C*|u|^((k:ℝ)*w) := by
  let A := L*Q+(∑ j ∈ Finset.Icc 1 (k-1), (Nat.choose (k-1) j:ℝ))*L*(P+Q)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 2*H+A+1
  have hAC : A ≤ C := by dsimp [C]; linarith
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a b T Λ Ω2 r φ hab hb hT hs hrange hcoeff hphi hdu hdata
  let D := Icc a b ×ˢ Icc 0 T
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    have hp0 : p.1 < 0 := hp.1.2.trans_lt hb
    exact (div_pos (abs_pos.mpr hp0.ne) (by norm_num)).trans_le (hrange p.1 hp.1 p.2 hp.2).1
  have hrDiff : DifferentiableOn ℝ r D :=
    hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
  have hki : k-1+1 = k := by omega
  have hcast : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hki
  have hres : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a b) D k φ (u,V)+
        partialU D r (u,V)/r (u,V)*((partialV D)^[k] φ) (u,V)| ≤ A*|u|^((k:ℝ)*w-1) := by
    intro u hu V hV
    have hlog := Cm232.log_coefficients hs.2.1 hrDiff hrpos (show (u,V) ∈ D from ⟨hu,hV⟩)
    have he := Cm232.scalar_commuted ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos
      (i := k-1) (by omega) (show (u,V) ∈ D from ⟨hu,hV⟩)
    rw [hki,Ext252.waveCommutator_eq_sum_Icc] at he
    have hbnd : |partialV D r (u,V)/r (u,V)| ≤ L*|u|^w := by
      rw [← hlog.2]
      simpa only [Function.iterate_one,Nat.cast_one,one_mul] using
        (hcoeff u hu V hV).1 1 (by omega) (by omega)
    have hh := scalar_top_residual_bound (k-1)
      (R := 2*Cm232.mixedV (Icc a b) D k φ (u,V)+
        partialU D r (u,V)/r (u,V)*((partialV D)^[k] φ) (u,V))
      (fun j => ((partialV D)^[j] φ) (u,V))
      (fun j => Cm232.mixedV (Icc a b) D j φ (u,V))
      (fun j => partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,V))
      (fun j => ((partialV D)^[j] (fun p => Real.log (r p))) (u,V))
      (abs_pos.mpr (hu.2.trans_lt hb).ne) hL hbnd
      (hphi u hu V hV) (hdu u hu V hV)
      (fun j hj => (hcoeff u hu V hV).2 j ((Finset.mem_Icc.mp hj).2))
      (fun j hj => by
        simpa only [Nat.cast_add,Nat.cast_one] using
          (hcoeff u hu V hV).1 (j+1) (by omega)
            (by have := (Finset.mem_Icc.mp hj).2; omega))
      (by linear_combination he)
    simpa only [hcast] using hh
  intro u hu V hV
  refine ⟨(hres u hu V hV).trans (mul_le_mul_of_nonneg_right hAC (by positivity)),?_⟩
  let g := fun s => ((partialV D)^[k] φ) (s,V)
  let dg := fun s => ((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) (s,V)
  let dr := fun s => partialU D r (s,V)
  let f := fun s => 2*dg s+(dr s/r (s,V))*g s
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hdr : ∀ s ∈ Icc u b, HasDerivWithinAt (fun s => r (s,V)) (dr s) (Icc u b) s :=
    fun s hs' => (Calc.hasDerivWithinAt_slice_partialU hV
      (hrDiff (s,V) ⟨hsub hs',hV⟩)).mono hsub
  have hdg : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s := by
    intro s hs'
    have hh := ((Bnc04b.auxiliaryVanishingJets_transverseDerivatives
      ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos).1 (k-1) (by omega)
        (s,V) ⟨hsub hs',hV⟩).1
    rw [hki] at hh
    exact hh.mono hsub
  have hf : ∀ s ∈ Icc u b, |f s| ≤ A*|s|^((k:ℝ)*w-1) := by
    intro s hs'
    have hm := Cm232.scalar_mixed ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos
      (i := k-1) (by omega) (show (s,V) ∈ D from ⟨hsub hs',hV⟩)
    rw [hki] at hm
    change Cm232.mixedV (Icc a b) D k φ (s,V) =
      ((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) (s,V) at hm
    dsimp only [f,dr,dg,g]
    rw [← hm]
    exact hres s (hsub hs') V hV
  have hq : 1 ≤ (k:ℝ)*w := by
    have hk' : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith
  have ht := P51x289.radius_transport_bound hu.2 hb hA hq hdr hdg
    (fun s hs' => (hrange s (hsub hs') V hV).1)
    (fun s hs' => (hrange s (hsub hs') V hV).2) hf
    (fun _ _ => rfl)
  have hbu : |b| ≤ |u| := by rw [abs_of_neg hb,abs_of_neg (hu.2.trans_lt hb)]; linarith [hu.2]
  have hedge : |g b| ≤ H*|u|^((k:ℝ)*w) :=
    (hdata V hV).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg b) hbu (by positivity)) hH)
  have hCtop : 2*H+A ≤ C := by dsimp [C]; linarith
  calc
    |g u| ≤ 2*|g b|+A*|u|^((k:ℝ)*w) := ht
    _ ≤ (2*H+A)*|u|^((k:ℝ)*w) := by nlinarith
    _ ≤ C*|u|^((k:ℝ)*w) := mul_le_mul_of_nonneg_right hCtop (by positivity)

end CriticalCollapse.ExtOwnerA
