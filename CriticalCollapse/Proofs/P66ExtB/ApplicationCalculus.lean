module

public import CriticalCollapse.Proofs.P66ExtB.CommonData
public import CriticalCollapse.Proofs.ExtOwnerD.DomainCoefficients

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP (P66-BOOTSTRAP L159-166): the classical slice
mixed-derivative bound implies the frozen full partial bound. The zero
case of the frozen derivative needs no separate nonnegativity premise. -/
theorem partialU_bound_of_slice {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) {B : ℝ}
    (h : |derivWithin (fun u => f (u,p.2)) I p.1| ≤ B) :
    |partialU (I ×ˢ J) f p| ≤ B := by
  by_cases hd : DifferentiableWithinAt ℝ f (I ×ˢ J) p
  · have he := (Calc.hasDerivWithinAt_slice_partialU hp.2 hd).derivWithin (hI p.1 hp.1)
    rwa [he] at h
  · simp only [partialU, fderivWithin_zero_of_not_differentiableWithinAt hd,
      zero_apply, abs_zero]
    exact (abs_nonneg _).trans h

/-- Graph node P66-APP (P66-BOOTSTRAP L137-145): the actual outgoing
scalar remainder jets are the within-interval jets of the prescribed
quadratic Taylor remainder, on a relatively open development. -/
theorem outgoingRemainderJets {a b W Λ : ℝ} (hab : a < b) (hW : 0 < W)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 W))
    (hsub : D ⊆ Icc a b ×ˢ Icc 0 W)
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hout : ∀ w ∈ Icc 0 W, (b,w) ∈ D)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p)
    (hd : ContDiffOn ℝ 2 d (Icc 0 W))
    (hdata : ∀ w ∈ Icc 0 W, φ (b,w) = d w) :
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart 2 c 0 p
    ∀ j ≤ 2, ∀ w ∈ Icc 0 W,
      ((partialV D)^[j] ψ) (b,w) =
        iteratedDerivWithin j (exteriorPsi d (fun i => iteratedDerivWithin i d (Icc 0 W) 0))
          (Icc 0 W) w := by
  dsimp only
  let c := fun j u => ((partialV D)^[j] φ) (u,0)
  have hc := ExtOwnerD.domain_scalar_coefficients_differentiable hab hW hrel hbottom hs hr
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨(hsub hp).1,mem_univ _⟩
  have hjet (j : ℕ) (hj : j ≤ 2) (w : ℝ) (hw : w ∈ Icc 0 W) :
      ((partialV D)^[j] φ) (b,w) = iteratedDerivWithin j d (Icc 0 W) w := by
    rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hW) hs.2.1 hout j
      (hs.2.2.2.2.1.of_le (by exact_mod_cast hj)) w hw,
      iteratedDerivWithin_congr hdata hw]
  have hp : ContDiff ℝ 2 (Ode.taylorPoly 2 (fun i => c i b)) := by
    unfold Ode.taylorPoly
    fun_prop
  have he : (fun w => d w-Ode.taylorPoly 2 (fun i => c i b) w) =
      exteriorPsi d (fun i => iteratedDerivWithin i d (Icc 0 W) 0) := by
    funext w
    simp only [Ode.taylorPoly,Finset.sum_range_succ,Finset.sum_range_zero,
      Nat.factorial_zero,Nat.factorial_succ,Nat.cast_one,
      Nat.cast_add,pow_zero,pow_one,zero_add,mul_one,div_one,
       ]
    rw [show c 0 b = iteratedDerivWithin 0 d (Icc 0 W) 0 from hjet 0 (by omega) 0 ⟨le_rfl,hW.le⟩,
      show c 1 b = iteratedDerivWithin 1 d (Icc 0 W) 0 from hjet 1 (by omega) 0 ⟨le_rfl,hW.le⟩,
      show c 2 b = iteratedDerivWithin 2 d (Icc 0 W) 0 from hjet 2 (by omega) 0 ⟨le_rfl,hW.le⟩]
    unfold exteriorPsi
    norm_num
    ring
  intro j hj w hw
  rw [Ren227.iterate_partialV_sub_taylor hDI hs.2.1 hs.2.2.2.2.1 c hc hj (hout w hw)]
  dsimp only
  rw [Ren227.taylorVPart_eq,hjet j hj w hw,← he]
  symm
  change iteratedDerivWithin j (d - Ode.taylorPoly 2 (fun i => c i b)) (Icc 0 W) w = _
  rw [iteratedDerivWithin_sub hw (uniqueDiffOn_Icc hW)
    (hd.of_le (by exact_mod_cast hj) w hw) ((hp.of_le (by exact_mod_cast hj)).contDiffOn w hw),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hW)
      ((hp.of_le (by exact_mod_cast hj)).contDiffAt) hw]

end CriticalCollapse.P66ExtB
