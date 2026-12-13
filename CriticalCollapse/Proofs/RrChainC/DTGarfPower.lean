module

public import CriticalCollapse.Proofs.RrChainC.DTLogJets
public import CriticalCollapse.Proofs.RrChainC.LeadingCancellation

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-DT (source L.1013,L.1242): the first three
jets of the polynomial logarithm argument in the negative power chart.
These are within-domain jets, including the endpoints of closed subsets. -/
theorem strip2Dt_logArgumentJets (n : ℕ) (Q : ℝ)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S) :
    let f := fun x : ℝ => 1+(-x)^n*Q
    ∀ x ∈ S,
      derivWithin f S x = -(n : ℝ)*(-x)^(n-1)*Q ∧
      derivWithin (derivWithin f S) S x = (n : ℝ)*((n-1 : ℕ) : ℝ)*(-x)^(n-2)*Q ∧
      derivWithin (derivWithin (derivWithin f S) S) S x =
        -(n : ℝ)*((n-1 : ℕ) : ℝ)*((n-2 : ℕ) : ℝ)*(-x)^(n-3)*Q := by
  intro f
  have e1 : EqOn (derivWithin f S) (fun x => -(n : ℝ)*(-x)^(n-1)*Q) S := by
    intro x hx
    have H := ((((hasDerivAt_id x).neg.pow n).mul_const Q).const_add 1).hasDerivWithinAt.derivWithin (hS x hx)
    convert H using 1
    · rfl
    · simp only [Pi.neg_apply,id_eq]; ring
  have e2 : EqOn (derivWithin (derivWithin f S) S)
      (fun x => (n : ℝ)*((n-1 : ℕ) : ℝ)*(-x)^(n-2)*Q) S := by
    intro x hx
    rw [derivWithin_congr e1 (e1 hx)]
    have H := ((((hasDerivAt_id x).neg.pow (n-1)).const_mul (-(n : ℝ))).mul_const Q).hasDerivWithinAt.derivWithin (hS x hx)
    convert H using 1
    · rfl
    · simp only [Pi.neg_apply,id_eq,Nat.sub_sub]; ring
  intro x hx
  refine ⟨e1 hx,e2 hx,?_⟩
  rw [derivWithin_congr e2 (e2 hx)]
  have H := ((((hasDerivAt_id x).neg.pow (n-2)).const_mul
    ((n : ℝ)*((n-1 : ℕ) : ℝ))).mul_const Q).hasDerivWithinAt.derivWithin (hS x hx)
  convert H using 1
  · rfl
  · simp only [Pi.neg_apply,id_eq,Nat.sub_sub]; ring

/-- Graph node STRIP2-DT (source L.1013): all three jets of the
Garfinkle logarithmic leading term in the actual integer power chart.
The argument is positive on the source negative interval; no lower
bound for its distance to V=0 is required. -/
theorem strip2Dt_garfLogJets (n : ℕ) (hn : 3 ≤ n) {Q : ℝ} (hQ : 0 ≤ Q)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (hneg : ∀ x ∈ S, x < 0) :
    let f := fun x : ℝ => Real.log (1+|x|^(n : ℝ)*Q)
    ∀ x ∈ S,
      derivWithin f S x = -(n : ℝ)*|x|^((n : ℝ)-1)*Q/(1+|x|^(n : ℝ)*Q) ∧
      derivWithin (derivWithin f S) S x =
        (n : ℝ)*((n : ℝ)-1)*|x|^((n : ℝ)-2)*Q/(1+|x|^(n : ℝ)*Q)-
        ((n : ℝ)*|x|^((n : ℝ)-1)*Q)^2/(1+|x|^(n : ℝ)*Q)^2 ∧
      derivWithin (derivWithin (derivWithin f S) S) S x =
        -(n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*|x|^((n : ℝ)-3)*Q/(1+|x|^(n : ℝ)*Q)+
        3*(n : ℝ)^2*((n : ℝ)-1)*|x|^((n : ℝ)-1)*|x|^((n : ℝ)-2)*Q^2/(1+|x|^(n : ℝ)*Q)^2-
        2*((n : ℝ)*|x|^((n : ℝ)-1)*Q)^3/(1+|x|^(n : ℝ)*Q)^3 := by
  intro f
  let g := fun x : ℝ => 1+(-x)^n*Q
  have hg : ContDiffOn ℝ 3 g S := by fun_prop
  have hgp : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    have := mul_nonneg (pow_nonneg (neg_nonneg.mpr (hneg x hx).le) n) hQ
    linarith only [this]
  have eqn : EqOn f (fun x => Real.log (g x)) S := by
    intro x hx
    simp only [f,g,abs_of_neg (hneg x hx),Real.rpow_natCast]
  have eqn1 : EqOn (derivWithin f S) (derivWithin (fun x => Real.log (g x)) S) S :=
    fun x hx => derivWithin_congr eqn (eqn hx)
  have eqn2 : EqOn (derivWithin (derivWithin f S) S)
      (derivWithin (derivWithin (fun x => Real.log (g x)) S) S) S :=
    fun x hx => derivWithin_congr eqn1 (eqn1 hx)
  intro x hx
  have H := strip2Dt_logarithmicJets hS hg hgp x hx
  have jets := strip2Dt_logArgumentJets n Q hS x hx
  rw [jets.1,jets.2.1,jets.2.2] at H
  rw [eqn1 hx,eqn2 hx,derivWithin_congr eqn2 (eqn2 hx)]
  have cast (k : ℕ) (hk : k ≤ n) : ((n-k : ℕ) : ℝ) = (n : ℝ)-(k : ℝ) := by
    rw [Nat.cast_sub hk]
  have hpow (k : ℕ) : (-x)^k = |x|^(k : ℝ) := by
    rw [abs_of_neg (hneg x hx),Real.rpow_natCast]
  have gval : g x = 1+|x|^(n : ℝ)*Q := by dsimp only [g]; rw [hpow]
  rw [gval,hpow (n-1),hpow (n-2),hpow (n-3),cast 1 (by omega),cast 2 (by omega),cast 3 hn] at H
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at H
  refine ⟨H.1,?_,?_⟩
  · convert H.2.1 using 1
    ring
  · convert H.2.2 using 1
    ring

end CriticalCollapse.RrChainC
