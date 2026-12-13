module

public import CriticalCollapse.Proofs.BnChainD.MovingBulkSystem
public import CriticalCollapse.Proofs.BnChainD.BulkSourceRows

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology DoubleNull

/-- Graph node BNC09-07. The frozen equations give
the two transport equations on each full closed segment, with the
factor 2 in the scalar denominator. Each segment can end at its own
point of the moving boundary. -/
theorem bnc0907_actual_transport_moving_lengths
    {δ ρ C L M T Λ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {U : ℕ → Set ℝ} {H : ℕ → ℝ → ℝ}
    {D : ℕ → Set (ℝ × ℝ)} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hcl : ∀ n, D n ⊆ closure (interior (D n)))
    (hH : ∀ n u, u ∈ U n → H n u ≤ T)
    (hmap : ∀ n u, u ∈ U n → MapsTo (fun t => (u,u+δ+t)) (Icc 0 (H n u)) (D n)) :
    let S := fun n => {p : ℝ × ℝ | p.1 ∈ U n ∧ p.2 ∈ Icc 0 (H n p.1)}
    let v := fun n (p : ℝ × ℝ) => bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (p.1,p.1+δ+p.2)
    let y := fun n u t => partialU (D n) (partialU (D n) (φ n)) (u,u+δ+t)
    let w := fun n u t => partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (u,u+δ+t)
    (∀ n p, p ∈ S n → ‖v n p‖ ≤ C ∧ ρ ≤ r n (p.1,p.1+δ+p.2)) →
    (∀ n p q, p ∈ S n → q ∈ S n → dist (v n p) (v n q) ≤ L*dist p q) →
    (∀ n p, p ∈ S n → |y n p.1 p.2| ≤ M ∧ |w n p.1 p.2| ≤ M) →
    (∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ z ∈ U n, |u-z| < d →
      |y n u 0-y n z 0| ≤ ε ∧ |w n u 0-w n z 0| ≤ ε) →
    ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p.1 p.2-y n q.1 q.2| < ε ∧ |w n p.1 p.2-w n q.1 q.2| < ε := by
  intro S v y w hbound hLip hsize hinit
  have hline (u t l : ℝ) : HasDerivWithinAt (fun t : ℝ => ((u,u+δ+t) : ℝ × ℝ))
      (0,1) (Icc 0 l) t := by
    simpa using ((hasDerivAt_const t u).prodMk
      ((hasDerivAt_const t (u+δ)).add (hasDerivAt_id t))).hasDerivWithinAt
  have hder {f : ℝ × ℝ → ℝ} {n : ℕ} {u t : ℝ}
      (hu : u ∈ U n) (ht : t ∈ Icc 0 (H n u))
      (hf : DifferentiableOn ℝ f (D n)) :
      HasDerivWithinAt (fun t => f (u,u+δ+t)) (partialV (D n) f (u,u+δ+t))
        (Icc 0 (H n u)) t :=
    (hf _ (hmap n u hu ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      (hline u t (H n u)) (hmap n u hu)
  refine bnc0907_coupled_bulk_moving_lengths hρ hC hL hM (Λ := Λ)
    (v := v) (y := y) (w := w) hH ?_ hLip hsize ?_ ?_ hinit
  · simpa only [v,bnc0907LowerJet,Matrix.cons_val_zero] using hbound
  · intro n u hu t ht
    have hp := hmap n u hu ht
    have cφ := (hs n).2.2.2.2.1
    have reg := contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) cφ (hs n).2.1) (hs n).2.1
    have hd := hder hu ht (reg.differentiableOn one_ne_zero)
    have he := GGGou2.wordPartial_eq_canonical (hs n).2.1 (hcl n) [false,true,true] cφ (by simp) hp
    have comm : partialV (D n) (partialU (D n) (partialU (D n) (φ n))) (u,u+δ+t)=
        partialU (D n) (partialU (D n) (partialV (D n) (φ n))) (u,u+δ+t) := by
      simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using he
    have hr0 : r n (u,u+δ+t) ≠ 0 := (hρ.trans_le (hbound n (u,t) ⟨hu,ht⟩).2).ne'
    rw [comm,BnChainC.bnc08_scalar_transport_identity (hs n) hp hr0] at hd
    simpa [v,y,bnc0907LowerJet] using hd
  · intro n u hu t ht
    have hp := hmap n u hu ht
    have cω : ContDiffOn ℝ 3 (fun z => Real.log (Ω n z)) (D n) :=
      (hs n).2.2.1.log (fun z hz => ((hs n).2.2.2.2.2.1 z hz).ne')
    have reg := contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) cω (hs n).2.1) (hs n).2.1
    have hd := hder hu ht (reg.differentiableOn one_ne_zero)
    have he := GGGou2.wordPartial_eq_canonical (hs n).2.1 (hcl n) [false,true,true] cω (by simp) hp
    have comm : partialV (D n) (partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z)))) (u,u+δ+t)=
        partialU (D n) (partialU (D n) (partialV (D n) (fun z => Real.log (Ω n z)))) (u,u+δ+t) := by
      simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using he
    rw [comm,BnChainC.bnc08_lapse_uuv (hs n) hp] at hd
    simpa [v,y,w,bnc0907LowerJet] using hd

end CriticalCollapse.BnChainD
