module

public import CriticalCollapse.Proofs.BnChainD.BulkSystem

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set DoubleNull

/-- Graph node BNC09-07: simultaneous
equicontinuity of the actual pure second-u scalar and logarithmic
lapse fields, in the coordinates xi=u+delta+t. Both transport
equations and their mixed-derivative commutations follow from the
frozen solution. Inputs are the bounded Lipschitz lower fields,
second-order size bounds and initial equicontinuity supplied by the
source estimates. They are analytic inputs, not named predecessor
exports. Every derivative is within its actual closed domain. -/
theorem bnc0907_actual_bulk_rows {a b H δ ρ C L M Λ : ℝ}
    {D : ℕ → Set (ℝ × ℝ)} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hcl : ∀ n, D n ⊆ closure (interior (D n)))
    (hmap : ∀ n, ∀ u ∈ Icc a b,
      MapsTo (fun t => (u,u+δ+t)) (Icc 0 H) (D n))
    (hbound : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ‖bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (p.1,p.1+δ+p.2)‖ ≤ C ∧
      ρ ≤ r n (p.1,p.1+δ+p.2))
    (hLip : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H, ∀ q ∈ Icc a b ×ˢ Icc 0 H,
      dist (bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (p.1,p.1+δ+p.2))
        (bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (q.1,q.1+δ+q.2)) ≤ L*dist p q)
    (hsecond : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)| ≤ M ∧
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z)))
        (p.1,p.1+δ+p.2)| ≤ M)
    (hinit : ∀ ε > 0, ∃ η > 0, ∀ n, ∀ u ∈ Icc a b, ∀ z ∈ Icc a b,
      |u-z| < η →
      |partialU (D n) (partialU (D n) (φ n)) (u,u+δ)-
        partialU (D n) (partialU (D n) (φ n)) (z,z+δ)| ≤ ε ∧
      |partialU (D n) (partialU (D n) (fun q => Real.log (Ω n q))) (u,u+δ)-
        partialU (D n) (partialU (D n) (fun q => Real.log (Ω n q))) (z,z+δ)| ≤ ε) :
    (∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)-
        partialU (D n) (partialU (D n) (φ n)) (q.1,q.1+δ+q.2)| < ε) ∧
    (∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (p.1,p.1+δ+p.2)-
        partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (q.1,q.1+δ+q.2)| < ε) := by
  let v := fun n (p : ℝ × ℝ) => bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (p.1,p.1+δ+p.2)
  let y := fun n u t => partialU (D n) (partialU (D n) (φ n)) (u,u+δ+t)
  let w := fun n u t => partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (u,u+δ+t)
  have hline (u t : ℝ) : HasDerivWithinAt (fun t : ℝ => ((u,u+δ+t) : ℝ × ℝ))
      (0,1) (Icc 0 H) t := by
    simpa using ((hasDerivAt_const t u).prodMk
      ((hasDerivAt_const t (u+δ)).add (hasDerivAt_id t))).hasDerivWithinAt
  have hder {f : ℝ × ℝ → ℝ} {n : ℕ} {u t : ℝ}
      (hu : u ∈ Icc a b) (ht : t ∈ Icc 0 H)
      (hf : DifferentiableOn ℝ f (D n)) :
      HasDerivWithinAt (fun t => f (u,u+δ+t)) (partialV (D n) f (u,u+δ+t)) (Icc 0 H) t :=
    (hf _ (hmap n u hu ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hline u t) (hmap n u hu)
  apply bnc0907_coupled_bulk hρ hC hL hM (v := v) (y := y) (w := w)
  · simpa only [v,bnc0907LowerJet,Matrix.cons_val_zero] using hbound
  · exact hLip
  · exact fun n u hu t ht => (hsecond n (u,t) ⟨hu,ht⟩).1
  · exact fun n u hu t ht => (hsecond n (u,t) ⟨hu,ht⟩).2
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
  · simpa only [y,w,add_zero] using hinit

end CriticalCollapse.BnChainD
