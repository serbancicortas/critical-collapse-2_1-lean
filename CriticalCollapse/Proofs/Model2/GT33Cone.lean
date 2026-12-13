module

public import Mathlib
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

/-!
# GT-33, cone step: the incoming gauge map `h(s) = 2 r̄(ū_in, s)`

 GT-33 (L.912-913, L.930-931): on the data cone
`{ū_in} × [c(ū_in), v̄₁]` with `∂_v̄ r̄ > 0` on the closed cone (vertex included, G33-3), the map
`h(s) := 2 r̄(ū_in, s)` is an increasing `C^{k+1}` diffeomorphism onto its image interval, and in
the new coordinate `v = h(v̄)` the cone satisfies `r = v/2`. This is a step of GT-33, not the full
node.
-/

namespace CriticalCollapse
namespace Model2

open Set DoubleNull

/-- Derivative of `s ↦ 2 r̄(ū_in, s)` along the cone: `2 ∂_v̄ r̄(ū_in, s)` (frozen `partialV`). -/
lemma hasDerivWithinAt_coneMap {Db : Set (ℝ × ℝ)} {rb : ℝ × ℝ → ℝ} {uIn s : ℝ} {J : Set ℝ}
    (hcone : MapsTo (fun t => (uIn, t)) J Db) (hd : DifferentiableWithinAt ℝ rb Db (uIn, s)) :
    HasDerivWithinAt (fun t => 2 * rb (uIn, t)) (2 * partialV Db rb (uIn, s)) J s := by
  have hpath : HasDerivWithinAt (fun t : ℝ => (uIn, t)) ((0 : ℝ), (1 : ℝ)) J s :=
    (hasDerivWithinAt_const s J uIn).prodMk (hasDerivWithinAt_id s J)
  have h1 := hd.hasFDerivWithinAt.comp_hasDerivWithinAt s hpath hcone
  exact h1.const_mul 2

/-- **GT-33, cone step**. Let `r̄ ∈ C^{k+1}` on the barred
domain `D̄ ⊇ {ū_in} × [a, v̄₁]` (`a = c(ū_in)`, `a < v̄₁`) with `∂_v̄ r̄ > 0` on the closed cone.
Then `h(s) = 2 r̄(ū_in, s)` is an increasing `C^{k+1}` diffeomorphism of `[a, v̄₁]` onto
`h '' [a, v̄₁]` with `h' = 2 ∂_v̄ r̄(ū_in, ·) > 0`; if the vertex is on the centre
(`r̄(ū_in, a) = 0`) then `h(a) = 0`; and in the coordinate `v = h(v̄)` the cone satisfies
`r̄(ū_in, h⁻¹(v)) = v / 2`. -/
theorem gt33_coneGaugeMap {k : ℕ} {Db : Set (ℝ × ℝ)} {rb : ℝ × ℝ → ℝ} {uIn a v1 : ℝ}
    (hav : a < v1) (hcone : ∀ s ∈ Icc a v1, (uIn, s) ∈ Db)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) rb Db)
    (hpos : ∀ s ∈ Icc a v1, 0 < partialV Db rb (uIn, s)) :
    IsIncrDiffeoOn (k + 1) (fun s => 2 * rb (uIn, s))
        (Function.invFunOn (fun s => 2 * rb (uIn, s)) (Icc a v1)) (Icc a v1)
        ((fun s => 2 * rb (uIn, s)) '' Icc a v1) ∧
      (∀ s ∈ Icc a v1, derivWithin (fun s => 2 * rb (uIn, s)) (Icc a v1) s =
        2 * partialV Db rb (uIn, s)) ∧
      (rb (uIn, a) = 0 → 2 * rb (uIn, a) = 0) ∧
      (∀ v ∈ (fun s => 2 * rb (uIn, s)) '' Icc a v1,
        rb (uIn, Function.invFunOn (fun s => 2 * rb (uIn, s)) (Icc a v1) v) = v / 2) := by
  have hmaps : MapsTo (fun t => (uIn, t)) (Icc a v1) Db := fun t ht => hcone t ht
  have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun s => 2 * rb (uIn, s)) (Icc a v1) :=
    contDiffOn_const.mul (hr.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps)
  have hd : ∀ s ∈ Icc a v1, DifferentiableWithinAt ℝ rb Db (uIn, s) := fun s hs =>
    (hr.differentiableOn (by exact_mod_cast (by omega : k + 1 ≠ 0))) _ (hcone s hs)
  have hderiv : ∀ s ∈ Icc a v1, derivWithin (fun s => 2 * rb (uIn, s)) (Icc a v1) s =
      2 * partialV Db rb (uIn, s) := fun s hs =>
    (hasDerivWithinAt_coneMap hmaps (hd s hs)).derivWithin (uniqueDiffOn_Icc hav s hs)
  have hnt : (Icc a v1).Nontrivial :=
    ⟨a, left_mem_Icc.2 hav.le, v1, right_mem_Icc.2 hav.le, hav.ne⟩
  have hD := isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc hnt hcd (by omega)
    (fun s hs => by rw [hderiv s hs]; have := hpos s hs; linarith)
  refine ⟨hD, hderiv, fun h0 => by rw [h0]; ring, fun v hv => ?_⟩
  have := hD.rightInvOn hv
  linarith

end Model2
end CriticalCollapse
