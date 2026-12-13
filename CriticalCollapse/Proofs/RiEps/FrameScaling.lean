module

public import CriticalCollapse.Proofs.RiEps.BondiC3Regularity

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): every ordered
actual frame derivative commutes with multiplication by a nonzero
constant. In particular, the derivatives of b=gammabar/2 follow from
the same derivatives of gammabar. No additional coefficient estimates
or higher regularity are required by this scaling identity. -/
theorem bondiFrame_ordered_const_mul
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) {c : ℝ} (hc : c ≠ 0) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    ∀ a j : ℕ, EqOn
      ((partialV B)^[a] (N^[j] (fun q => c*f q)))
      (fun q => c*((partialV B)^[a] (N^[j] f)) q) B := by
  intro N
  let _ := invertibleOfNonzero hc
  have hU (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : p ∈ B) :
      partialU B (fun q => c*g q) p = c*partialU B g p := by
    have H := fderivWithin_const_smul_of_invertible (𝕜 := ℝ) (f := g) c (hB p hp)
    simpa only [partialU,Pi.smul_def,Pi.smul_apply,smul_apply,smul_eq_mul] using
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) H
  have hV (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : p ∈ B) :
      partialV B (fun q => c*g q) p = c*partialV B g p := by
    have H := fderivWithin_const_smul_of_invertible (𝕜 := ℝ) (f := g) c (hB p hp)
    simpa only [partialV,Pi.smul_def,Pi.smul_apply,smul_apply,smul_eq_mul] using
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) H
  have hN (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : p ∈ B) :
      N (fun q => c*g q) p = c*N g p := by
    dsimp only [N]
    rw [hU g p hp,hV g p hp]
    ring
  have hNC {g h : ℝ × ℝ → ℝ} (he : EqOn g h B) : EqOn (N g) (N h) B := by
    intro p hp
    dsimp only [N]
    rw [partialU_congr he hp,partialV_congr he hp]
  have hNi (j : ℕ) : EqOn (N^[j] (fun q => c*f q)) (fun q => c*(N^[j] f) q) B := by
    induction j with
    | zero => intro p hp; rfl
    | succ j ih =>
      intro p hp
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (hNC ih hp).trans (hN (N^[j] f) p hp)
  have hVi (a : ℕ) (g : ℝ × ℝ → ℝ) :
      EqOn ((partialV B)^[a] (fun q => c*g q)) (fun q => c*((partialV B)^[a] g) q) B := by
    induction a with
    | zero => intro p hp; rfl
    | succ a ih =>
      intro p hp
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (partialV_congr ih hp).trans (hV ((partialV B)^[a] g) p hp)
  intro a j p hp
  exact (Calc.iterate_partialV_congr a (hNi j) hp).trans (hVi a (N^[j] f) hp)

end CriticalCollapse.RiEps
