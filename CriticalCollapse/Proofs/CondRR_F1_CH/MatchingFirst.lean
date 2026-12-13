module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set RrChainB DoubleNull

/-- The statement of the B1 source contract is independent of its
proof parameter A. Its classical choices of cutoffs and coefficients
can therefore be taken from the instance at A = 0. -/
theorem rrF1Ch_b1ChoiceIndependent {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (A : ℝ) (hA : 0 ≤ A) :
    let hB := rr64B1_constructedSourceContract hn hΛ A hA
    let hB₀ := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    hB.choose = hB₀.choose ∧ hB.choose_spec.2.choose = hB₀.choose_spec.2.choose :=
  ⟨rfl, rfl⟩

/-- The first corrected outgoing lapse jet on a closed side equals
the full-strip jet, including at the seam where the integral chart
has the regularity required for this derivative. -/
theorem rrF1Ch_firstLapseSideDerivative
    {T B : Set (ℝ × ℝ)} {z Vend Λ : ℝ} {H : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hz : z < Vend)
    (hH : ContDiffOn ℝ 1 H (Icc z Vend))
    (hSol : IsDoubleNullSolution 3 Λ T Ω r φ)
    (hMap : MapsTo Prod.snd T (Icc z Vend))
    (hBT : B ⊆ T) :
    let J := Icc z Vend
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let inv := Function.invFunOn χ J
    let Lhat := fun q => Real.log (Ω (q.1, inv q.2) * Real.exp (-H (inv q.2)))
    UniqueDiffOn ℝ (F '' B) →
    EqOn (partialV (F '' B) Lhat ∘ F) (partialV (F '' T) Lhat ∘ F) B := by
  intro J χ F inv Lhat hB q hq
  let Tcorr := F '' T
  let w := fun y : ℝ × ℝ => (y.1, inv y.2)
  let f := fun y => Real.log (Ω y) - H y.2
  have hg := rrF1ChDef_diffeomorphism hz 1 (by exact hH)
  have hTcorr : MapsTo Prod.snd Tcorr (Icc (χ z) Vend) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hg.mapsTo (hMap hy)
  have hw : MapsTo w Tcorr T := by
    rintro _ ⟨y, hy, rfl⟩
    change (y.1, inv (χ y.2)) ∈ T
    have hInv : inv (χ y.2) = y.2 := hg.leftInvOn (hMap hy)
    rwa [hInv]
  have hwC : ContDiffOn ℝ 1 w Tcorr :=
    contDiffOn_fst.prodMk
      ((hg.contDiffOn_inv.of_le (by norm_num)).comp contDiffOn_snd hTcorr)
  have hPos := hSol.2.2.2.2.2.1
  have hΩ : ContDiffOn ℝ 1 Ω T := hSol.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 1 f T :=
    (hΩ.log (fun y hy => (hPos y hy).ne')).sub (hH.comp contDiffOn_snd hMap)
  have hLhat : ContDiffOn ℝ 1 Lhat Tcorr := by
    apply (hf.comp hwC hw).congr
    intro y hy
    change Real.log (Ω (w y) * Real.exp (-H (inv y.2))) =
      Real.log (Ω (w y)) - H (inv y.2)
    rw [Real.log_mul (hPos _ (hw hy)).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  exact Model2.partialV_subset (image_mono hBT) hB (mem_image_of_mem F hq)
    (hLhat.differentiableOn (by norm_num) (F q) (mem_image_of_mem F (hBT hq)))

end CriticalCollapse.Cond
