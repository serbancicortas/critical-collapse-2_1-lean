module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1765): the renormalized lapse's incoming log derivative equals
the physical incoming log derivative in the actual source chart. The
coordinate weight has zero incoming derivative within the source carrier. -/
theorem chart_log_lapse_partialU {n : ℕ} (hn : 1 ≤ n) {D P : Set (ℝ × ℝ)}
    {Ω : ℝ × ℝ → ℝ} (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ q ∈ P, q.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P D)
    (hΩ : DifferentiableOn ℝ Ω D) (hpos : ∀ q ∈ D, 0 < Ω q)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    partialU P (fun q => Real.log ((2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n q))) p =
      partialU D (fun q => Real.log (Ω q)) (Eiib299.chartW n p) := by
  let J : ℝ × ℝ → ℝ := fun q => 2*(n:ℝ)*(-q.2)^(2*n-1)
  have hcast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
  have heJ (q : ℝ × ℝ) (hq : q ∈ P) : J q = 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1) := by
    simp only [J,← hcast,Real.rpow_natCast,abs_of_neg (hneg q hq)]
  have hJpos : 0 < J p := by
    dsimp [J]
    have hN : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hV : 0 < -p.2 := neg_pos.mpr (hneg p hp)
    positivity
  have hSnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hJ := (((hSnd.neg).pow (2*n-1)).const_mul (2*(n:ℝ))).hasFDerivWithinAt (s := P)
  simp only [Pi.neg_apply] at hJ
  change HasFDerivWithinAt J _ P p at hJ
  have hJU : partialU P J p = 0 := by
    rw [partialU_eq_of_hasFDerivWithinAt hJ (hP p hp)]
    simp
  have hΩP := (hΩ _ (hmap hp)).hasFDerivWithinAt.comp p
    (Eiib299.chartW_hasFDerivAt (hneg p hp)).hasFDerivWithinAt hmap
  simp only [Function.comp_def] at hΩP
  have hΩpos := hpos _ (hmap hp)
  have hlog (f : ℝ × ℝ → ℝ) (hf : DifferentiableWithinAt ℝ f P p) (hf0 : f p ≠ 0) :
      partialU P (fun q => Real.log (f q)) p = (f p)⁻¹*partialU P f p := by
    rw [partialU_eq_of_hasFDerivWithinAt (hf.hasFDerivWithinAt.log hf0) (hP p hp)]
    simp only [partialU,smul_apply,smul_eq_mul]
  have hprod : partialU P (fun q => J q*Ω (Eiib299.chartW n q)) p =
      J p*partialU P (fun q => Ω (Eiib299.chartW n q)) p := by
    rw [partialU_mul (f := J) (g := fun q => Ω (Eiib299.chartW n q)) (hP p hp) hJ.differentiableWithinAt hΩP.differentiableWithinAt,hJU]
    ring
  have heq : EqOn (fun q => Real.log ((2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n q)))
      (fun q => Real.log (J q*Ω (Eiib299.chartW n q))) P := by
    intro q hq
    change Real.log ((2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n q)) =
      Real.log (J q*Ω (Eiib299.chartW n q))
    rw [heJ q hq]
  rw [partialU_congr heq hp,hlog (fun q => J q*Ω (Eiib299.chartW n q)) (hJ.mul hΩP).differentiableWithinAt (mul_pos hJpos hΩpos).ne',hprod]
  have hlogD : DifferentiableOn ℝ (fun q => Real.log (Ω q)) D := hΩ.log (fun q hq => (hpos q hq).ne')
  have hchart := (chart_partials hP hneg hmap hlogD hp).1
  have he : (J p*Ω (Eiib299.chartW n p))⁻¹*
      (J p*partialU P (fun q => Ω (Eiib299.chartW n q)) p) =
      partialU P (fun q => Real.log (Ω (Eiib299.chartW n q))) p := by
    rw [hlog (fun q => Ω (Eiib299.chartW n q)) hΩP.differentiableWithinAt hΩpos.ne']
    field_simp [hJpos.ne',hΩpos.ne']
  exact he.trans hchart

end CriticalCollapse.RiiOwnerB
