module

public import CriticalCollapse.Proofs.Mgapp295.DataLapse

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set

/-- Graph node MG-APP-DATA#gauge-lapse:
in an arbitrary nondegenerate cone chart the model squared lapse times
the radius Jacobian solves exactly the prescribed Raychaudhuri equation.
The target model radius is the full cone endpoint, so this applies to both
overlapping source charts without resetting the normalization. -/
theorem mgAppData_rayModel {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {R ε : ℝ} (hR : 0 < R) {f p d : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f I) (_hp : ContDiffOn ℝ 3 p I)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hmap : MapsTo f I (Icc 0 R))
    (hpos : ∀ x ∈ I, 0 < derivWithin f I x)
    (htrace : ∀ x ∈ I, d (f x) = (1-ε)*p x) :
    ContDiffOn ℝ 3 (fun x => 2 * derivWithin f I x * Elem.dataOmega2 R d (f x)) I ∧
    (∀ x ∈ I, 0 < 2 * derivWithin f I x * Elem.dataOmega2 R d (f x)) ∧
    ∀ x ∈ I,
      HasDerivWithinAt
        (fun y => Real.log (2 * derivWithin f I y * Elem.dataOmega2 R d (f y)))
        ((derivWithin (derivWithin f I) I x + f x * ((1-ε)*derivWithin p I x)^2) /
          derivWithin f I x) I x := by
  let F := fun x => 2 * derivWithin f I x * Elem.dataOmega2 R d (f x)
  have hfc : ContDiffOn ℝ 3 (derivWithin f I) I := hf.derivWithin hI (by norm_num)
  have hmodel := Mgapp295.mgAppData_modelLapse hR hd
  have hFc : ContDiffOn ℝ 3 F I :=
    (contDiffOn_const.mul hfc).mul (hmodel.1.comp (hf.of_le (by norm_num)) hmap)
  have hFpos : ∀ x ∈ I, 0 < F x := fun x hx =>
    mul_pos (mul_pos (by norm_num) (hpos x hx)) (Elem.dataOmega2_pos _ _ _)
  have hchain : ∀ x ∈ I,
      derivWithin d (Icc 0 R) (f x) * derivWithin f I x = (1-ε)*derivWithin p I x := by
    intro x hx
    have hh := ((hd.differentiableOn (by norm_num) (f x) (hmap hx)).hasDerivWithinAt.comp x
      (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt hmap)
    have he : ∀ y ∈ I, (d ∘ f) y = (1-ε)*p y := htrace
    have hder := (hh.congr (fun y hy => (he y hy).symm) (he x hx).symm).derivWithin (hI x hx)
    rw [derivWithin_const_mul_field] at hder
    exact hder.symm
  refine ⟨hFc,hFpos,?_⟩
  intro x hx
  have h1 := (((hfc.differentiableOn (by norm_num) x hx).hasDerivWithinAt).const_mul 2).log
    (mul_pos (by norm_num) (hpos x hx)).ne'
  have h2 := (hmodel.2.2 (f x) (hmap hx)).comp x
    (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt hmap
  have he : ∀ y ∈ I, Real.log (F y) =
      Real.log (2 * derivWithin f I y) + Real.log (Elem.dataOmega2 R d (f y)) := by
    intro y hy
    exact Real.log_mul (mul_pos (by norm_num) (hpos y hy)).ne'
      (Elem.dataOmega2_pos _ _ _).ne'
  convert (h1.add h2).congr (fun y hy => he y hy) (he x hx) using 1
  rw [← hchain x hx]
  field_simp [(hpos x hx).ne']

/-- Graph node MG-APP-DATA#gauge-lapse:
two positive squared lapses with the same within-domain logarithmic derivative
and the same value at the left endpoint agree on the full closed chart. -/
theorem mgAppData_rayUnique {a b : ℝ} {L F q : ℝ → ℝ}
    (hL : ∀ x ∈ Icc a b, 0 < L x) (hF : ∀ x ∈ Icc a b, 0 < F x)
    (hdL : ∀ x ∈ Icc a b, HasDerivWithinAt (fun y => Real.log (L y)) (q x) (Icc a b) x)
    (hdF : ∀ x ∈ Icc a b, HasDerivWithinAt (fun y => Real.log (F y)) (q x) (Icc a b) x)
    (hbase : L a = F a) : EqOn L F (Icc a b) := by
  have heq : ∀ x ∈ Icc a b, Real.log (L x) = Real.log (F x) := by
    apply eq_of_has_deriv_right_eq
    · intro x hx
      exact (hdL x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    · intro x hx
      exact (hdF x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    · exact fun x hx => (hdL x hx).continuousWithinAt
    · exact fun x hx => (hdF x hx).continuousWithinAt
    · rw [hbase]
  exact fun x hx => Real.log_injOn_pos (hL x hx) (hF x hx) (heq x hx)

/-- Graph node MG-APP-DATA#gauge-lapse:
the same uniqueness principle on the smooth half-open interior chart. -/
theorem mgAppData_rayUnique_halfOpen {a b : ℝ} {L F q : ℝ → ℝ}
    (hL : ∀ x ∈ Ico a b, 0 < L x) (hF : ∀ x ∈ Ico a b, 0 < F x)
    (hdL : ∀ x ∈ Ico a b, HasDerivWithinAt (fun y => Real.log (L y)) (q x) (Ico a b) x)
    (hdF : ∀ x ∈ Ico a b, HasDerivWithinAt (fun y => Real.log (F y)) (q x) (Ico a b) x)
    (hbase : L a = F a) : EqOn L F (Ico a b) := by
  intro x hx
  have hsub : Icc a x ⊆ Ico a b := fun y hy => ⟨hy.1,hy.2.trans_lt hx.2⟩
  exact mgAppData_rayUnique (fun y hy => hL y (hsub hy)) (fun y hy => hF y (hsub hy))
    (fun y hy => (hdL y (hsub hy)).mono hsub) (fun y hy => (hdF y (hsub hy)).mono hsub)
    hbase ⟨hx.1,le_rfl⟩

end CriticalCollapse.MgEndA
