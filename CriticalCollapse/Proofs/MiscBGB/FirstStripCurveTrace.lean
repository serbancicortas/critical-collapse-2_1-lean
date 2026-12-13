module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211 NCData

/-- IIF-BG actual C-epsilon scalar trace (II-F-CLOSE section 2.1
S7): the complete U9 bounds and proved epsilon-curve inclusion give
the raw scalar-v estimate in the ambient physical domain. Every
inclusion and within-domain derivative restriction is internal, with
one constant/cutoff before epsilon, cone and curve parameter. -/
theorem bgSource_epsilonCurve_scalar_bound {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0, ∀ eps uIn : ℝ,
      0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      ∀ u ∈ Icc uIn (Elem.uEps eps),
        |partialV (B0.b0D uIn) (bgSourceScalar hn hΛ uIn)
            (u,vCurveEps (b0c n) Λ eps u)| ≤
          C * |u|^(-1/2:ℝ) * |vCurveEps (b0c n) Λ eps u|^(-1/2:ℝ) := by
  obtain ⟨C,hC,U0,hU0,hU01,hU0S,H⟩ := bgSource_regionI_bounds hn hΛ
  obtain ⟨U1,hU1,_,E,hE,hE16,HI⟩ :=
    bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min U0 (min U1 (u9SourceCutoff hn hΛ))
  have hU : 0 < U := lt_min hU0 (lt_min hU1 (u9SourceCutoff_spec hn hΛ).1)
  have hUU0 : U ≤ U0 := min_le_left _ _
  have hUU1 : U ≤ U1 := (min_le_right _ _).trans (min_le_left _ _)
  have hU9 : U ≤ u9SourceCutoff hn hΛ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,hU,hUU0.trans hU01,hUU0.trans hU0S,E,hE,hE16,C,hC,?_⟩
  intro eps uIn he heE huIn u hu
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1,hUU0.trans hU0S],huIn.2⟩
  let R := regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn
  let p : ℝ × ℝ := (u,vCurveEps (b0c n) Λ eps u)
  have hp : p ∈ R := HI eps uIn u he heE (hcut.trans hUU1) hu
  have hsub := bgSource_regionI_subset hn hΛ uIn
  have hpD := hsub hp
  have hparam := u9Source_parameter (Lambda := Λ) hn (b0Par_c_sq n hn)
  have hselected := u9Source_spec hn hΛ hparam huIn.2 (hcut.trans hU9)
  have hsol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
  have hd := Model2.partialV_subset hsub (hselected.1 2 le_rfl).2.1 hp
    (hsol.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have hb := (H uIn huIn.2 (hcut.trans hUU0) p hp).2.2.2.2.2.2.2.2.2
  have hh : |partialV (B0.b0D uIn) (bgSourceScalar hn hΛ uIn) p| ≤
      C * |p.1|^(-1/2:ℝ) * |p.2|^(-1/2:ℝ) := by
    rw [← hd]
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2),mul_assoc] using hb
  exact hh

end CriticalCollapse.MiscBGB
