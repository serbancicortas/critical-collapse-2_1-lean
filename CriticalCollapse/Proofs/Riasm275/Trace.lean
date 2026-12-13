module

public import CriticalCollapse.Proofs.Riabc272.RegionRegular
public import CriticalCollapse.Section3.PhiCenterLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace CriticalCollapse.Riasm275
open Set Filter Topology Riabc272 Ri211

/-- Graph node RIA-SG, S1: the prescribed centre
trace tends to positive infinity for positive c. -/
theorem riaSg_log_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (phiCenterLog c) (𝓝[<] (0 : ℝ)) atTop := by
  change Tendsto (fun t => -c*Real.log (-t)) _ _
  simpa only [Real.log_neg_eq_log] using
    Real.tendsto_log_nhdsLT_zero.const_mul_atBot_of_neg (neg_neg_of_pos hc)

/-- Graph node RIA-SG, S1 (graph either-sign clause):
the prescribed centre trace tends to negative infinity for negative c. -/
theorem riaSg_log_neg {c : ℝ} (hc : c < 0) :
    Tendsto (phiCenterLog c) (𝓝[<] (0 : ℝ)) atBot := by
  change Tendsto (fun t => -c*Real.log (-t)) _ _
  simpa only [Real.log_neg_eq_log] using
    Real.tendsto_log_nhdsLT_zero.const_mul_atBot (neg_pos.mpr hc)

/-- Graph node RIA-SG, S1: the absolute centre
trace diverges for every nonzero c, including the source's either-sign scope. -/
theorem riaSg_log_abs {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t => |phiCenterLog c t|) (𝓝[<] (0 : ℝ)) atTop := by
  simpa only [phiCenterLog,Real.log_neg_eq_log,abs_mul,abs_neg,Function.comp_def] using
    (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsLT_zero).const_mul_atTop
      (abs_pos.mpr hc)

/-- Graph node RIA-SG, centre inclusion: under
P1 the entire prescribed centre interval lies in the general-K Region I. -/
theorem riaSg_diagonal_mem {d K uIn t : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1)
    (ht : t ∈ Ico uIn 0) : (t,t) ∈ regionK d K uIn := by
  have hU : 0 < |t| := abs_pos.mpr ht.2.ne
  have habs : |t| ≤ |uIn| := by
    rw [abs_of_neg ht.2,abs_of_neg huIn]
    linarith only [ht.1]
  have hsmall : K*|t|^(d+1) < 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) hK.le).trans_lt hP1
  have hh := mul_lt_mul_of_pos_right hsmall hU
  have hex : |t|^(d+2) = |t|^(d+1)*|t| := by
    rw [show d+2 = (d+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
  refine ⟨ht.1,ht.2,le_rfl,?_⟩
  rw [hex] at *
  have hab := abs_of_neg ht.2
  dsimp only
  nlinarith only [hh,hab]

/-- Graph node RIA-SG, S2: no function continuous
on a set containing Region I and b_Gamma agrees with the scalar there.
Only the actual centre values are used, with no extension hypothesis on
any derivative or global regularity assumption. -/
theorem riaSg_noContinuousExtension {d K uIn c : ℝ} (hd : 0 ≤ d)
    (hK : 0 < K) (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1)
    (hc : c ≠ 0) {φ : ℝ × ℝ → ℝ}
    (htrace : ∀ t ∈ Ico uIn 0, φ (t,t) = phiCenterLog c t) :
    ∀ S : Set (ℝ × ℝ), regionK d K uIn ⊆ S → (0,0) ∈ S →
      ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F φ (regionK d K uIn) := by
  intro S hRS h0 ⟨F,hF,he⟩
  have hevent : ∀ᶠ t in 𝓝[<] (0 : ℝ), (t,t) ∈ regionK d K uIn := by
    filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
    exact riaSg_diagonal_mem hd hK huIn hP1 ⟨ht.1.le,ht.2⟩
  have hdiag : Tendsto (fun t : ℝ => (t,t)) (𝓝[<] 0) (𝓝[S] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,hevent.mono fun t ht => hRS ht⟩
  have hlim : Tendsto (fun t => |F (t,t)|) (𝓝[<] (0 : ℝ)) (𝓝 |F (0,0)|) :=
    ((hF (0,0) h0).tendsto.comp hdiag).abs
  have heq : (fun t => |F (t,t)|) =ᶠ[𝓝[<] (0 : ℝ)]
      (fun t => |phiCenterLog c t|) := by
    filter_upwards [Ioo_mem_nhdsLT huIn,hevent] with t ht hR
    rw [he hR,htrace t ⟨ht.1.le,ht.2⟩]
  exact not_tendsto_nhds_of_tendsto_atTop ((riaSg_log_abs hc).congr' heq.symm) _ hlim

/-- Graph node RIA-SG, S3 limit: the scalar-curvature
centre expression tends to negative infinity for either sign of nonzero c. -/
theorem riaSg_curvature_limit {Λ c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ => 6*Λ-c^2/t^2) (𝓝[<] 0) atBot := by
  have hsq : Tendsto (fun t : ℝ => t⁻¹*t⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsLT_zero.atBot_mul_atBot₀ tendsto_inv_nhdsLT_zero
  have hneg := hsq.const_mul_atTop_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hc))
  have hh := tendsto_atBot_add_const_left (𝓝[<] (0 : ℝ)) (6*Λ) hneg
  convert hh using 1
  ext t
  simp only [div_eq_mul_inv]
  ring

end CriticalCollapse.Riasm275
