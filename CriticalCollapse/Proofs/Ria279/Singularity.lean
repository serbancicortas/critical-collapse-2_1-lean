module

public import CriticalCollapse.Proofs.Riasm275.Trace

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology Riasm275

/-- Graph node P:main-proposition-region-i#singular-at-b-gamma
(arXiv v1 L.973–978; chosen reading S1): the actual centre scalar has the
stated absolute value and diverges in magnitude as the centre endpoint
is approached. For positive c the scalar itself tends to positive infinity.
Only the prescribed source trace is used; no extension premise is added. -/
theorem mainPropositionRegionI_singularAtBGamma {c uIn : ℝ}
    (hc : 3/4 ≤ c^2) (huIn : uIn < 0) {φ : ℝ × ℝ → ℝ}
    (htrace : ∀ t ∈ Ico uIn 0, φ (t,t) = phiCenterLog c t) :
    (∀ t ∈ Ico uIn 0, |φ (t,t)| = |c*Real.log (-t)|) ∧
      Tendsto (fun t => |φ (t,t)|) (𝓝[<] (0:ℝ)) atTop ∧
      (0 < c → Tendsto (fun t => φ (t,t)) (𝓝[<] (0:ℝ)) atTop) := by
  have hcn : c ≠ 0 := by intro h; simp only [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hc; norm_num at hc
  have he : (fun t => φ (t,t)) =ᶠ[𝓝[<] (0:ℝ)] phiCenterLog c := by
    filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
    exact htrace t ⟨ht.1.le,ht.2⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [htrace t ht]
    simp only [phiCenterLog,neg_mul,abs_neg]
  · exact (riaSg_log_abs hcn).congr' (he.mono (fun t ht => congrArg abs ht.symm))
  · intro hcpos
    exact (riaSg_log_pos hcpos).congr' he.symm

end CriticalCollapse.Ria279
