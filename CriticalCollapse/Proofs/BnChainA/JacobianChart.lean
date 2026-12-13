module

public import CriticalCollapse.Proofs.BnChainA.JacobianLimit
public import CriticalCollapse.Proofs.B0ChainC.Background
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Bnc293.Primitive

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0

/-- The integrand defining the outgoing coordinate of BN-10(i),
 and TeX L.2686–2688, extended to [0,V0]
as at TeX L.2779. Gamma is the chart-invariant lapse/radius-slope ratio;
the radius slope uses the frozen within-domain partial derivative. -/
noncomputable def bnTildeJacobian (n : ℕ) (uIn V0 : ℝ)
    (Ω r : ℝ × ℝ → ℝ) (ε V : ℝ) : ℝ :=
  (2*|Elem.uEps ε|^(Elem.b0c n^2)/
    (Ω (Elem.uEps ε,V)/partialV (regionExt uIn V0) r (Elem.uEps ε,V)))^(ε*(2-ε))

/-- The actual outgoing coordinate of BN-10(i),, TeX L.2686–2688 and its extension at L.2779. -/
noncomputable def bnTildeV (n : ℕ) (uIn V0 : ℝ)
    (Ω r : ℝ × ℝ → ℝ) (ε V : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..V, bnTildeJacobian n uIn V0 Ω r ε t

/-- Graph node BN-10#i, calculus of the defined coordinate
(TeX L.2686–2688, L.2779): its derivative on the closed interval,
including both one-sided endpoints, equals the displayed integrand. -/
theorem bn10i_coordinate_derivative {n : ℕ} {uIn V0 ε : ℝ}
    {Ω r : ℝ × ℝ → ℝ} (hV0 : 0 < V0)
    (hu : Elem.uEps ε ∈ Ico uIn 0)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt uIn V0))
    (hr : ContDiffOn ℝ 4 r (regionExt uIn V0))
    (hΩpos : ∀ V ∈ Icc 0 V0, 0 < Ω (Elem.uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V0, 0 < partialV (regionExt uIn V0) r (Elem.uEps ε,V)) :
    ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (bnTildeV n uIn V0 Ω r ε)
        (bnTildeJacobian n uIn V0 Ω r ε V) (Icc 0 V0) V ∧
      derivWithin (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) V =
        bnTildeJacobian n uIn V0 Ω r ε V := by
  have hE : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hD : UniqueDiffOn ℝ (regionExt uIn V0) := by
    rw [hE]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
  have hm : MapsTo (fun V : ℝ => (Elem.uEps ε,V)) (Icc 0 V0) (regionExt uIn V0) :=
    fun V hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hline : ContinuousOn (fun V : ℝ => (Elem.uEps ε,V)) (Icc 0 V0) := by fun_prop
  have hΩc := hΩ.continuousOn.comp hline hm
  have hrc := (Calc.contDiffOn_partialV hD hr).continuousOn.comp hline hm
  have hγ : ContinuousOn
      (fun V => Ω (Elem.uEps ε,V)/partialV (regionExt uIn V0) r (Elem.uEps ε,V))
      (Icc 0 V0) := hΩc.div hrc (fun V hV => (hrpos V hV).ne')
  have hb : ContinuousOn (fun V => 2*|Elem.uEps ε|^(Elem.b0c n^2)/
      (Ω (Elem.uEps ε,V)/partialV (regionExt uIn V0) r (Elem.uEps ε,V))) (Icc 0 V0) :=
    continuousOn_const.div hγ (fun V hV => (div_pos (hΩpos V hV) (hrpos V hV)).ne')
  have hj : ContinuousOn (bnTildeJacobian n uIn V0 Ω r ε) (Icc 0 V0) := by
    apply hb.rpow_const
    intro V hV
    left
    apply ne_of_gt
    have hU : 0 < |Elem.uEps ε| := abs_pos.mpr hu.2.ne
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hU _))
      (div_pos (hΩpos V hV) (hrpos V hV))
  intro V hV
  have hd := Bnc293.bnc09RpLoc_primitive_deriv hV0 hj hV
  exact ⟨hd,hd.derivWithin (uniqueDiffOn_Icc hV0 V hV)⟩

/-- Graph node BN-10#i, endpoint consequence: uniform convergence of the derivatives gives the stated
rescaling of the endpoint width. The mean-value estimate works on
the closed interval with its within-domain derivatives. -/
theorem bn10i_endpoint_limit {V0 L : ℝ} (hV0 : 0 < V0)
    {F j : ℝ → ℝ → ℝ} (hzero : ∀ ε, F ε 0 = 0)
    (hDer : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (F ε) (j ε V) (Icc 0 V0) V)
    (hj : TendstoUniformlyOn j (fun _ => L) (𝓝[>] 0) (Icc 0 V0)) :
    Tendsto (fun ε => F ε V0) (𝓝[>] 0) (𝓝 (L*V0)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have he := Metric.tendstoUniformlyOn_iff.mp hj (δ/(2*V0)) (by positivity)
  filter_upwards [hDer,he] with ε hd heε
  have hdiff (V : ℝ) (hV : V ∈ Icc 0 V0) :=
    (hd V hV).sub ((hasDerivWithinAt_id V (Icc 0 V0)).const_mul L)
  have hb (V : ℝ) (hV : V ∈ Icc 0 V0) : |j ε V-L| ≤ δ/(2*V0) := by
    have hh := heε V hV
    rw [Real.dist_eq,abs_sub_comm] at hh
    exact hh.le
  have hm := (convex_Icc (0:ℝ) V0).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff (fun V hV => by simpa only [Real.norm_eq_abs,mul_one] using hb V hV)
    (show (0:ℝ) ∈ Icc 0 V0 from ⟨le_rfl,hV0.le⟩)
    (show V0 ∈ Icc 0 V0 from ⟨hV0.le,le_rfl⟩)
  have hm' : |F ε V0-L*V0| ≤ δ/2 := by
    change |(F ε V0-L*V0)-(F ε 0-L*0)| ≤ δ/(2*V0)*|V0-0| at hm
    have heq : δ/(2*V0)*V0 = δ/2 := by field_simp
    simpa only [hzero,mul_zero,sub_zero,abs_of_pos hV0,heq] using hm
  rw [Real.dist_eq]
  exact hm'.trans_lt (by linarith)

end CriticalCollapse.BnChainA
