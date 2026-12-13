module

public import CriticalCollapse.Proofs.CovRootB.Parametrization
public import CriticalCollapse.Proofs.BnChainB.EqualRadius

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BN-10, background radial gap. One-sided within-interval derivative bounds imply the
full lower gap, including the endpoints. -/
theorem bn10_background_gap {V₀ q : ℝ} {r : ℝ → ℝ}
    (_hV₀ : 0 < V₀) (hr : ContDiffOn ℝ 1 r (Icc 0 V₀))
    (hlower : ∀ x ∈ Icc 0 V₀, q ≤ derivWithin r (Icc 0 V₀) x)
    {a b : ℝ} (ha : a ∈ Icc 0 V₀) (hb : b ∈ Icc 0 V₀) (hab : a ≤ b) :
    q*(b-a) ≤ r b-r a := by
  apply (convex_Icc (0 : ℝ) V₀).mul_sub_le_image_sub_of_le_deriv
    hr.continuousOn ((hr.differentiableOn (by norm_num)).mono interior_subset)
    (fun x hx => ?_) a ha b hb hab
  rw [interior_Icc] at hx
  have he : deriv r x = derivWithin r (Icc 0 V₀) x :=
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  rw [he]
  exact hlower x ⟨hx.1.le,hx.2.le⟩

/-- Graph node BN-10, half-gap margin.
The radius error is absorbed with epsilon <= mu/C. Both the perturbed
margin and the old-width background margin are retained. -/
theorem bn10_margin {V₀ Vsharp Vflat q C ε : ℝ} {r re : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hflat : 0 ≤ Vflat) (hsharp : Vflat < Vsharp)
    (hwidth : Vsharp ≤ V₀) (hq : 0 < q) (hC : 0 < C)
    (hr : ContDiffOn ℝ 1 r (Icc 0 V₀))
    (hlower : ∀ x ∈ Icc 0 V₀, q ≤ derivWithin r (Icc 0 V₀) x)
    (heps : ε ≤ ((1/2)*q*(Vsharp-Vflat))/C)
    (herr : |re Vsharp-r Vsharp| ≤ C*ε) :
    let μ := (1/2)*q*(Vsharp-Vflat)
    0 < μ ∧ r Vflat+μ ≤ re Vsharp ∧
      q*(V₀-Vflat) ≤ r V₀-r Vflat ∧ 0 < q*(V₀-Vflat) := by
  dsimp only
  have hgap := bn10_background_gap hV₀ hr hlower ⟨hflat,hsharp.le.trans hwidth⟩
    ⟨hflat.trans hsharp.le,hwidth⟩ hsharp.le
  have hgap0 := bn10_background_gap hV₀ hr hlower ⟨hflat,hsharp.le.trans hwidth⟩
    ⟨hV₀.le,le_rfl⟩ (hsharp.le.trans hwidth)
  have herror := (le_div_iff₀ hC).mp heps
  have he := (abs_le.mp herr).1
  refine ⟨by positivity,by nlinarith,hgap0,?_⟩
  exact mul_pos hq (sub_pos.mpr (hsharp.trans_le hwidth))

/-- Graph node BN-10(iv), source radial inverse and actual scalar
. The C4 inverse is constructed from
the positive derivative; it is not supplied as a hypothesis. -/
theorem bn10_radial_inverse {u a Vsharp rIn μ : ℝ} {r φ : ℝ × ℝ → ℝ}
    (ha : a < Vsharp) (hrIn : 0 < rIn) (hμ : 0 < μ)
    (hr : ContDiffOn ℝ 4 (fun x => r (u,x)) (Icc a Vsharp))
    (hφ : ContDiffOn ℝ 3 (fun x => φ (u,x)) (Icc a Vsharp))
    (hpos : ∀ x ∈ Icc a Vsharp, 0 < derivWithin (fun y => r (u,y)) (Icc a Vsharp) x)
    (hcentre : r (u,a) = 0) (hmargin : rIn+μ ≤ r (u,Vsharp)) :
    StrictMonoOn (fun x => r (u,x)) (Icc a Vsharp) ∧
    BijOn (fun x => r (u,x)) (Icc a Vsharp) (Icc 0 (r (u,Vsharp))) ∧
    Icc (0 : ℝ) (rIn+μ) ⊆ Icc 0 (r (u,Vsharp)) ∧
    ContDiffOn ℝ 4 (Function.invFunOn (fun x => r (u,x)) (Icc a Vsharp))
      (Icc 0 (r (u,Vsharp))) ∧
    InvOn (Function.invFunOn (fun x => r (u,x)) (Icc a Vsharp)) (fun x => r (u,x))
      (Icc a Vsharp) (Icc 0 (r (u,Vsharp))) ∧
    ContDiffOn ℝ 3 (coneDatum u a Vsharp r φ) (Icc 0 rIn) := by
  obtain ⟨_,hmono,hbij,hsub,hinv,hdata,_⟩ :=
    CovRootB.covCutm_parametrization_of_inputs ha hrIn hμ ⟨hr,hφ,hpos⟩ hcentre hmargin
  refine ⟨hmono,hbij,hsub,hinv,?_,hdata⟩
  exact ⟨hmono.injOn.leftInvOn_invFunOn,hbij.surjOn.rightInvOn_invFunOn⟩

end CriticalCollapse.BnChainB
