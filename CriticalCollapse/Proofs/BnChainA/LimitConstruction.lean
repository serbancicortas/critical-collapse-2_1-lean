module

public import CriticalCollapse.Proofs.BnChainA.QuadrantLimit
public import CriticalCollapse.Proofs.BnChainA.MetricClosure
public import CriticalCollapse.Proofs.BnChainA.SeamLimit
public import CriticalCollapse.Proofs.BnChainA.NormLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 CentreExt Bnc04b Bnc04d

/-- Graph node BNC09-Rp-LOC#limit-c3, assembled analytic construction
. The actual uniformly bounded approximant
solutions and prescribed data produce one common subsequence, the
classical limiting solution, all top-jet convergence, the unchanged
norm bound and the reference pasting. No limiting field, limiting
equation, operator convergence, forcing convergence, top Cauchy
statement or seam derivative is supplied as an input. Instantiation
on the canonical family and the complete graph predecessors is separate. -/
theorem bnc09RpLoc_limit_construction {c η η₀ Λ θ θ₀ C : ℝ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ₀)/(1-θ₀))^4 ≤ 1/2)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {rS ωS φS : ℝ × ℝ → ℝ}
    {rC ωC φC : ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c η)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (gn : ∀ n, CornerGeometry c η (rn n) ((1-θ)/2) ((1+θ)/2))
    (hbound : ∀ n, Inv.fieldCkNorm 3 (bncQuadrant c η) (φn n)+
      Inv.fieldCkNorm 3 (bncQuadrant c η) (ωn n)+
      Inv.fieldCkNorm 4 (bncQuadrant c η) (rn n) ≤ C)
    (hrS : ContDiffOn ℝ 4 rS (centreTriangle (c-η₀) (c+η₀)))
    (hwS : ContDiffOn ℝ 3 ωS (centreTriangle (c-η₀) (c+η₀)))
    (hpS : ContDiffOn ℝ 3 φS (centreTriangle (c-η₀) (c+η₀)))
    (hrC : ContDiffOn ℝ 4 rC (Icc 0 η))
    (hwC : ContDiffOn ℝ 3 ωC (Icc 0 η))
    (hpC : ContDiffOn ℝ 3 φC (Icc 0 η))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρη : ∀ n, ρ n ≤ η)
    (hbase : ∀ n, EqOn (rn n) rS (Icc (c-η) c ×ˢ Icc c (c+ρ n)) ∧
      EqOn (ωn n) ωS (Icc (c-η) c ×ˢ Icc c (c+ρ n)) ∧
      EqOn (φn n) φS (Icc (c-η) c ×ˢ Icc c (c+ρ n)))
    (hrcone : Tendsto (fun n => YClass.ckNorm 4 η
      ((fun y => rn n (c,c+y))-rC)) atTop (𝓝 0))
    (hwcone : Tendsto (fun n => YClass.ckNorm 3 η
      ((fun y => ωn n (c,c+y))-ωC)) atTop (𝓝 0))
    (hpcone : Tendsto (fun n => YClass.ckNorm 3 η
      ((fun y => φn n (c,c+y))-φC)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 3 Λ (bncQuadrant c η) (fun p => Real.exp (ω p)) r φ ∧
      ContDiffOn ℝ 3 ω (bncQuadrant c η) ∧
      UniformJetLimit 4 (bncQuadrant c η) (fun n => rn (σ n)) r ∧
      UniformJetLimit 3 (bncQuadrant c η) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 3 (bncQuadrant c η) (fun n => φn (σ n)) φ ∧
      (∀ u ∈ Icc (c-η) c, r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c)) ∧
      (∀ y ∈ Icc 0 η, r (c,c+y)=rC y ∧ ω (c,c+y)=ωC y ∧ φ (c,c+y)=φC y) ∧
      (∀ p ∈ bncQuadrant c η, (p.2-p.1)/4 ≤ r p) ∧
      Inv.fieldCkNorm 3 (bncQuadrant c η) φ+Inv.fieldCkNorm 3 (bncQuadrant c η) ω+
        Inv.fieldCkNorm 4 (bncQuadrant c η) r ≤ C ∧
      ContDiffOn ℝ 4 (fun p => if p.2 ≤ c then rS p else r p)
        (centreTriangle (c-η) c ∪ bncQuadrant c η) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then ωS p else ω p)
        (centreTriangle (c-η) c ∪ bncQuadrant c η) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then φS p else φ p)
        (centreTriangle (c-η) c ∪ bncQuadrant c η) := by
  let Q := bncQuadrant c η
  have hrn (n : ℕ) : ContDiffOn ℝ 4 (rn n) Q := (hs n).2.2.2.1
  have hwn (n : ℕ) : ContDiffOn ℝ 3 (ωn n) Q := by
    have hh := (hs n).2.2.1.log (fun p _ => (Real.exp_pos (ωn n p)).ne')
    have he : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by funext p; exact Real.log_exp _
    rwa [he] at hh
  have hpn (n : ℕ) : ContDiffOn ℝ 3 (φn n) Q := (hs n).2.2.2.2.1
  obtain ⟨σ,r,ω,φ,hσ,hr,hw,hp,lr,lw,lp⟩ :=
    bnc09RpLoc_compact_subsequence hη hC hrn hwn hpn hbound
  have hrcone' := hrcone.comp hσ.tendsto_atTop
  have hwcone' := hwcone.comp hσ.tendsto_atTop
  have hpcone' := hpcone.comp hσ.tendsto_atTop
  obtain ⟨hsol,hw3,ed,cd,gr,lp3⟩ := bnc09RpLoc_quadrant_limit_of_data hη hηη₀
    hθ hθθ₀ hθ₀ hsmall (fun n => hs (σ n)) (fun n => gn (σ n)) hr hw hp lr lw lp
    hrS hwS hpS hrC hwC hpC (fun n => hρ (σ n)) (fun n => hρη (σ n))
    (fun n => hbase (σ n)) hrcone' hwcone' hpcone'
  have bottom (n : ℕ) (u : ℝ) (hu : u ∈ Icc (c-η) c) :
      rn (σ n) (u,c)=rn (σ 0) (u,c) ∧ ωn (σ n) (u,c)=ωn (σ 0) (u,c) := by
    have hn : (u,c) ∈ Icc (c-η) c ×ˢ Icc c (c+ρ (σ n)) := ⟨hu,le_rfl,by linarith [hρ (σ n)]⟩
    have hz : (u,c) ∈ Icc (c-η) c ×ˢ Icc c (c+ρ (σ 0)) := ⟨hu,le_rfl,by linarith [hρ (σ 0)]⟩
    exact ⟨((hbase (σ n)).1 hn).trans ((hbase (σ 0)).1 hz).symm,
      ((hbase (σ n)).2.1 hn).trans ((hbase (σ 0)).2.1 hz).symm⟩
  obtain ⟨lw3,lr4⟩ := bnc09RpLoc_metric_jet_limits hη (fun n => hs (σ n)) hsol
    lr lw lp3 hrC hwC bottom hrcone' hwcone'
  have cp : ContDiffOn ℝ 3 φ Q := hsol.2.2.2.2.1
  have cr : ContDiffOn ℝ 4 r Q := hsol.2.2.2.1
  have hq := (bnc0904_closed_calculus c hη).1
  have hc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have pn := bnc09RpLoc_ckNorm_limit hc hq (fun n => hpn (σ n)) cp lp3
  have wn := bnc09RpLoc_ckNorm_limit hc hq (fun n => hwn (σ n)) hw3 lw3
  have rn' := bnc09RpLoc_ckNorm_limit hc hq (fun n => hrn (σ n)) cr lr4
  have normbound := le_of_tendsto ((pn.add wn).add rn')
    (Eventually.of_forall (fun n => hbound (σ n)))
  have pasteR := bnc09RpLoc_paste_reference hη hηη₀ (fun n => hrn (σ n)) cr hrS lr4
    (fun n => hρ (σ n)) (fun n => hρη (σ n)) (fun n => (hbase (σ n)).1)
  have pasteW := bnc09RpLoc_paste_reference hη hηη₀ (fun n => hwn (σ n)) hw3 hwS lw3
    (fun n => hρ (σ n)) (fun n => hρη (σ n)) (fun n => (hbase (σ n)).2.1)
  have pasteP := bnc09RpLoc_paste_reference hη hηη₀ (fun n => hpn (σ n)) cp hpS lp3
    (fun n => hρ (σ n)) (fun n => hρη (σ n)) (fun n => (hbase (σ n)).2.2)
  refine ⟨σ,r,ω,φ,hσ,hsol,hw3,lr4,lw3,lp3,ed,cd,?_,normbound,pasteR.1,pasteW.1,pasteP.1⟩
  intro p hp'
  have hh := (bnc0904_radius_comparison gr hp').1
  have gap : 0 ≤ p.2-p.1 := by linarith [hp'.1.2,hp'.2.1]
  have ht : 0 ≤ 1/2-θ := by linarith
  nlinarith [mul_nonneg ht gap]

end CriticalCollapse.BnChainA
