module

public import CriticalCollapse.Proofs.BnChainA.LimitConstruction
public import CriticalCollapse.Proofs.BnChainA.GeometryRestriction
public import CriticalCollapse.Proofs.BnChainA.DataRestriction
public import CriticalCollapse.Proofs.B05274.Root
public import CriticalCollapse.Proofs.BnChainA.NeighborhoodJets

@[expose] public section
namespace CriticalCollapse.Prio9
open Set Filter Topology GtCt14 B03265 BnChainA Bnc04b Bnc04d GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BN-07, general-reference limit:
a common width is fixed BEFORE every arbitrary reference and uniformly bounded actual approximants
base and converging cone data yield a C3/C4 limit, prescribed traces and
classical seam regularity. Nearly flat geometry is derived internally
from the actual corner normalization and norm bound. No special datum,
operator-convergence, limiting-field or top-jet assumption is supplied.
This analytic helper takes actual approximants, not a named predecessor. -/
theorem bn07_uniformLimit {Λ η0 C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) (hH0 : H ≤ η0)
 :
    ∃ (δ : ℝ) (_hδ : 0 < δ), δ ≤ H ∧
    ∀ (c : ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_rz : rS (c,c)=0)
    (_ru : partialU (centreTriangle (c-η0) (c+η0)) rS (c,c)=-(1/2:ℝ))
    (_rv : partialV (centreTriangle (c-η0) (c+η0)) rS (c,c)=(1/2:ℝ)),
    ∀ (rn ωn φn : ℕ → ℝ × ℝ → ℝ) (rC ωC φC : ℝ → ℝ),
    (∀ n,
      IsDoubleNullSolution 3 Λ (bncQuadrant (c) H)
        (fun p => Real.exp (ωn n p)) (rn n) (φn n)) →
    (∀ n,
      Inv.fieldCkNorm 3 (bncQuadrant (c) H) (φn n)+
        Inv.fieldCkNorm 3 (bncQuadrant (c) H) (ωn n)+
        Inv.fieldCkNorm 4 (bncQuadrant (c) H) (rn n) ≤ C) →
    (∀ n,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ H ∧
        EqOn (rn n) (rS) (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
        EqOn (ωn n) (ωS) (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
        EqOn (φn n) (φS) (Icc (c-H) c ×ˢ Icc c (c+ρ))) →
    (ContDiffOn ℝ 4 (rC) (Icc 0 H)) →
    (ContDiffOn ℝ 3 (ωC) (Icc 0 H)) →
    (ContDiffOn ℝ 3 (φC) (Icc 0 H)) →
    (Tendsto (fun n =>
      YClass.ckNorm 3 H ((fun y => φn n (c,c+y))-φC)+
      YClass.ckNorm 4 H ((fun y => rn n (c,c+y))-rC)+
      YClass.ckNorm 3 H ((fun y => ωn n (c,c+y))-ωC)) atTop (𝓝 0)) →
    ∃ (_hn : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c δ)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
      (_gn : ∀ n, CornerGeometry c δ (rn n) ((1-(27/1000:ℝ))/2) ((1+(27/1000:ℝ))/2)),
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 3 Λ (bncQuadrant c δ) (fun p => Real.exp (ω p)) r φ ∧
      ContDiffOn ℝ 3 ω (bncQuadrant c δ) ∧
      UniformJetLimit 4 (bncQuadrant c δ) (fun n => rn (σ n)) r ∧
      UniformJetLimit 3 (bncQuadrant c δ) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 3 (bncQuadrant c δ) (fun n => φn (σ n)) φ ∧
      (∀ u ∈ Icc (c-δ) c, r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c)) ∧
      (∀ y ∈ Icc 0 δ, r (c,c+y)=rC y ∧ ω (c,c+y)=ωC y ∧ φ (c,c+y)=φC y) ∧
      (∀ p ∈ bncQuadrant c δ, (p.2-p.1)/4 ≤ r p) ∧
      Inv.fieldCkNorm 3 (bncQuadrant c δ) φ+Inv.fieldCkNorm 3 (bncQuadrant c δ) ω+
        Inv.fieldCkNorm 4 (bncQuadrant c δ) r ≤ C ∧
      ContDiffOn ℝ 4 (fun p => if p.2 ≤ c then rS p else r p)
        (centreTriangle (c-δ) c ∪ bncQuadrant c δ) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then ωS p else ω p)
        (centreTriangle (c-δ) c ∪ bncQuadrant c δ) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then φS p else φ p)
        (centreTriangle (c-δ) c ∪ bncQuadrant c δ) := by
  obtain ⟨δ,hδ,hδH,hGeom⟩ := bnc09RpLoc_common_geometry C H hC hH
  refine ⟨δ,hδ,hδH,?_⟩
  intro c rS ωS φS hsS rz ru rv rn ωn φn rC ωC φC hs hb hbase hrC hwC hpC hcone
  have solH (n : ℕ) : IsDoubleNullSolution 3 Λ (bncQuadrant c H)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n) := hs n
  have rr (n : ℕ) : ContDiffOn ℝ 4 (rn n) (bncQuadrant c H) := (solH n).2.2.2.1
  have pp (n : ℕ) : ContDiffOn ℝ 3 (φn n) (bncQuadrant c H) := (solH n).2.2.2.2.1
  have ww (n : ℕ) : ContDiffOn ℝ 3 (ωn n) (bncQuadrant c H) := by
    have hh := (solH n).2.2.1.log (fun p _ => (Real.exp_pos (ωn n p)).ne')
    have he : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by
      funext p
      exact Real.log_exp _
    rwa [he] at hh
  have rs := hsS.2.2.2.1
  have ps := hsS.2.2.2.2.1
  have ws : ContDiffOn ℝ 3 ωS (centreTriangle (c-η0) (c+η0)) := by
    have hh := hsS.2.2.1.log (fun p _ => (Real.exp_pos (ωS p)).ne')
    have he : (fun p => Real.log (Real.exp (ωS p))) = ωS := funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have baseH (n : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ H ∧
      EqOn (rn n) rS (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
      EqOn (ωn n) ωS (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
      EqOn (φn n) φS (Icc (c-H) c ×ˢ Icc c (c+ρ)) := hbase n
  choose ρ hρ hρH er ew ep using baseH
  have corner (n : ℕ) : rn n (c,c)=0 ∧
      partialU (bncQuadrant c H) (rn n) (c,c)=-(1/2:ℝ) ∧
      partialV (bncQuadrant c H) (rn n) (c,c)=(1/2:ℝ) := by
    have hu : c ∈ Icc (c-H) c := ⟨by linarith,le_rfl⟩
    have jets := bnc09RpLoc_E1_jets_of_base hH (hρ n) hH0 (hρH n)
      ((rr n).of_le (by norm_num)) (rs.of_le (by norm_num)) (er n) c hu
    exact ⟨(er n ⟨hu,le_rfl,by linarith [hρ n]⟩).trans rz,
      (jets [true] (by decide)).trans ru,(jets [false] (by decide)).trans rv⟩
  have nr (n : ℕ) : Inv.fieldCkNorm 4 (bncQuadrant c H) (rn n) ≤ C := by
    have hh := hb n
    linarith [Inv.fieldCkNorm_nonneg 3 (bncQuadrant c H) (φn n),
      Inv.fieldCkNorm_nonneg 3 (bncQuadrant c H) (ωn n)]
  let gn (n : ℕ) := hGeom δ hδ le_rfl c (rn n) (rr n)
    (corner n).1 (corner n).2.1 (corner n).2.2 (nr n)
  have sub : bncQuadrant c δ ⊆ bncQuadrant c H := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2.1,by linarith [hp.2.2]⟩
  let hn (n : ℕ) := Model2.isDoubleNullSolution_mono (solH n) sub
    (bnc0904_closed_calculus c hδ).1
  have bounds (n : ℕ) : Inv.fieldCkNorm 3 (bncQuadrant c δ) (φn n)+
      Inv.fieldCkNorm 3 (bncQuadrant c δ) (ωn n)+
      Inv.fieldCkNorm 4 (bncQuadrant c δ) (rn n) ≤ C := by
    have restrict {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f (bncQuadrant c H)) :=
      bnc09RpLoc_fieldCkNorm_restrict (bnc0904_closed_calculus c hH).2
        (bnc0904_closed_calculus c hH).1 (bnc0904_closed_calculus c hδ).1 sub (le_refl k) hf
    exact (add_le_add (add_le_add (restrict (pp n)) (restrict (ww n))) (restrict (rr n))).trans
      (hb n)
  have baseδ (n : ℕ) : EqOn (rn n) rS (Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ)) ∧
      EqOn (ωn n) ωS (Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ)) ∧
      EqOn (φn n) φS (Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ)) := by
    have ss : Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ) ⊆ Icc (c-H) c ×ˢ Icc c (c+ρ n) := by
      intro p hp
      exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2.1,by linarith [hp.2.2,min_le_left (ρ n) δ]⟩
    exact ⟨(er n).mono ss,(ew n).mono ss,(ep n).mono ss⟩
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) (bncQuadrant c H) := by
    intro y hy
    exact ⟨⟨by linarith,le_rfl⟩,by linarith [hy.1],by linarith [hy.2]⟩
  have rt (n : ℕ) : ContDiffOn ℝ 4 (fun y => rn n (c,c+y)) (Icc 0 H) :=
    (rr n).comp (by fun_prop) hm
  have wt (n : ℕ) : ContDiffOn ℝ 3 (fun y => ωn n (c,c+y)) (Icc 0 H) :=
    (ww n).comp (by fun_prop) hm
  have pt (n : ℕ) : ContDiffOn ℝ 3 (fun y => φn n (c,c+y)) (Icc 0 H) :=
    (pp n).comp (by fun_prop) hm
  have lt := hcone
  have lr : Tendsto (fun n => YClass.ckNorm 4 H ((fun y => rn n (c,c+y))-rC)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => YClass.ckNorm_nonneg) _ lt
    intro n
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => φn n (c,c+y))-φC),
      YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => ωn n (c,c+y))-ωC)]
  have lw : Tendsto (fun n => YClass.ckNorm 3 H ((fun y => ωn n (c,c+y))-ωC)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => YClass.ckNorm_nonneg) _ lt
    intro n
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => φn n (c,c+y))-φC),
      YClass.ckNorm_nonneg (k := 4) (ℓ := H) (f := (fun y => rn n (c,c+y))-rC)]
  have lp : Tendsto (fun n => YClass.ckNorm 3 H ((fun y => φn n (c,c+y))-φC)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => YClass.ckNorm_nonneg) _ lt
    intro n
    linarith [YClass.ckNorm_nonneg (k := 4) (ℓ := H) (f := (fun y => rn n (c,c+y))-rC),
      YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => ωn n (c,c+y))-ωC)]
  have rlim := bnc09RpLoc_ckNorm_restrict_limit hδ hδH rt hrC lr
  have wlim := bnc09RpLoc_ckNorm_restrict_limit hδ hδH wt hwC lw
  have plim := bnc09RpLoc_ckNorm_restrict_limit hδ hδH pt hpC lp
  have isub : Icc (0:ℝ) δ ⊆ Icc 0 H := fun y hy => ⟨hy.1,hy.2.trans hδH⟩
  refine ⟨hn,gn,?_⟩
  exact bnc09RpLoc_limit_construction hδ (hδH.trans hH0) hC
    (by norm_num : (0:ℝ) ≤ 27/1000) le_rfl B05274.bnc0905_theta0.2.1
    B05274.bnc0905_theta0.2.2 hn gn bounds rs ws ps
    (hrC.mono isub) (hwC.mono isub) (hpC.mono isub)
    (fun n => lt_min (hρ n) hδ) (fun n => min_le_right (ρ n) δ)
    baseδ rlim wlim plim

end CriticalCollapse.Prio9
