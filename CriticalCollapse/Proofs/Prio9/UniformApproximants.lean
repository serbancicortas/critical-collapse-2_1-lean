module

public import CriticalCollapse.Proofs.Prio9.UniformMarching
public import CriticalCollapse.Proofs.Prio9.UniformTopBounds

@[expose] public section
namespace CriticalCollapse.Prio9
open Set B03265 B05274 BnChainA Bnc04b GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BN-07, uniform reference controls: ALL constants and widths
are chosen before the coordinate, datum and reference fields.
Analytic construction for uniform general-reference approximants. Construct each near-reference approximant and derive its
uniform C3/C4 bound on a common smaller quadrant. Widths and the bound
precede all approximant cone fields. No logarithmic or fifth-order
incompatibility input is required. This is an analytic intermediate. -/
theorem bn07_uniformApproximants {Λ η0 KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ η0 ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ η3 : ℝ, 0 < η3 ∧ η3 ≤ H ∧
    ∀ (c : ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hz : rS (c,c)=0)
    (_hu : partialU (centreTriangle (c-η0) (c+η0)) rS (c,c)=-(1/2:ℝ))
    (_hv : partialV (centreTriangle (c-η0) (c+η0)) rS (c,c)=(1/2:ℝ))
    (_hrS : ∀ p ∈ centreTriangle (c-η0) (c+η0), (p.2-p.1)/4 ≤ rS p)
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL)
    (_n3 : Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
    ∀ ρ : ℝ, 0 < ρ → ρ < H →
      ∀ rC ωC φC : ℝ → ℝ,
      ContDiffOn ℝ 4 rC (Icc 0 H) → ContDiffOn ℝ 3 ωC (Icc 0 H) →
      ContDiffOn ℝ 3 φC (Icc 0 H) →
      (∀ y ∈ Icc 0 ρ, rC y=rS (c,c+y) ∧
        ωC y=ωS (c,c+y) ∧ φC y=φS (c,c+y)) →
      YClass.ckNorm 3 H φC+YClass.ckNorm 3 H ωC+YClass.ckNorm 4 H rC ≤ KC+1 →
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin rC (Icc 0 H) y) →
      (∀ y ∈ Icc 0 H, derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y =
        derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) y+
          rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y)) →
      ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution 3 Λ (bncQuadrant c H)
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
        (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ),
          (X p).1=rS p ∧ (X p).2.1=ωS p ∧
          (X p).2.2=φS p) ∧
        (∀ y ∈ Icc 0 H, (X (c,c+y)).1=rC y ∧
          (X (c,c+y)).2.1=ωC y ∧ (X (c,c+y)).2.2=φC y) ∧
        Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => (X p).2.2)+
          Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => (X p).2.1)+
          Inv.fieldCkNorm 4 (bncQuadrant c η3) (fun p => (X p).1) ≤ C := by
  obtain ⟨B,_,ηm,hηm,hηm0,hMarch⟩ := bn07_uniformMarching hΛ hη0 hKC hKL
  obtain ⟨C,hC,η2,hη2,_,hBound⟩ := bn07_uniformTopBounds hΛ hη0 hKC hKL
  let H := min (min (ηm/2) (η2/2)) (1/(8*(KC+1)))
  have hH : 0 < H := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hHm : H ≤ ηm/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hH2 : H ≤ η2/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hH0 : H ≤ η0 := (by linarith : H ≤ ηm).trans hηm0
  obtain ⟨η3,hη3,hη3H,hTop⟩ := hBound H hH hH2
  refine ⟨C,hC,H,hH,hH0,min_le_right _ _,η3,hη3,hη3H,?_⟩
  intro c rS ωS φS hsS hz hu hv hrS n2 n3 ρ hρ hρH rC ωC φC cr cw cp he hn hslope hray
  obtain ⟨X,hX,hbase,hcone,_,_⟩ := hMarch c rS ωS φS hsS hz hu hv hrS n2 H hH hHm ρ hρ hρH rC ωC φC
    cr cw cp he hn hslope hray
  have logEq : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
    funext (fun _ => Real.log_exp _)
  have htrR : EqOn (fun y => (X (c,c+y)).1) rC (Icc 0 H) := fun y hy => (hcone y hy).1
  have htrW : EqOn (fun y => (X (c,c+y)).2.1) ωC (Icc 0 H) := fun y hy => (hcone y hy).2.1
  have htrF : EqOn (fun y => (X (c,c+y)).2.2) φC (Icc 0 H) := fun y hy => (hcone y hy).2.2
  have jets : ∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
      wordPartial (bncQuadrant c H) w (fun p => (X p).1) (u,c)=
        wordPartial (centreTriangle (c-η0) (c+η0))
          w (rS) (u,c) ∧
      wordPartial (bncQuadrant c H) w (fun p => (X p).2.1) (u,c)=
        wordPartial (centreTriangle (c-η0) (c+η0))
          w (ωS) (u,c) ∧
      wordPartial (bncQuadrant c H) w (fun p => (X p).2.2) (u,c)=
        wordPartial (centreTriangle (c-η0) (c+η0))
          w (φS) (u,c) := by
    have rr := hsS.2.2.2.1
    have ff := hsS.2.2.2.2.1
    have ww : ContDiffOn ℝ 3 ωS (centreTriangle (c-η0) (c+η0)) := by
      have hh := hsS.2.2.1.log (fun p _ => (Real.exp_pos (ωS p)).ne')
      have he : (fun p => Real.log (Real.exp (ωS p))) = ωS :=
        funext (fun _ => Real.log_exp _)
      rwa [he] at hh
    have cwx : ContDiffOn ℝ 3 (fun p => (X p).2.1) (bncQuadrant c H) := by
      have hh := hX.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
      rwa [logEq] at hh
    intro u hu w hw
    exact ⟨bnc09RpLoc_E1_jets_of_base hH hρ hH0 hρH.le (hX.2.2.2.1.of_le (by norm_num))
        (rr.of_le (by norm_num)) (fun p hp => (hbase p hp).1) u hu w hw,
      bnc09RpLoc_E1_jets_of_base hH hρ hH0 hρH.le cwx ww
        (fun p hp => (hbase p hp).2.1) u hu w hw,
      bnc09RpLoc_E1_jets_of_base hH hρ hH0 hρH.le hX.2.2.2.2.1 ff
        (fun p hp => (hbase p hp).2.2) u hu w hw⟩
  refine ⟨X,hX,hbase,hcone,?_⟩
  have hh := hTop c rS ωS φS hsS hz hu hv n2 n3 (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2)
    hX (by rw [logEq]; exact jets)
    (cp.congr htrF) (by simpa only [Real.log_exp] using cw.congr htrW) (cr.congr htrR)
    (by
      simp only [Real.log_exp]
      rw [Bnc293.bnc09RpLoc_ckNorm_congr htrF,Bnc293.bnc09RpLoc_ckNorm_congr htrW,
        Bnc293.bnc09RpLoc_ckNorm_congr htrR]
      exact hn)
  rwa [logEq] at hh

end CriticalCollapse.Prio9
