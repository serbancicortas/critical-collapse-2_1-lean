module

public import CriticalCollapse.Proofs.BnChainA.EdgeDataLimit
public import CriticalCollapse.Proofs.BnChainA.ScalarLoopRegularity
public import CriticalCollapse.Proofs.BnChainA.WaveRegularity

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Bnc04b Bnc04c Bnc04d Bnc04e CentreExt

/-- Graph node BNC09-Rp-LOC#limit-c3, literal characteristic data
: the extracted value limit retains both the fixed
bottom data and the Ck-convergent prescribed outgoing data. -/
theorem bnc09RpLoc_characteristic_values {c η : ℝ} {k : ℕ}
    (hη : 0 < η) {fn : ℕ → ℝ × ℝ → ℝ} {f fS : ℝ × ℝ → ℝ} {fC : ℝ → ℝ}
    (hl : TendstoUniformlyOn fn f atTop (bncQuadrant c η))
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (bncQuadrant c η))
    (hfC : ContDiffOn ℝ k fC (Icc 0 η))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n)
    (hbase : ∀ n, EqOn (fn n) fS (Icc (c-η) c ×ˢ Icc c (c+ρ n)))
    (hc : Tendsto (fun n => YClass.ckNorm k η
      ((fun y => fn n (c,c+y))-fC)) atTop (𝓝 0)) :
    (∀ u ∈ Icc (c-η) c, f (u,c)=fS (u,c)) ∧
    (∀ y ∈ Icc 0 η, f (c,c+y)=fC y) := by
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 η) (bncQuadrant c η) := by
    intro y hy
    exact ⟨⟨by linarith,le_rfl⟩,by linarith [hy.1],by linarith [hy.2]⟩
  have htr (n : ℕ) : ContDiffOn ℝ k (fun y => fn n (c,c+y)) (Icc 0 η) :=
    (hfn n).comp (by fun_prop) hm
  have hc0 := bnc09RpLoc_ckNorm_jet_limit hη (Nat.zero_le k) htr hfC hc
  constructor
  · intro u hu
    have hp : (u,c) ∈ bncQuadrant c η := ⟨hu,le_rfl,by linarith⟩
    have he : (fun n => fn n (u,c)) = fun _ => fS (u,c) := by
      funext n
      exact hbase n ⟨hu,le_rfl,by linarith [hρ n]⟩
    have hh := hl.tendsto_at hp
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · intro y hy
    exact tendsto_nhds_unique (hl.tendsto_at (hm hy)) (hc0.tendsto_at hy)

/-- Graph node BNC09-Rp-LOC#limit-c3, assembled quadrant regularity
. From the actual C2/C3 compactness limit and
prescribed data, derive the actual C3 solution (C4 radius), both data
traces and full scalar third-jet convergence. The operator and forcing
limits, continuous corner jets and metric regularity are proved internally.
Triangle pasting and metric top-jet convergence are separate obligations. -/
theorem bnc09RpLoc_quadrant_limit_of_data {c η η₀ Λ θ θ₀ : ℝ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀)
    (hθ : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ₀)/(1-θ₀))^4 ≤ 1/2)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r ω φ rS ωS φS : ℝ × ℝ → ℝ}
    {rC ωC φC : ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c η)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (gn : ∀ n, CornerGeometry c η (rn n) ((1-θ)/2) ((1+θ)/2))
    (hr : ContDiffOn ℝ 3 r (bncQuadrant c η))
    (hw : ContDiffOn ℝ 2 ω (bncQuadrant c η))
    (hp : ContDiffOn ℝ 2 φ (bncQuadrant c η))
    (lr : UniformJetLimit 3 (bncQuadrant c η) rn r)
    (lw : UniformJetLimit 2 (bncQuadrant c η) ωn ω)
    (lp : UniformJetLimit 2 (bncQuadrant c η) φn φ)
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
    IsDoubleNullSolution 3 Λ (bncQuadrant c η) (fun p => Real.exp (ω p)) r φ ∧
    ContDiffOn ℝ 3 ω (bncQuadrant c η) ∧
    (∀ u ∈ Icc (c-η) c, r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c)) ∧
    (∀ y ∈ Icc 0 η, r (c,c+y)=rC y ∧ ω (c,c+y)=ωC y ∧ φ (c,c+y)=φC y) ∧
    CornerGeometry c η r ((1-θ)/2) ((1+θ)/2) ∧
    UniformJetLimit 3 (bncQuadrant c η) φn φ := by
  let Q := bncQuadrant c η
  have hQ := (bnc0904_closed_calculus c hη).1
  have hrn (n : ℕ) : ContDiffOn ℝ 4 (rn n) Q := (hs n).2.2.2.1
  have hwn (n : ℕ) : ContDiffOn ℝ 3 (ωn n) Q := by
    have hh := (hs n).2.2.1.log (fun p _ => (Real.exp_pos (ωn n p)).ne')
    have he : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by funext p; exact Real.log_exp _
    rwa [he] at hh
  have hpn (n : ℕ) : ContDiffOn ℝ 3 (φn n) Q := (hs n).2.2.2.2.1
  have rd := bnc09RpLoc_characteristic_values hη lr.tendsto hrn hrC
    (fun n => (hρ n).le) (fun n => (hbase n).1) hrcone
  have wd := bnc09RpLoc_characteristic_values hη lw.tendsto hwn hwC
    (fun n => (hρ n).le) (fun n => (hbase n).2.1) hwcone
  have pd := bnc09RpLoc_characteristic_values hη lp.tendsto hpn hpC
    (fun n => (hρ n).le) (fun n => (hbase n).2.2) hpcone
  have gr : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2) := by
    refine ⟨hr,?_,by linarith,?_⟩
    · have hc : (c,c) ∈ Q := ⟨⟨by linarith,le_rfl⟩,le_rfl,by linarith⟩
      have hh := lr.tendsto.tendsto_at hc
      have he : (fun n => rn n (c,c))=fun _ => (0:ℝ) := funext (fun n => (gn n).corner)
      rw [he] at hh
      exact tendsto_nhds_unique hh tendsto_const_nhds
    · intro p hp'
      have hU := (lr.2.1.tendsto.tendsto_at hp').neg
      have hV := lr.2.2.tendsto.tendsto_at hp'
      exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hU
          (Eventually.of_forall (fun n => ((gn n).slopes p hp').1)),
        le_of_tendsto hU (Eventually.of_forall (fun n => ((gn n).slopes p hp').2.1)),
        le_of_tendsto_of_tendsto tendsto_const_nhds hV
          (Eventually.of_forall (fun n => ((gn n).slopes p hp').2.2.1)),
        le_of_tendsto hV (Eventually.of_forall (fun n => ((gn n).slopes p hp').2.2.2))⟩
  have hedges := bnc09RpLoc_actual_edges_of_data hη hηη₀ hpn hpS hpC hρ hρη
    (fun n => (hbase n).2.2) hpcone
  have hWave (n : ℕ) (p : ℝ × ℝ) (hp' : p ∈ bncPuncturedQuadrant c η) :
      2*rn n p*partialU Q (partialV Q (φn n)) p+
      partialU Q (rn n) p*partialV Q (φn n) p+
      partialV Q (rn n) p*partialU Q (φn n) p=0 := by
    linear_combination ((hs n).2.2.2.2.2.2 p hp'.1).1
  obtain ⟨hp3,lp3⟩ := bnc09RpLoc_actual_scalar_C3 hη hθ hθθ₀ hθ₀ hsmall
    gr gn hp hpn lr lp hWave hedges
  have hs2 := bnc09RpLoc_system_of_jet_limit hQ hs hr hw hp lr lw lp
  have hI : uIcc c (c-η)=Icc (c-η) c := uIcc_of_ge (by linarith)
  have hJ : uIcc c (c+η)=Icc c (c+η) := uIcc_of_le (by linarith)
  have hbmap : MapsTo (fun u : ℝ => (u,c)) (Icc (c-η) c)
      (centreTriangle (c-η₀) (c+η₀)) := by
    intro u hu
    exact ⟨by linarith [hu.1],hu.2,by linarith⟩
  have hwU : ContDiffOn ℝ 3 (fun u => ω (u,c)) (Icc (c-η) c) :=
    (hwS.comp (by fun_prop) hbmap).congr (fun u hu => wd.1 u hu)
  have hrU : ContDiffOn ℝ 4 (fun u => r (u,c)) (Icc (c-η) c) :=
    (hrS.comp (by fun_prop) hbmap).congr (fun u hu => rd.1 u hu)
  have hwV : ContDiffOn ℝ 3 (fun v => ω (c,v)) (Icc c (c+η)) := by
    have hmap : MapsTo (fun v : ℝ => v-c) (Icc c (c+η)) (Icc 0 η) := by
      intro v hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    apply (hwC.comp (by fun_prop) hmap).congr
    intro v hv
    simpa using wd.2 (v-c) ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hrV : ContDiffOn ℝ 4 (fun v => r (c,v)) (Icc c (c+η)) := by
    have hmap : MapsTo (fun v : ℝ => v-c) (Icc c (c+η)) (Icc 0 η) := by
      intro v hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    apply (hrC.comp (by fun_prop) hmap).congr
    intro v hv
    simpa using rd.2 (v-c) ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hh := bnc09RpLoc_metric_classical_upgrade (show c ≠ c-η by linarith)
    (show c ≠ c+η by linarith)
    (by simpa only [hI,hJ,bncQuadrant] using hs2) (by simpa only [hI,hJ,bncQuadrant] using hp3)
    (by simpa only [hI] using hwU) (by simpa only [hJ] using hwV)
    (by simpa only [hI] using hrU) (by simpa only [hJ] using hrV)
  refine ⟨by simpa only [hI,hJ,bncQuadrant] using hh.2,
    by simpa only [hI,hJ,bncQuadrant] using hh.1,?_,?_,gr,lp3⟩
  · intro u hu
    exact ⟨rd.1 u hu,wd.1 u hu,pd.1 u hu⟩
  · intro y hy
    exact ⟨rd.2 y hy,wd.2 y hy,pd.2 y hy⟩

end CriticalCollapse.BnChainA
