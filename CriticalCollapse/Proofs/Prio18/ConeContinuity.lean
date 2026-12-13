module

public import CriticalCollapse.Proofs.BnChainA.ChartContinuity
public import CriticalCollapse.Proofs.Prio9.BackgroundChart

@[expose] public section
namespace CriticalCollapse.Prio18
open Set B0 B0x287 Elem

/-- Graph node BNC-02(iii): background
monotonicity and exterior positivity give a positive radius slope on
the entire physical cone domain, including its centre and V=0 seam. -/
theorem bnc02_background_slope {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hMono : ∀ p ∈ b0D uIn,
      1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p) :
    ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r p := by
  obtain ⟨_,hDer,_⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hs
  intro p hp
  by_cases hneg : p.2 < 0
  · have hi : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (show 1 ≤ n by omega)]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩
    obtain ⟨q,hq,rfl⟩ := hi
    have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
    have hpos : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) q :=
      (by norm_num : (0:ℝ) < 1/2).trans_le (hMono q hq)
    rw [hDer q hq] at hpos
    exact (div_pos_iff_of_pos_right hJac).mp hpos
  · have he : p ∈ regionExt uIn V0 := ⟨hp.1,hp.2.1,le_of_not_gt hneg,hp.2.2.2⟩
    have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
      ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
    rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) he
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)]
    exact hExt p he

/-- Graph node BNC-02(iii): the full
explicit data formula is jointly continuous on the actual moving cone
domain, including the centre and the change at V=0. This is not a
restriction to an exterior rectangle. -/
theorem bnc02_moving_cone_continuous {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hJ : J ⊆ Ioi (0:ℝ))
    (hSlope : ∀ q ∈ D, 0 < partialV D r q) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,p.2),r (uEps p.1,p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          (Ω (uEps p.1,p.2)/partialV D r (uEps p.1,p.2))^((1-p.1)^2) *
            partialV D r (uEps p.1,p.2)))
      {p | p.1 ∈ J ∧ (uEps p.1,p.2) ∈ D} := by
  let K := {p : ℝ × ℝ | p.1 ∈ J ∧ (uEps p.1,p.2) ∈ D}
  have hm : MapsTo (fun p : ℝ × ℝ => (uEps p.1,p.2)) K D := fun _ hp => hp.2
  have hu : ContinuousOn (fun p : ℝ × ℝ => uEps p.1) K :=
    bn01_continuousOn.comp continuousOn_fst (fun _ hp => hJ hp.1)
  have hline := hu.prodMk continuousOn_snd
  have hcΩ := hs.2.2.1.continuousOn.comp hline hm
  have hcr := hs.2.2.2.1.continuousOn.comp hline hm
  have hcφ := hs.2.2.2.2.1.continuousOn.comp hline hm
  have hcd := (Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1).continuousOn.comp hline hm
  have hcγ := hcΩ.div hcd (fun p hp => (hSlope _ hp.2).ne')
  have hpγ (p : ℝ × ℝ) (hp : p ∈ K) :
      0 < Ω (uEps p.1,p.2)/partialV D r (uEps p.1,p.2) :=
    div_pos (hs.2.2.2.2.2.1 _ hp.2) (hSlope _ hp.2)
  have hcPow := hcγ.rpow (show ContinuousOn (fun p : ℝ × ℝ => (1-p.1)^2) K by fun_prop)
    (fun p hp => Or.inl (hpγ p hp).ne')
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => (2:ℝ)^(p.1*(2-p.1))) K :=
    ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp (by fun_prop)).continuousOn
  exact (show ContinuousOn (fun p : ℝ × ℝ => 1-p.1) K by fun_prop).mul hcφ |>.prodMk
    (hcr.prodMk ((hc2.mul hcPow).mul hcd))

end CriticalCollapse.Prio18
