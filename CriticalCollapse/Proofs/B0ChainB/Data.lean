module

public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.B0ChainB.Origin

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem

section
variable {n : ℕ} {Λ κ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))


include hn hΛ huIn hVflat hB0SOL hB0EXTPOS

/-- Graph node B0-DATA: the induced datum
has classical C3 regularity up to both endpoints, is the restriction of the
same background-cone datum, has an interior outer endpoint when Vflat<V0,
and has the specified radial derivative at the origin. -/
theorem b0Data_fromSolution_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let rBg := gaugeF uIn r V0 / 2
    (∀ ρ ∈ Icc 0 rIn,
      initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
    ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
    ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
    (Vflat < V0 → rIn < rBg) ∧
    derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn| := by
  intro rIn rBg
  let f := gaugef n uIn r
  let fi := Function.invFunOn f (Ico uIn 0)
  let vStar := gaugeF uIn r 0
  have hV0 := hVflat.1.trans_le hVflat.2
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  have hf := hG.2.1.1 1 le_rfl
  have hF := hG.1.1
  have hvs : 0 < vStar := hG.2.2.1.1
  have hf0 : f uIn = 0 := hG.1.2
  have hfi0 : fi 0 = uIn := by
    have hh := hf.leftInvOn (show uIn ∈ Ico uIn 0 from ⟨le_rfl,huIn⟩)
    change fi (f uIn) = uIn at hh
    rwa [hf0] at hh
  have hEq : initialScalar n uIn V0 r φ =
      fun ρ => gaugeScalar n uIn V0 r φ (0,2 * ρ) := by
    funext ρ
    change φ (uIn,_) = φ (fi 0,_)
    rw [hfi0]
  have hBg := b0Dev_fromSolution_of_inputs hn hΛ huIn
    (show V0 ∈ Ioc 0 V0 from ⟨hV0,le_rfl⟩) hB0SOL hB0EXTPOS
  have hregBg : ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) := by
    rw [hEq]
    apply hBg.2.2.2.2.2.1.2.2.2.2.1.comp
      (contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_id))
    intro ρ hρ
    change ((0 : ℝ),2 * ρ) ∈ gaugeD rBg vStar
    exact ⟨⟨le_rfl,mul_nonneg (by norm_num) hρ.1,
      mul_le_mul_of_nonneg_left hρ.2 (by norm_num)⟩,hvs⟩
  have hVin : b0VGamma n uIn < 0 := b0Vchart_neg huIn
  have hflat : Vflat ∈ Icc (b0VGamma n uIn) V0 := ⟨hVin.le.trans hVflat.1.le,hVflat.2⟩
  have htop : V0 ∈ Icc (b0VGamma n uIn) V0 := ⟨hVin.le.trans hV0.le,le_rfl⟩
  have hle : rIn ≤ rBg := by
    have hh := hF.strictMonoOn.monotoneOn hflat htop hVflat.2
    change gaugeF uIn r Vflat / 2 ≤ gaugeF uIn r V0 / 2
    linarith
  refine ⟨fun _ _ => rfl,hregBg.mono (Icc_subset_Icc_right hle),hregBg,?_,?_⟩
  · intro hlt
    have hh := hF.strictMonoOn hflat htop hlt
    change gaugeF uIn r Vflat / 2 < gaugeF uIn r V0 / 2
    linarith
  · obtain ⟨_,_,_,_,_,hSol,hRC,_,hInit⟩ :=
      b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
    have hBlow := b0Blowup_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
    have hfiD : HasDerivWithinAt fi 1 (Ico 0 vStar) 0 := by
      have hh := hf.derivWithin_inv_mul le_rfl (show uIn ∈ Ico uIn 0 from ⟨le_rfl,huIn⟩)
      change derivWithin fi (Ico 0 vStar) (f uIn) * derivWithin f (Ico uIn 0) uIn = 1 at hh
      rw [hf0,hG.2.1.2.2.1,mul_one] at hh
      convert hf.symm.hasDerivWithinAt le_rfl (show (0 : ℝ) ∈ Ico 0 vStar from ⟨le_rfl,hvs⟩) using 1
      exact hh.symm
    have hlog : HasDerivWithinAt (fun s => -b0c n * Real.log (-fi s))
        (b0c n / |uIn|) (Ico 0 vStar) 0 := by
      have hnz : -fi 0 ≠ 0 := by rw [hfi0]; linarith
      convert (hfiD.neg.log hnz).const_mul (-b0c n) using 1
      change b0c n / |uIn| = -b0c n * (-1 / (-fi 0))
      rw [hfi0,abs_of_neg huIn]
      ring
    have hφΓ : HasDerivWithinAt (fun s => gaugeScalar n uIn V0 r φ (s,s))
        (b0c n / |uIn|) (Ico 0 vStar) 0 :=
      hlog.congr (fun s hs => hBlow.1 s hs) (hBlow.1 0 ⟨le_rfl,hvs⟩)
    rw [hEq]
    apply origin_radialDerivative hvs hG.2.2.1.2.1.le hSol ?_ ?_ hφΓ
    · intro s hs
      exact (hRC (s,s) ⟨⟨hs.1,le_rfl,hs.2.le.trans hG.2.2.1.2.1.le⟩,hs.2⟩).2.mpr rfl
    · intro v hv
      exact (hInit (0,v) ⟨rfl,hv.1,hv.2⟩).1

end

end CriticalCollapse.B0ChainB
