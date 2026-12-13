module

public import CriticalCollapse.Proofs.B0ChainB.GaugeImage
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem

/-- Graph node B0-GAUGE#model-fields: GT-32 transports
the selected SOL fields through the concrete radius gauge. The initial radius
normalization and centre positivity are derived on the image domain. -/
theorem b0GaugeModelFields_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 Vflat : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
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
    (hB0GAUGEFfDiffeo :
      let F := gaugeF uIn r
      let f := gaugef n uIn r
      let Vin := b0VGamma n uIn
      ContDiffOn ℝ 4 F (Icc Vin V0) ∧
      (∀ V ∈ Icc Vin V0,
        derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
          0 < derivWithin F (Icc Vin V0) V) ∧
      F Vin = 0 ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
      (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
      derivWithin f (Ico uIn 0) uIn = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
    let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine) := by
  intro rIn D
  let F := gaugeF uIn r
  let f := gaugef n uIn r
  let I := Ico uIn 0
  let J := Icc (b0VGamma n uIn) V0
  let P := b0P n uIn Vflat
  have hV0 : 0 < V0 := hVflat.1.trans_le hVflat.2
  obtain ⟨hF,hfAll,_,_⟩ := gaugeDiffeos_of_inputs huIn hVflat hB0GAUGEFfDiffeo
  obtain ⟨hImage,hCone,hGamma,_,_,_⟩ := b0GaugePsiImage_of_inputs huIn hVflat hB0GAUGEFfDiffeo (by omega)
  change gaugePsi n uIn r '' P = D at hImage
  change gaugePsi n uIn r '' {p ∈ P | p.1 = uIn} = initialCone rIn at hCone
  have hf := hfAll 4 (by norm_num)
  have hsub : P ⊆ I ×ˢ J := by
    intro q hq
    exact ⟨⟨hq.1,hq.2.1⟩,
      (b0Vchart_le_iff (by omega) huIn hq.2.1).2 hq.1 |>.trans hq.2.2.1,
      hq.2.2.2.trans hVflat.2⟩
  have hP0 : P ⊆ b0P n uIn V0 := fun q hq =>
    ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hVflat.2⟩
  have hR : IsNullReparam 4 f (Function.invFunOn f I)
      F (Function.invFunOn F J) I (Ico 0 (F 0)) J (F '' J) P D :=
    ⟨hf,hF,hsub,hImage.symm⟩
  have hinv : ∀ q ∈ P, gaugeInverse n uIn V0 r (gaugePsi n uIn r q) = q := by
    intro q hq
    exact Prod.ext (hf.leftInvOn (hsub hq).1) (hF.leftInvOn (hsub hq).2)
  have hr : ∀ q ∈ P, gaugeRadius n uIn V0 r (f q.1,F q.2) = r q := by
    intro q hq
    change r (gaugeInverse n uIn V0 r (gaugePsi n uIn r q)) = r q
    rw [hinv q hq]
  have hφ : ∀ q ∈ P, gaugeScalar n uIn V0 r φ (f q.1,F q.2) = φ q := by
    intro q hq
    change φ (gaugeInverse n uIn V0 r (gaugePsi n uIn r q)) = φ q
    rw [hinv q hq]
  have hΩ : ∀ q ∈ P, gaugeLapse n uIn V0 Ω2 r (f q.1,F q.2) =
      Ω2 q / (derivWithin f I q.1 * derivWithin F J q.2) := by
    intro q hq
    change Ω2 (gaugeInverse n uIn V0 r (gaugePsi n uIn r q)) /
      (derivWithin f I (gaugeInverse n uIn V0 r (gaugePsi n uIn r q)).1 *
       derivWithin F J (gaugeInverse n uIn V0 r (gaugePsi n uIn r q)).2) = _
    rw [hinv q hq]
  obtain ⟨hΩreg,hrreg,hφreg⟩ := (contDiff_reparam_iff hR hr hφ hΩ).2
    ⟨hB0SOL.1.2.2.1.mono hP0,hB0SOL.1.2.2.2.1.mono hP0,
      hB0SOL.1.2.2.2.2.1.mono hP0⟩
  refine ⟨hΩreg,hrreg,hφreg,?_,?_⟩
  · intro v hv
    have hp : (0,v) ∈ initialCone rIn := ⟨rfl,hv.1,hv.2⟩
    obtain ⟨q,⟨hq,hqu⟩,heq⟩ := hCone.symm ▸ hp
    have hval := hr q hq
    change gaugeRadius n uIn V0 r (gaugePsi n uIn r q) = r q at hval
    rw [heq] at hval
    have hFq : F q.2 = v := congrArg Prod.snd heq
    have hrad : r q = v / 2 := by
      change 2 * r (uIn,q.2) = v at hFq
      rw [show q = (uIn,q.2) by ext <;> simp [hqu]]
      linarith
    exact hval.trans hrad
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := hImage.symm ▸ hp
    change 0 ≤ gaugeRadius n uIn V0 r (f q.1,F q.2) ∧
      (gaugeRadius n uIn V0 r (f q.1,F q.2) = 0 ↔ gaugePsi n uIn r q ∈ centerLine)
    rw [hr q hq]
    by_cases hqG : q ∈ B0x287.gammaP n uIn
    · have hr0 : r q = 0 := by
        have hh := (hB0SOL.2.2 q.1 ⟨hq.1,hq.2.1⟩).1
        have hqe : q = (q.1,b0VGamma n q.1) := Prod.ext rfl hqG.2.2
        exact (congrArg r hqe).trans hh
      have hpG : gaugePsi n uIn r q ∈ centerLine :=
        (hGamma ▸ mem_image_of_mem (gaugePsi n uIn r) hqG).1
      exact ⟨hr0.ge,⟨fun _ => hpG,fun _ => hr0⟩⟩
    · have hrpos := hB0RPOS.1 q ⟨hP0 hq,hqG⟩
      have hpG : gaugePsi n uIn r q ∉ centerLine := by
        intro he
        have hΓq : b0VGamma n q.1 ∈ J :=
          ⟨(b0Vchart_le_iff (by omega) huIn hq.2.1).2 hq.1,
            (b0Vchart_neg hq.2.1).le.trans hV0.le⟩
        have hFq : F (b0VGamma n q.1) = F q.2 := he
        have heq := hF.strictMonoOn.injOn hΓq (hsub hq).2 hFq
        exact hqG ⟨hq.1,hq.2.1,heq.symm⟩
      exact ⟨hrpos.le,⟨fun he => (hrpos.ne' he).elim,fun he => (hpG he).elim⟩⟩

end CriticalCollapse.B0ChainB
