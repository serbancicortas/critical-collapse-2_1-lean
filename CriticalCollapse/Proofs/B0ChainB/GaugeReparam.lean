module

public import CriticalCollapse.Proofs.B0ChainB.GaugeFields
public import CriticalCollapse.Proofs.B0ChainB.Positivity
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull

section
variable {n : ℕ} {uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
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


include huIn hVflat hB0GAUGEFfDiffeo

/--: the actual coordinate map and its inverse
form the null reparametrization used by GT-32. All field identities follow from
inversion on the source intervals. -/
theorem gaugeReparam_of_inputs (hn : 4 ≤ n) :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    let I := Ico uIn 0
    let J := Icc (b0VGamma n uIn) V0
    let f := gaugef n uIn r
    let F := gaugeF uIn r
    let P := b0P n uIn Vflat
    IsNullReparam 4 f (Function.invFunOn f I) F (Function.invFunOn F J)
      I (Ico 0 (F 0)) J (F '' J) P D ∧
    (∀ q ∈ P, gaugeRadius n uIn V0 r (f q.1,F q.2) = r q) ∧
    (∀ q ∈ P, gaugeScalar n uIn V0 r φ (f q.1,F q.2) = φ q) ∧
    (∀ q ∈ P, gaugeLapse n uIn V0 Ω2 r (f q.1,F q.2) =
      Ω2 q / (derivWithin f I q.1 * derivWithin F J q.2)) := by
  intro rIn D I J f F P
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
  exact ⟨hR,hr,hφ,hΩ⟩

end

end CriticalCollapse.B0ChainB
