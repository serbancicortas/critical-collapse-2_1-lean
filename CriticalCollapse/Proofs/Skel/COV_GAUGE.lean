module

public import CriticalCollapse.Proofs.FrontierBP.Background

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology MeasureTheory B0 B0x287 DoubleNull Elem FrontierBP

set_option autoImplicit false

def COV_GAUGE : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ {Λ : ℝ}, Λ < 0 →
    ∀ {κ C C_I uIn V0 : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
    IsB0Background n Λ κ C C_I uIn V0 Ω r φ →
    ∀ {Vflat : ℝ}, Vflat ∈ Ioo 0 V0 → ∀ {u1 : ℝ}, u1 ∈ Ico uIn 0 →
    let F := gaugeF u1 r
    let f := gaugef n u1 r
    let Ψ := gaugePsi n u1 r
    let I := Icc (b0VGamma n u1) Vflat
    let J := Ico u1 0
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    let Ωm := gaugeLapse n u1 V0 Ω r
    let rm := gaugeRadius n u1 V0 r
    let φm := gaugeScalar n u1 V0 r φ
    (IsIncrDiffeoOn 4 F (Function.invFunOn F I) I (Icc 0 (2 * rIn)) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsIncrDiffeoOn k f (Function.invFunOn f J) J (Ico 0 vStar)) ∧
      (∀ u ∈ J, 1 ≤ derivWithin f J u) ∧ derivWithin f J u1 = 1) ∧
    (Ψ '' b0P n u1 Vflat = D ∧
      Ψ '' {p ∈ b0P n u1 Vflat | p.1 = u1} = initialCone rIn ∧
      (∀ v ∈ Icc 0 (2 * rIn), rm (0, v) = v / 2) ∧
      Ψ '' B0x287.gammaP n u1 = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus u1 = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 Ωm D ∧ ContDiffOn ℝ 4 rm D ∧ ContDiffOn ℝ 3 φm D) ∧
    ∀ s ∈ Ico 0 vStar,
      let u := Function.invFunOn f J s
      let properTime := ∫ σ in s..vStar, Real.sqrt (Ωm (σ, σ))
      properTime = -u ∧
      φm (s, s) = -b0c n * Real.log (-u) ∧
      φm (s, s) = -b0c n * Real.log properTime ∧
      b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))

end CriticalCollapse.Skel
