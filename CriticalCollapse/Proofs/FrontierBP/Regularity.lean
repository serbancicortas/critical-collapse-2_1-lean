module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.Chi.Profile
public import CriticalCollapse.Proofs.BpChainA.Family

@[expose] public section
namespace CriticalCollapse.FrontierBP

open Set Filter Topology B0 B0x287 B0ChainB Bpx292 Elem YClass
set_option autoImplicit false

/-- Graph node BP-REG: each nonnegative
member is classically C³, with the stated uniform C³ bound and C²-Lipschitz
estimate, including C² continuity from the right at zero. -/
theorem bpReg {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ uIn V0 : ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsB0Solution n Λ uIn V0 Ω2 r φ)
    (hext : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    (eps : ℝ) (heps : 0 < eps)
    (rIn : ℝ) (hrIn : rIn ∈ Ioc (gaugeF uIn r 0 / 2) (gaugeF uIn r V0 / 2)) :
    let vStar := gaugeF uIn r 0
    let φ₀ := initialScalar n uIn V0 r φ
    let χ := Chi.profile 5 (vStar / 2)
    let family := phiLam φ₀ vStar
    (∀ lam ∈ Ico 0 eps, ContDiffOn ℝ 3 (family lam) (Icc 0 rIn)) ∧
    (∀ lam ∈ Ico 0 eps, ckNorm 3 rIn (family lam) ≤
      ckNorm 3 rIn φ₀ + eps * ckNorm 3 rIn χ) ∧
    (∀ lam ∈ Ico 0 eps, ∀ lam₀ ∈ Ico 0 eps,
      ckNorm 2 rIn (fun x => family lam x - family lam₀ x) ≤
        |lam - lam₀| * ckNorm 3 rIn χ) ∧
    (∀ j ≤ 2, ∀ lam₀ ∈ Ico 0 eps,
      TendstoUniformlyOn (fun lam => iteratedDerivWithin j (family lam) (Icc 0 rIn))
        (iteratedDerivWithin j (family lam₀) (Icc 0 rIn))
        (𝓝[Ico 0 eps] lam₀) (Icc 0 rIn)) := by
  intro vStar φ₀ χ family
  have hfull : V0 ∈ Ioc 0 V0 := ⟨hV0, le_rfl⟩
  have hdatum := b0Data_fromSolution_of_inputs hn hΛ huIn hfull hsol hext
  have hv : 0 < vStar :=
    (b0Gauge_fromSolution_of_inputs hn hΛ huIn hfull hsol hext).2.2.1.1
  have hvr : vStar < 2 * rIn := by dsimp [vStar]; linarith [hrIn.1]
  have hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 rIn) :=
    hdatum.2.2.1.mono (Icc_subset_Icc_right hrIn.2)
  obtain ⟨_, hbound, hlip⟩ := Bpx292.bpReg_of_inputs hv hvr heps hφ₀
  refine ⟨?_, hbound, hlip, fun j hj lam₀ _ =>
    Bpx292.bpReg_continuity_of_inputs hv hvr hφ₀ hj lam₀⟩
  intro lam hlam
  have hχ : ContDiffOn ℝ 3 χ (Icc 0 rIn) :=
    (Chi.profile_contDiffOn_p (by linarith : 0 < vStar / 2)
      (by linarith : vStar / 2 < rIn)).of_le (by norm_num)
  have hfamily : family lam = fun x => φ₀ x + lam * χ x :=
    funext ((BpChainA.bpFam φ₀ vStar).2 lam hlam.1)
  rw [hfamily]
  exact hφ₀.add (contDiffOn_const.mul hχ)

end CriticalCollapse.FrontierBP
