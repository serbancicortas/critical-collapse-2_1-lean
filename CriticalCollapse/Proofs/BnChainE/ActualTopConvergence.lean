module

public import CriticalCollapse.Proofs.BnChainE.BulkTopTrace

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph nodes BND-DATA/BND-THMp, actual solution top traces
. Background regularity
and the exact corrected top-data formula give convergence of the
translated solutions' tangential top jets. The prescribed top
traces and reference extension agreement transfer derivatives by
equality on the full closed comparison interval. No solution jet
convergence is an additional hypothesis. The trace and background
inputs are analytic source instances, not named predecessor fragments. -/
theorem bndData_actual_top_jets
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {X : ℝ → ℝ} {εn : ℕ → ℝ} {εa εb ε₀ δ θ : ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ωe re φe : ℝ × ℝ → ℝ}
    (hεa : 0 < εa) (hab : εa < εb) (hε₀ : ε₀ ∈ Icc εa εb)
    (hεn : ∀ n, εn n ∈ Icc εa εb) (hlim : Tendsto εn atTop (𝓝 ε₀))
    (hδ : 0 < δ) (hθ : 0 < θ)
    (hI : Elem.uEps ε₀+δ/2 < X ε₀-θ)
    (hX : ContinuousOn X (Icc εa εb))
    (hD : UniqueDiffOn ℝ Dbg)
    (hΩ : ContDiffOn ℝ 2 Ωbg Dbg) (hr : ContDiffOn ℝ 3 rbg Dbg)
    (hφ : ContDiffOn ℝ 2 φbg Dbg)
    (hpos : ∀ p ∈ Dbg, 0 < Ωbg p ∧ 0 < partialV Dbg rbg p)
    (hwidth : ∀ ε ∈ Icc εa εb, Elem.uEps ε < X ε)
    (hmap : ∀ ε ∈ Icc εa εb, ∀ ζ ∈ Icc (Elem.uEps ε) (X ε),
      (Elem.uEps ε,ζ) ∈ Dbg)
    (htrace : ∀ n, EqOn
      (fun ξ => bndField (Ω n) (r n) (φ n) (Elem.uEps (εn n),ξ))
      (bndTopData Dbg Ωbg rbg φbg (εn n))
      (Icc (Elem.uEps (εn n)) (X (εn n))))
    (href : EqOn (fun ξ => bndField Ωe re φe (Elem.uEps ε₀,ξ))
      (bndTopData Dbg Ωbg rbg φbg ε₀) (Icc (Elem.uEps ε₀) (X ε₀))) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => bndField (Ω n) (r n) (φ n)
          (Elem.uEps (εn n),ξ+(Elem.uEps (εn n)-Elem.uEps ε₀)))
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ωe re φe (Elem.uEps ε₀,ξ))
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      atTop (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)) := by
  let I := Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)
  let s := fun n => Elem.uEps (εn n)-Elem.uEps ε₀
  have hlimJ : Tendsto εn atTop (𝓝[Icc εa εb] ε₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hεn⟩
  have hu : ContinuousOn Elem.uEps (Icc εa εb) :=
    Elem.bn01_continuousOn.mono (fun ε hε => hεa.trans_le hε.1)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s,Function.comp_def,sub_self] using
      ((hu ε₀ hε₀).tendsto.comp hlimJ).sub_const (Elem.uEps ε₀)
  have hx := (hX ε₀ hε₀).tendsto.comp hlimJ
  have hupper : ∀ᶠ n in atTop, X ε₀-θ+s n ≤ X (εn n) := by
    have ht : Tendsto (fun n => X (εn n)-s n) atTop (𝓝 (X ε₀)) := by simpa using hx.sub hs
    filter_upwards [ht.eventually (eventually_gt_nhds (by linarith : X ε₀-θ < X ε₀))] with n hn
    linarith
  have hrefI : EqOn (fun ξ => bndField Ωe re φe (Elem.uEps ε₀,ξ))
      (bndTopData Dbg Ωbg rbg φbg ε₀) I := by
    intro ξ hξ
    exact href ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
  have heq : ∀ᶠ n in atTop, EqOn
      (fun ξ => bndField (Ω n) (r n) (φ n) (Elem.uEps (εn n),ξ+s n))
      (fun ξ => bndTopData Dbg Ωbg rbg φbg (εn n) (ξ+s n)) I := by
    filter_upwards [hupper] with n hn ξ hξ
    apply htrace n
    exact ⟨by dsimp [s] at *; linarith [hξ.1],by linarith [hξ.2]⟩
  have hl := bndData_from_background hεa hab hε₀ hεn hlim hδ hθ hI hX
    hD hΩ hr hφ hpos hwidth hmap
  intro j hj
  apply ((hl j hj).congr_right
    (fun ξ hξ => (iteratedDerivWithin_congr hrefI hξ).symm)).congr
  filter_upwards [heq] with n hn ξ hξ
  exact (iteratedDerivWithin_congr hn hξ).symm

end CriticalCollapse.BnChainE
