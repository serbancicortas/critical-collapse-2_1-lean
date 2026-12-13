module

public import CriticalCollapse.Proofs.BnChainE.ActualTopConvergence
public import CriticalCollapse.Proofs.BnChainB.ConeDataJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph nodes BND-DATA/BND-THMp, literal Def.6.1 top field
.
Taking the logarithm of the prescribed positive lapse gives exactly
the corrected top field used by the stability proof. All real-power
and logarithmic identities follow from background positivity. -/
theorem bndData_prescribed_field
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ} {ε ξ : ℝ}
    (hΩ : 0 < Ωbg (Elem.uEps ε,ξ))
    (hv : 0 < partialV Dbg rbg (Elem.uEps ε,ξ)) :
    bndField
      (fun p => (2 : ℝ)^(ε*(2-ε))*
        (Ωbg p/partialV Dbg rbg p)^((1-ε)^2)*partialV Dbg rbg p)
      rbg (fun p => (1-ε)*φbg p) (Elem.uEps ε,ξ) =
        bndTopData Dbg Ωbg rbg φbg ε ξ := by
  have hl := BnChainB.bncdTU_prescribed_log (ε := ε) (div_pos hΩ hv) hv
  rw [Real.log_div hΩ.ne' hv.ne'] at hl
  exact Prod.ext rfl (Prod.ext hl rfl)

/-- Graph node BND-DATA, actual Def.6.1 data convergence
. The conclusion concerns the actual
power-form lapse datum, radius and amplitude-scaled scalar. No
logarithmic trace formula is assumed: it is derived before applying
the checked compact-jet argument, with within-interval jets at both
endpoints. The interval and all background data are fixed first. -/
theorem bndData_prescribed_top_jets
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {X : ℝ → ℝ} {εn : ℕ → ℝ} {εa εb ε₀ δ θ : ℝ}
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
      (Elem.uEps ε,ζ) ∈ Dbg) :
    let F := fun ε => bndField
      (fun p => (2 : ℝ)^(ε*(2-ε))*
        (Ωbg p/partialV Dbg rbg p)^((1-ε)^2)*partialV Dbg rbg p)
      rbg (fun p => (1-ε)*φbg p)
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => F (εn n)
          (Elem.uEps (εn n),ξ+(Elem.uEps (εn n)-Elem.uEps ε₀)))
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      (iteratedDerivWithin j (fun ξ => F ε₀ (Elem.uEps ε₀,ξ))
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      atTop (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)) := by
  apply bndData_actual_top_jets hεa hab hε₀ hεn hlim hδ hθ hI hX
    hD hΩ hr hφ hpos hwidth hmap
  · intro n ξ hξ
    obtain ⟨hO,hv⟩ := hpos _ (hmap _ (hεn n) ξ hξ)
    exact bndData_prescribed_field hO hv
  · intro ξ hξ
    obtain ⟨hO,hv⟩ := hpos _ (hmap _ hε₀ ξ hξ)
    exact bndData_prescribed_field hO hv

end CriticalCollapse.BnChainE
