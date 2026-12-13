module

public import CriticalCollapse.Proofs.MgEndA.RadiusBase

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO
open scoped ContDiff

/-- The inverse of the source cone radius in the smooth interior v chart,
. It is chosen only on [u_eps,0), where its inverse
laws will be proved. The V-chart inverse remains forwardAreaInverse. -/
noncomputable def paperAreaInverse (n : ℕ) (r : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  Function.invFunOn (fun v => r (toUV n (uEps ε,v))) (Ico (uEps ε) 0)

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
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
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos


/-- Graph node MG-APP-DATA#radius-map-data,
smooth interior chart and compatibility: the radius and inverse are smooth
on their precise half-open intervals; the inverse agrees with the V inverse
on the whole common range, and the actual datum is smooth there. The FULL
SOL and EXTPOS predecessor conclusions are retained. -/
theorem mgAppData_radiusPaper_of_inputs (hε : 0 < ε)
    (hu : uEps ε ∈ Ico uIn 0) :
    (∀ k : ℕ, ContDiffOn ℝ k (fun v => r (toUV n (uEps ε,v))) (Ico (uEps ε) 0)) ∧
    StrictMonoOn (fun v => r (toUV n (uEps ε,v))) (Ico (uEps ε) 0) ∧
    (fun v => r (toUV n (uEps ε,v))) '' Ico (uEps ε) 0 = Ico 0 (r (uEps ε,0)) ∧
    ContDiffOn ℝ ∞ (paperAreaInverse n r ε) (Ico 0 (r (uEps ε,0))) ∧
    (∀ ρ ∈ Ico 0 (r (uEps ε,0)),
      b0Vchart n (paperAreaInverse n r ε ρ) = forwardAreaInverse n r V0 ε ρ) ∧
    ContDiffOn ℝ ∞ (forwardDatum n r φ V0 ε) (Ico 0 (r (uEps ε,0))) := by
  let I := Ico (uEps ε) 0
  let f := fun v => r (toUV n (uEps ε,v))
  let J := Ico 0 (r (uEps ε,0))
  have hchart := mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu
  have hsm : ∀ k : ℕ, ContDiffOn ℝ k f I := fun k =>
    (hB0Sol.2.1 k).2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv => ⟨hu.1,hv.1,hv.2⟩)
  have hder : ∀ v ∈ I, 0 < derivWithin f I v := by
    intro v hv
    have hmap : MapsTo (fun v => (uEps ε,v)) I (b0D uIn) :=
      fun v hv => ⟨hu.1,hv.1,hv.2⟩
    have heq := (B0.hasDerivWithinAt_vslice
      ((hB0Sol.2.1 1).2.1.differentiableOn one_ne_zero _ (hmap hv)) hmap).derivWithin
        (uniqueDiffOn_Ico (uEps ε) 0 v hv)
    have hm := (b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0Sol _ (hmap hv)).2.1
    rw [heq]
    exact (show (0 : ℝ) < 1/2 by norm_num).trans_le hm
  have hn1 : 1 ≤ n := by omega
  have hexp := chartExp_pos hn1
  have hz : b0Vchart n 0 = 0 := by
    simp only [b0Vchart,abs_zero,Real.zero_rpow hexp.ne',neg_zero]
  have hVc : Continuous (b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hexp.le)).neg
  have hmap : MapsTo (b0Vchart n) (Icc (uEps ε) 0) (forwardConeInterval n V0 ε) := by
    intro v hv
    constructor
    · change -|uEps ε| ^ (1/(2*(n:ℝ))) ≤ -|v| ^ (1/(2*(n:ℝ)))
      apply neg_le_neg
      apply Real.rpow_le_rpow (abs_nonneg v) _ hexp.le
      rw [abs_of_nonpos hv.2,abs_of_neg hu.2]
      linarith only [hv.1]
    · change -|v| ^ (1/(2*(n:ℝ))) ≤ V0
      exact (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg v) _)).trans hV0.le
  have hmonoV : StrictMonoOn (b0Vchart n) (Icc (uEps ε) 0) := by
    intro v hv w hw hvw
    rcases lt_or_eq_of_le hw.2 with hw0 | rfl
    · exact (b0Vchart_lt_iff hn1 (hvw.trans hw0) hw0).2 hvw
    · rw [hz]
      exact b0Vchart_neg hvw
  have hfcc : ContinuousOn f (Icc (uEps ε) 0) :=
    hchart.2.1.continuousOn.comp hVc.continuousOn hmap
  have hmono : StrictMonoOn f (Icc (uEps ε) 0) := by
    intro v hv w hw hvw
    exact hchart.1 (hmap hv) (hmap hw) (hmonoV hv hw hvw)
  have him : f '' I = J := by
    have hh := hfcc.image_Ico_of_strictMonoOn hu.2.le hmono
    change f '' I = Ico 0 (r (uEps ε,0))
    simpa only [f,toUV,show r (uEps ε,b0Vchart n (uEps ε)) = 0 from hchart.2.2.2.1,hz] using hh
  have hnt : I.Nontrivial :=
    ⟨uEps ε,⟨le_rfl,hu.2⟩,(uEps ε)/2,⟨by linarith only [hu.2],by linarith only [hu.2]⟩,by linarith only [hu.2]⟩
  have hInv : ∀ k : ℕ, ContDiffOn ℝ k (paperAreaInverse n r ε) J := by
    intro k
    have hh := (Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Ico
      hnt (hsm (k+1)) (by omega) hder).contDiffOn_inv.of_le (show (k : WithTop ℕ∞) ≤ k+1 by simp)
    rw [him] at hh
    exact hh
  have hmapInv : MapsTo (paperAreaInverse n r ε) J I := by
    rw [← him]
    exact (surjOn_image f I).mapsTo_invFunOn
  have hright : ∀ ρ ∈ J, f (paperAreaInverse n r ε ρ) = ρ := by
    rw [← him]
    exact (surjOn_image f I).rightInvOn_invFunOn
  have hagree : ∀ ρ ∈ J,
      b0Vchart n (paperAreaInverse n r ε ρ) = forwardAreaInverse n r V0 ε ρ := by
    intro ρ hρ
    have hv := hmapInv hρ
    have hh := hchart.2.2.2.2.2.2.2.1 _ (hmap (Ico_subset_Icc_self hv))
    change forwardAreaInverse n r V0 ε (f (paperAreaInverse n r ε ρ)) = _ at hh
    rw [hright ρ hρ] at hh
    exact hh.symm
  have hφsm : ContDiffOn ℝ ∞ (fun v => φ (toUV n (uEps ε,v))) I := by
    apply contDiffOn_infty.mpr
    intro k
    exact (hB0Sol.2.1 k).2.2.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv => ⟨hu.1,hv.1,hv.2⟩)
  refine ⟨hsm,hmono.mono Ico_subset_Icc_self,him,contDiffOn_infty.mpr hInv,hagree,?_⟩
  have hh := (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ => (1-ε)) J).mul
    (hφsm.comp (contDiffOn_infty.mpr hInv) hmapInv)
  apply hh.congr
  intro ρ hρ
  change (1-ε)*φ (uEps ε,forwardAreaInverse n r V0 ε ρ) =
    (1-ε)*φ (uEps ε,b0Vchart n (paperAreaInverse n r ε ρ))
  rw [hagree ρ hρ]

end
end CriticalCollapse.MgEndA
