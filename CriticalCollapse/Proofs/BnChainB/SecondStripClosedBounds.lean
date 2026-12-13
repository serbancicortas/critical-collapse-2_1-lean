module

public import CriticalCollapse.Proofs.BnChainB.StripWeighted
public import CriticalCollapse.Proofs.BnChainB.ChartDomain
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2 H5).
Apply the weighted second-strip estimates on the original closed
rectangles. The source and transformed outgoing derivatives are the
frozen within-domain operators, including both ends of every slice.
This analytic application uses the source weighted rows and the chart
bounds, with one constant for the compact parameter range. -/
theorem bncdH5_closed_strip_of_weighted_rows
    {n : ℕ} (hn : 4 ≤ n) {a A K B εa εb ε uIn w₀ ξ₀ ξ₁ Λ : ℝ}
    (ha : 0 < a) (hA : 1 ≤ A) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hεa : 0 < εa) (hε : ε ∈ Icc εa εb)
    (huIn : -1 < uIn) (hu : uIn < Elem.uEps ε)
    (hw : w₀ < 0) (hW : |w₀| ≤ B) (hξ : ξ₀ < ξ₁)
    {x xi : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hx : IsIncrDiffeoOn 4 x xi (Icc ξ₀ ξ₁) (Icc w₀ 0)) :
    let I := Icc uIn (Elem.uEps ε)
    let J := Icc ξ₀ ξ₁
    let D := I ×ˢ Icc w₀ (0:ℝ)
    let P := I ×ˢ J
    let Ωξ := paperChartLapse J x Ω
    let rξ := paperChartField x r
    let φξ := paperChartField x φ
    let t₀ := (2:ℝ)^(-(1/εa))
    let D₁ := A*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a+2))))
    let M := stripConstant A K t₀ a D₁
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ z ∈ J, K⁻¹ ≤ derivWithin x J z ∧
      derivWithin x J z ≤ K ∧ |iteratedDerivWithin 2 x J z| ≤ K) →
    (∀ p ∈ D,
      |p.1|^a/A ≤ Ω p ∧ Ω p ≤ A*|p.1|^a ∧ 0 ≤ r p ∧
      |r p-|p.1|/2| ≤ A*|p.1|^(a+2) ∧
      |partialV D r p| ≤ A*(|p.1|^(a+2)+|p.2|^((2*n : ℕ)-1)) ∧
      |partialV D φ p| ≤ A*(|p.1|^(a+1)+|p.2|^((n : ℕ)-1)*|p.1|^(-(1/2 : ℝ))) ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤
        A*(|p.1|^(a+1)+|p.2|^((n : ℝ)-1-(n : ℝ)/(a+2)))) →
    1 ≤ M ∧ ∀ p ∈ P,
      M⁻¹ ≤ Ωξ p ∧ Ωξ p ≤ M ∧ 0 ≤ rξ p ∧ rξ p ≤ M ∧
      |partialV P rξ p|+|partialV P φξ p|+
        |partialV P (fun q => Real.log (Ωξ q)) p| ≤ M := by
  intro I J D P Ωξ rξ φξ t₀ D₁ M hsol hchart hrows
  have hP : paperChartDomain I J x D = P := by
    ext p
    exact ⟨fun hp => hp.1,fun hp => ⟨hp, hp.1, hx.mapsTo hp.2⟩⟩
  have hIn : I.Nontrivial := ⟨uIn,⟨le_rfl,hu.le⟩,Elem.uEps ε,⟨hu.le,le_rfl⟩,hu.ne⟩
  have hsolP := (bn05_two_charts ordConnected_Icc hIn hx (Subset.refl D) hsol).2
  rw [hP] at hsolP
  have hUDJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hξ
  have hUDW := uniqueDiffOn_Icc hw
  have ht : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨le_max_left _ _, ?_⟩
  rintro ⟨u,z⟩ hp
  have hline (y : ℝ) (hy : y ∈ Icc w₀ (0:ℝ)) : (u,y) ∈ D := ⟨hp.1,hy⟩
  have hlineP (y : ℝ) (hy : y ∈ J) : (u,y) ∈ P := ⟨hp.1,hy⟩
  have trace (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F D) (y : ℝ)
      (hy : y ∈ Icc w₀ (0:ℝ)) :
      derivWithin (fun v => F (u,v)) (Icc w₀ (0:ℝ)) y = partialV D F (u,y) :=
    (GammaCe.trace_hasDerivWithinAt hline
      (hF.differentiableOn (by norm_num) _ (hline y hy))).derivWithin (hUDW y hy)
  have traceP (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F P) :
      derivWithin (fun v => F (u,v)) J z = partialV P F (u,z) :=
    (GammaCe.trace_hasDerivWithinAt hlineP
      (hF.differentiableOn (by norm_num) _ hp)).derivWithin (hUDJ z hp.2)
  have lineCont (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F D) :
      ContDiffOn ℝ 1 (fun v => F (u,v)) (Icc w₀ (0:ℝ)) :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) hline
  have hΩ : ContDiffOn ℝ 1 Ω D := hsol.2.2.1.of_le (by norm_num)
  have hr : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 1 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hlog : ContDiffOn ℝ 1 (fun p => Real.log (Ω p)) D :=
    hΩ.log (fun p hp' => (hsol.2.2.2.2.2.1 p hp').ne')
  have hgeom (y : ℝ) (hy : y ∈ Icc w₀ (0:ℝ)) : |u| ∈ Icc t₀ 1 ∧ |y| ≤ B := by
    refine ⟨(bncdH5_strip_u_range hεa hε huIn hp.1).2, ?_⟩
    rw [abs_of_nonpos hy.2]
    rw [abs_of_neg hw] at hW
    linarith [hy.1]
  have h := bncdH5_weighted_chart n hn a A K B t₀ ha hA hK hB ht
    J (Icc w₀ 0) x (fun v => Ω (u,v)) (fun v => r (u,v)) (fun v => φ (u,v))
    (fun _ => |u|) id hUDJ hUDW (hx.contDiffOn.of_le (by norm_num)) hx.mapsTo
    (lineCont Ω hΩ) (lineCont r hr) (lineCont φ hφ) hchart hgeom
    (fun y hy => by
      rw [trace r hr y hy, trace φ hφ y hy, trace _ hlog y hy]
      exact hrows _ (hline y hy))
  have hrξ : ContDiffOn ℝ 1 rξ P := hsolP.2.2.2.1.of_le (by norm_num)
  have hφξ : ContDiffOn ℝ 1 φξ P := hsolP.2.2.2.2.1.of_le (by norm_num)
  have hlogξ : ContDiffOn ℝ 1 (fun p => Real.log (Ωξ p)) P :=
    (hsolP.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).log
      (fun p hp' => (hsolP.2.2.2.2.2.1 p hp').ne')
  have hpoint := h.2 z hp.2
  change M⁻¹ ≤ Ωξ (u,z) ∧ Ωξ (u,z) ≤ M ∧ 0 ≤ rξ (u,z) ∧ rξ (u,z) ≤ M ∧
    |derivWithin (fun v => rξ (u,v)) J z|+|derivWithin (fun v => φξ (u,v)) J z|+
      |derivWithin (fun v => Real.log (Ωξ (u,v))) J z| ≤ M at hpoint
  rwa [traceP rξ hrξ, traceP φξ hφξ, traceP _ hlogξ] at hpoint

end CriticalCollapse.BnChainB
