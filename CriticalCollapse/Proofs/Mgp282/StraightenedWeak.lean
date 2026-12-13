module

public import CriticalCollapse.Proofs.Mgp282.TransformedTest
public import CriticalCollapse.Proofs.Mgp282.WeakFunctional

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L632–633): the C¹
inverse-chart test and actual change of variables turn the weak null
transport equation into the weak time equation in straightened variables. -/
lemma flowMap_weak_straightening {V U : Set (ℝ × ℝ)} {ρ gb g h : ℝ × ℝ → ℝ}
    {ψ : ℝ × ℝ → ℝ × ℝ}
    (hV : IsOpen V) (hU : IsOpen U) (hρ : ContDiffOn ℝ 2 ρ V)
    (hgb : ContDiffOn ℝ 1 gb U) (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hb : BijOn (flowMap ρ) V U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hmψ : MapsTo ψ U V) (hl : LeftInvOn ψ (flowMap ρ) V)
    (hr : RightInvOn ψ (flowMap ρ) U)
    (hJ : ∀ p ∈ V, 0 < partialV V ρ p)
    (hflow : ∀ p ∈ V, partialU V ρ p = -(gb (flowMap ρ p)) / 2)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U →
      (∫ q, g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
        partialV U gb q / 2 * τ q)) = ∫ q, h q * τ q)
    {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hsζ : HasCompactSupport ζ) (htζ : tsupport ζ ⊆ V) :
    -(∫ p, g (flowMap ρ p) * fderiv ℝ ζ p (1,0)) =
      ∫ p, h (flowMap ρ p) * ζ p := by
  classical
  let χ := flowMap ρ
  let J := partialV V ρ
  let θ := transformedTest U ψ J ζ
  have huV : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have huU : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hρd := hρ.differentiableOn (by norm_num)
  have hχ : ContDiffOn ℝ 2 χ V := contDiffOn_fst.prodMk hρ
  have hJc : ContDiffOn ℝ 1 J V := DoubleNull.contDiffOn_partialV hρ huV
  have hgbR : ContinuousOn (partialV U gb) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hgb) huU).continuousOn
  have hJne : ∀ p ∈ V, J p ≠ 0 := fun p hp => (hJ p hp).ne'
  obtain ⟨hθ,hθs,hθt⟩ := transformedTest_regular hU hχ.continuousOn hb.mapsTo hψ hmψ hr
    hJc hJne (hζ.of_le (by simp)) hsζ htζ
  have htest : EqOn (fun p => θ (χ p) * J p) ζ V := transformedTest_pull hb.mapsTo hl hJne
  have hadj := flowMap_adjoint hV huU hρ hgb (hθ.differentiable (by norm_num)).differentiableOn
    hb.mapsTo hflow
  have hpoint : ∀ p ∈ V,
      (-fderiv ℝ θ (χ p) (1,0) + gb (χ p) / 2 * fderiv ℝ θ (χ p) (0,1) +
        partialV U gb (χ p) / 2 * θ (χ p)) * J p = -fderiv ℝ ζ p (1,0) := by
    intro p hp
    have he := hadj p hp
    rw [Calc.partialU_congr htest hp] at he
    change (-partialU U θ (χ p) + gb (χ p) / 2 * partialV U θ (χ p) +
      partialV U gb (χ p) / 2 * θ (χ p)) * J p = -partialU V ζ p at he
    have heU : partialU U θ (χ p) = fderiv ℝ θ (χ p) (1,0) := by
      rw [partialU, fderivWithin_of_isOpen hU (hb.mapsTo hp)]
    have heR : partialV U θ (χ p) = fderiv ℝ θ (χ p) (0,1) := by
      rw [partialV, fderivWithin_of_isOpen hU (hb.mapsTo hp)]
    have heζ : partialU V ζ p = fderiv ℝ ζ p (1,0) := by
      rw [partialU, fderivWithin_of_isOpen hV hp]
    rwa [heU,heR,heζ] at he
  let F := fun q => g q * (-fderiv ℝ θ q (1,0) + gb q / 2 * fderiv ℝ θ q (0,1) +
    partialV U gb q / 2 * θ q)
  have hFw : (∫ q, F q) = ∫ q, h q * θ q :=
    transport_weak_c1 hU hg hh hgb.continuousOn hgbR hw hθ hθs hθt
  have hF0 : ∀ q, q ∉ U → F q = 0 := by
    intro q hq
    have ht : q ∉ tsupport θ := fun he => hq (hθt he)
    have h0 := image_eq_zero_of_notMem_tsupport ht
    have hd0 := fderiv_of_notMem_tsupport ℝ ht
    simp [F,h0,hd0]
  have hh0 : ∀ q, q ∉ U → h q * θ q = 0 := by
    intro q hq
    have hz : θ q = 0 := image_eq_zero_of_notMem_tsupport (fun he => hq (hθt he))
    rw [hz, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hh0] at hFw
  have himage : χ '' V = U := hb.image_eq
  rw [← himage, flowMap_change_variables hV.measurableSet huV hρd hb.injOn hJ,
    flowMap_change_variables hV.measurableSet huV hρd hb.injOn hJ] at hFw
  have heL : (∫ p in V, J p * F (χ p)) =
      -(∫ p in V, g (χ p) * fderiv ℝ ζ p (1,0)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun hV.measurableSet
    intro p hp
    dsimp only [F]
    have he := hpoint p hp
    calc
      _ = g (χ p) * ((-fderiv ℝ θ (χ p) (1,0) + gb (χ p) / 2 *
          fderiv ℝ θ (χ p) (0,1) + partialV U gb (χ p) / 2 * θ (χ p)) * J p) := by ring
      _ = _ := by rw [he]; ring
  have heR : (∫ p in V, J p * (h (χ p) * θ (χ p))) = ∫ p in V, h (χ p) * ζ p := by
    apply setIntegral_congr_fun hV.measurableSet
    intro p hp
    calc
      _ = h (χ p) * (θ (χ p) * J p) := by ring
      _ = _ := by
        have he : θ (χ p) * J p = ζ p := htest hp
        change h (χ p) * (θ (χ p) * J p) = h (χ p) * ζ p
        rw [he]
  rw [heL, heR] at hFw
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      have hz := fderiv_of_notMem_tsupport ℝ (fun he => hp (htζ he))
      simp [hz]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (fun he => hp (htζ he)), mul_zero])] at hFw
  exact hFw

end CriticalCollapse.Mgp282
