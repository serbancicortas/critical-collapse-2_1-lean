module

public import CriticalCollapse.Proofs.Mgp282.RadiusRelabel
public import CriticalCollapse.Proofs.Mgp282.InitialJacobian

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- MASS-GAP L628: radius in the flow chart after replacing the original
incoming label by its initial radius. -/
noncomputable def radiusLabelFlow (f : ℝ → ℝ) (I : Set ℝ) (ρ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => ρ (radiusRelabelInverse f I p)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): initial-radius
reparameterization gives a C² flow chart with positive Jacobian and the
same incoming flow equation. The derivative formula is the exact change
from the v-label Jacobian to the initial-radius Jacobian. -/
lemma radiusLabelFlow_regular {c d : ℝ} {f f' : ℝ → ℝ} {V U : Set (ℝ × ℝ)}
    {ρ gb : ℝ × ℝ → ℝ}
    (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc c d))
    (hfd : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hfp : ∀ x ∈ Icc c d, 0 < f' x)
    (hu : UniqueDiffOn ℝ V) (hV : MapsTo Prod.snd V (Icc c d))
    (hρ : ContDiffOn ℝ 2 ρ V) (hb : BijOn (flowMap ρ) V U)
    (hJ : ∀ p ∈ V, 0 < partialV V ρ p)
    (hflow : ∀ p ∈ V, partialU V ρ p = -(gb (flowMap ρ p)) / 2) :
    let W := radiusRelabelMap f '' V
    let R := radiusLabelFlow f (Icc c d) ρ
    ContDiffOn ℝ 2 R W ∧ BijOn (flowMap R) W U ∧
      (∀ p ∈ V, partialV W R (radiusRelabelMap f p) = partialV V ρ p / f' p.2) ∧
      (∀ p ∈ W, 0 < partialV W R p) ∧
      (∀ p ∈ W, partialU W R p = -(gb (flowMap R p)) / 2) := by
  dsimp only
  let I := Icc c d
  let T := radiusRelabelMap f
  let Ti := radiusRelabelInverse f I
  let W := T '' V
  let R := radiusLabelFlow f I ρ
  obtain ⟨hTb,hTl,hTm,hTc,hTic⟩ := radiusRelabel_regular hcd hf hfd hfp hV
  change LeftInvOn Ti T V at hTl
  have hWU := radiusRelabel_uniqueDiffOn hu hV hfd hfp
  have hRc : ContDiffOn ℝ 2 R W := hρ.comp hTic hTm
  have heχ : ∀ p ∈ V, flowMap R (T p) = flowMap ρ p := by
    intro p hp
    change (p.1,ρ (Ti (T p))) = (p.1,ρ p)
    rw [hTl hp]
  have hRb : BijOn (flowMap R) W U := by
    refine ⟨?_,?_,?_⟩
    · rintro q ⟨p,hp,rfl⟩
      rw [heχ p hp]
      exact hb.mapsTo hp
    · rintro q ⟨p,hp,rfl⟩ z ⟨p',hp',rfl⟩ he
      rw [heχ p hp,heχ p' hp'] at he
      exact congrArg T (hb.injOn hp hp' he)
    · intro q hq
      obtain ⟨p,hp,he⟩ := hb.surjOn hq
      exact ⟨T p,mem_image_of_mem T hp,(heχ p hp).trans he⟩
  have hparts : ∀ p ∈ V,
      partialU W R (T p) = partialU V ρ p ∧
      partialV W R (T p) = partialV V ρ p / f' p.2 := by
    intro p hp
    have hinv := (radiusLabel_inverse hcd hf hfd hfp).2.2 p.2 (hV hp)
    have hm : MapsTo Prod.snd W (f '' I) := by
      rintro q ⟨z,hz,rfl⟩
      exact mem_image_of_mem _ (hV hz)
    change HasDerivWithinAt (Function.invFunOn f I) (f' p.2)⁻¹ (f '' I) (T p).2 at hinv
    have hdTi : HasFDerivWithinAt Ti
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((f' p.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) W (T p) := by
      have hz := hinv.comp_hasFDerivWithinAt (T p)
        (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := T p) (s := W)) hm
      convert! (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := T p) (s := W)).prodMk hz using 1
    have hdρ : HasFDerivWithinAt ρ (fderivWithin ℝ ρ V p) V (Ti (T p)) := by
      rw [hTl hp]
      exact (hρ.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    have hd := hdρ.comp (T p) hdTi hTm
    have heU := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1,0))
      (hd.fderivWithin (hWU (T p) (mem_image_of_mem T hp)))
    have heR := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0,1))
      (hd.fderivWithin (hWU (T p) (mem_image_of_mem T hp)))
    constructor
    · simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_apply,smul_eq_mul,mul_zero] at heU
      convert! heU using 1
    · change partialV W R (T p) = _ at heR
      rw [Calc.fderivWithin_eq_partials] at heR
      simpa [partialV,div_eq_mul_inv,mul_comm] using heR
  refine ⟨hRc,hRb,fun p hp => (hparts p hp).2,?_,?_⟩
  · rintro q ⟨p,hp,rfl⟩
    rw [(hparts p hp).2]
    exact div_pos (hJ p hp) (hfp p.2 (hV hp))
  · rintro q ⟨p,hp,rfl⟩
    rw [(hparts p hp).1,heχ p hp]
    exact hflow p hp

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): the normalized
flow inverse is C², by composing the old flow inverse with radius relabelling. -/
lemma radiusLabelFlow_inverse {c d : ℝ} {f f' : ℝ → ℝ} {V U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc c d))
    (hfd : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hfp : ∀ x ∈ Icc c d, 0 < f' x) (hV : MapsTo Prod.snd V (Icc c d))
    (hψ : ContDiffOn ℝ 2 ψ U) (hmψ : MapsTo ψ U V)
    (hl : LeftInvOn ψ (flowMap ρ) V) (hr : RightInvOn ψ (flowMap ρ) U) :
    let W := radiusRelabelMap f '' V
    let R := radiusLabelFlow f (Icc c d) ρ
    let Ψ := radiusRelabelMap f ∘ ψ
    LeftInvOn Ψ (flowMap R) W ∧ RightInvOn Ψ (flowMap R) U ∧ ContDiffOn ℝ 2 Ψ U := by
  dsimp only
  obtain ⟨hb,hleft,-,hc,-⟩ := radiusRelabel_regular hcd hf hfd hfp hV
  have he : ∀ p ∈ V, flowMap (radiusLabelFlow f (Icc c d) ρ) (radiusRelabelMap f p) = flowMap ρ p := by
    intro p hp
    change (p.1,ρ (radiusRelabelInverse f (Icc c d) (radiusRelabelMap f p))) = (p.1,ρ p)
    rw [hleft hp]
  refine ⟨?_,?_,hc.comp hψ hmψ⟩
  · rintro q ⟨p,hp,rfl⟩
    change radiusRelabelMap f (ψ (flowMap (radiusLabelFlow f (Icc c d) ρ) (radiusRelabelMap f p))) = _
    rw [he p hp,hl hp]
  · intro q hq
    change flowMap (radiusLabelFlow f (Icc c d) ρ) (radiusRelabelMap f (ψ q)) = q
    rw [he (ψ q) (hmψ hq),hr hq]

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): the normalized
flow has its prescribed initial radius, and its initial Jacobian is one. -/
lemma radiusLabelFlow_initial {c d a : ℝ} {f f' : ℝ → ℝ} {V : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ}
    (hcd : c < d) (hf : ContDiffOn ℝ 2 f (Icc c d))
    (hfd : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hfp : ∀ x ∈ Icc c d, 0 < f' x)
    (hinit : ∀ x ∈ Icc c d, (a,x) ∈ V ∧ ρ (a,x) = f x)
    (hR : DifferentiableOn ℝ (radiusLabelFlow f (Icc c d) ρ) (radiusRelabelMap f '' V)) :
    let W := radiusRelabelMap f '' V
    let R := radiusLabelFlow f (Icc c d) ρ
    ∀ y ∈ f '' Icc c d, R (a,y) = y ∧ partialV W R (a,y) = 1 := by
  dsimp only
  obtain ⟨hm,-,-⟩ := radiusLabel_inverse hcd hf hfd hfp
  have himage := hf.continuousOn.image_Icc_of_monotoneOn hcd.le hm.monotoneOn
  have hmap : MapsTo (fun y => (a,y)) (Icc (f c) (f d)) (radiusRelabelMap f '' V) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := himage.symm ▸ hy
    exact ⟨(a,x),(hinit x hx).1,rfl⟩
  have he : ∀ y ∈ Icc (f c) (f d), radiusLabelFlow f (Icc c d) ρ (a,y) = y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := himage.symm ▸ hy
    change ρ (a,Function.invFunOn f (Icc c d) (f x)) = f x
    rw [hm.injOn.leftInvOn_invFunOn hx,(hinit x hx).2]
  have hfc : f c < f d := hm ⟨le_rfl,hcd.le⟩ ⟨hcd.le,le_rfl⟩ hcd
  have hJ := flowMap_initial_jacobian hfc hR hmap he
  intro y hy
  rw [himage] at hy
  exact ⟨he y hy,hJ y hy⟩

end CriticalCollapse.Mgp282
