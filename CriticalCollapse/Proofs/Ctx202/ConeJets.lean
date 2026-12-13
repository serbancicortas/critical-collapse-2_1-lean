module

public import CriticalCollapse.Proofs.Ctx202.GaugeClass
public import CriticalCollapse.Proofs.Ctx202.GaugeFinite
public import CriticalCollapse.Proofs.Inv.FieldClasses

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv

/-- Graph node CTX-GC(a), calculus step:
the derivative of a jet is its next within-interval jet. -/
theorem jet_hasDeriv {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) {j : ℕ} (hj : j < 3)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j+1) f (Icc a b) x) (Icc a b) x := by
  rw [iteratedDerivWithin_succ]
  exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc hab) x hx).hasDerivWithinAt

/-- Graph node CTX-GC(a), calculus step:
the first within-interval chain rule on arbitrary vertex intervals. -/
theorem cone_comp_one {a b c d : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 3 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin 1 (f ∘ g) (Icc a b) x =
      iteratedDerivWithin 1 f (Icc c d) (g x)*iteratedDerivWithin 1 g (Icc a b) x := by
  simp only [iteratedDerivWithin_one]
  exact derivWithin_comp x (hf.differentiableOn (by norm_num) (g x) (hm hx))
    (hg.differentiableOn (by norm_num) x hx) hm

/-- Graph node CTX-GC(a), calculus step:
the second within-interval chain rule, including both endpoints. -/
theorem cone_comp_two {a b c d : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d)
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 3 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin 2 (f ∘ g) (Icc a b) x =
      iteratedDerivWithin 2 f (Icc c d) (g x)*iteratedDerivWithin 1 g (Icc a b) x^2+
      iteratedDerivWithin 1 f (Icc c d) (g x)*iteratedDerivWithin 2 g (Icc a b) x := by
  have he : EqOn (iteratedDerivWithin 1 (f ∘ g) (Icc a b))
      (fun y => iteratedDerivWithin 1 f (Icc c d) (g y)*iteratedDerivWithin 1 g (Icc a b) y)
      (Icc a b) := fun y hy => cone_comp_one hf hg hm hy
  rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
  have df := jet_hasDeriv hcd hf (j := 1) (by norm_num) (hm hx)
  have dg1 := jet_hasDeriv hab hg (j := 1) (by norm_num) hx
  have dg0 := jet_hasDeriv hab hg (j := 0) (by norm_num) hx
  simp only [iteratedDerivWithin_zero] at dg0
  have hh := (df.comp x dg0 hm).mul dg1
  refine (hh.derivWithin (uniqueDiffOn_Icc hab x hx)).trans ?_
  simp only [Function.comp_apply,Nat.reduceAdd]
  ring

/-- Graph node CTX-GC(a), calculus step:
the third within-interval chain rule on the actual closed intervals. -/
theorem cone_comp_three {a b c d : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d)
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 3 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin 3 (f ∘ g) (Icc a b) x =
      iteratedDerivWithin 3 f (Icc c d) (g x)*iteratedDerivWithin 1 g (Icc a b) x^3+
      3*iteratedDerivWithin 2 f (Icc c d) (g x)*iteratedDerivWithin 1 g (Icc a b) x*
        iteratedDerivWithin 2 g (Icc a b) x+
      iteratedDerivWithin 1 f (Icc c d) (g x)*iteratedDerivWithin 3 g (Icc a b) x := by
  have he : EqOn (iteratedDerivWithin 2 (f ∘ g) (Icc a b))
      (fun y => iteratedDerivWithin 2 f (Icc c d) (g y)*iteratedDerivWithin 1 g (Icc a b) y^2+
        iteratedDerivWithin 1 f (Icc c d) (g y)*iteratedDerivWithin 2 g (Icc a b) y)
      (Icc a b) := fun y hy => cone_comp_two hab hcd hf hg hm hy
  rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
  have df2 := jet_hasDeriv hcd hf (j := 2) (by norm_num) (hm hx)
  have df1 := jet_hasDeriv hcd hf (j := 1) (by norm_num) (hm hx)
  have dg2 := jet_hasDeriv hab hg (j := 2) (by norm_num) hx
  have dg1 := jet_hasDeriv hab hg (j := 1) (by norm_num) hx
  have dg0 := jet_hasDeriv hab hg (j := 0) (by norm_num) hx
  simp only [iteratedDerivWithin_zero] at dg0
  have hh := ((df2.comp x dg0 hm).mul (dg1.fun_pow 2)).add ((df1.comp x dg0 hm).mul dg2)
  refine (hh.derivWithin (uniqueDiffOn_Icc hab x hx)).trans ?_
  simp only [Function.comp_apply,Nat.reduceAdd]
  push_cast
  ring

/-- Graph node CTX-GC(a): the actual model
and normalized cone radii and the actual gauge satisfy both differentiated
cone identities. These are the source identities before division by Hc-prime;
no regularity or chain identity is added as a hypothesis. -/
theorem ctxGc_cone_jet_identities {Λ R a u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    let I := Icc u₁ (u₁+ℓ)
    let J := Icc u₁ (u₁+cnConeLength r u₁ ℓ)
    let Ψ := coneGauge r u₁ ℓ
    let Hm := modelConeRadius r u₁
    let Hc := cnConeRadius r u₁ ℓ
    ∀ v ∈ I,
      iteratedDerivWithin 1 Hc J (Ψ v)*iteratedDerivWithin 2 Ψ I v =
        iteratedDerivWithin 2 Hm I v-
          iteratedDerivWithin 2 Hc J (Ψ v)*iteratedDerivWithin 1 Ψ I v^2 ∧
      iteratedDerivWithin 1 Hc J (Ψ v)*iteratedDerivWithin 3 Ψ I v =
        iteratedDerivWithin 3 Hm I v-
          iteratedDerivWithin 3 Hc J (Ψ v)*iteratedDerivWithin 1 Ψ I v^3-
          3*iteratedDerivWithin 2 Hc J (Ψ v)*iteratedDerivWithin 1 Ψ I v*iteratedDerivWithin 2 Ψ I v := by
  dsimp only
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  let J := Icc u₁ (u₁+cnConeLength r u₁ ℓ)
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hΨ,hfix,_,_⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ (Function.invFunOn Ψ I) I (Ψ '' I) at hΨ
  change Ψ u₁ = u₁ at hfix
  obtain ⟨hlen,_,_,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hj : u₁ < u₁+cnConeLength r u₁ ℓ := by linarith
  have hmap : MapsTo Ψ I J := by
    intro v hv
    have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
    have h1 : u₁+ℓ ∈ I := ⟨hcb.le,le_rfl⟩
    have hLo := hΨ.strictMonoOn.monotoneOn h0 hv hv.1
    have hHi := hΨ.strictMonoOn.monotoneOn hv h1 hv.2
    rw [hfix] at hLo
    refine ⟨hLo,?_⟩
    have he : u₁+cnConeLength r u₁ ℓ = Ψ (u₁+ℓ) := by
      dsimp [Ψ,cnConeLength]
      ring
    change Ψ v ≤ u₁+cnConeLength r u₁ ℓ
    rw [he]
    exact hHi
  have hHm : ContDiffOn ℝ 3 (modelConeRadius r u₁) I := by
    apply contDiffOn_const.mul
    apply hsQ.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
    intro v hv
    exact ⟨le_rfl,hv.1,hv.2⟩
  have hHc : ContDiffOn ℝ 3 (cnConeRadius r u₁ ℓ) J := by
    have hh := outgoingTrace_contDiffOn_general hclass.1 le_rfl hj
    have he : cnConeRadius r u₁ ℓ = fun v => 2*outgoingTrace (cnTriple Ω r φ u₁ ℓ).1 u₁ v := by
      funext v
      have hc : rhoTInv (outgoingTracePoint u₁ v) = (u₁,v) := by
        ext <;> dsimp [rhoTInv,outgoingTracePoint] <;> ring
      simp only [cnConeRadius,cnTriple,outgoingTrace,pullbackRhoT,Function.comp_apply,hc]
    rw [he]
    exact contDiffOn_const.mul hh
  have hEq : EqOn (cnConeRadius r u₁ ℓ ∘ Ψ) (modelConeRadius r u₁) I := by
    have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
    have hinv0 : Function.invFunOn Ψ I u₁ = u₁ := by
      have hh := hΨ.leftInvOn h0
      rwa [hfix] at hh
    intro v hv
    change 2*r (Function.invFunOn Ψ I u₁,Function.invFunOn Ψ I (Ψ v)) = 2*r (u₁,v)
    rw [hinv0,hΨ.leftInvOn hv]
  intro v hv
  have h2 := cone_comp_two hcb hj hHc hΨ.contDiffOn hmap hv
  have h3 := cone_comp_three hcb hj hHc hΨ.contDiffOn hmap hv
  rw [iteratedDerivWithin_congr (n := 2) hEq hv] at h2
  rw [iteratedDerivWithin_congr (n := 3) hEq hv] at h3
  constructor <;> nlinarith

end CriticalCollapse.Ctx202
