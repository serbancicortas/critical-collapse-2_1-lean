module

public import CriticalCollapse.Proofs.Cxt273.WeightedTrace
public import CriticalCollapse.Proofs.Cxt273.FourthTraceGlue
public import CriticalCollapse.Proofs.CextO3.C3Cover

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass CextO3
open scoped ENNReal

/-- Graph node C3-UPG#restart-G4-gluing, outgoing trace calculus
: an unweighted top field jet restricts to the actual
outgoing cone with the same finite Holder exponent. -/
theorem outgoing_holder_trace {n : ℕ} {u a b β : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D) (hβ : 0 ≤ β)
    (hS : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hH : c3xHolderDerivativeSize n β (rhoTDomain D) (pullbackRhoT f) < ⊤) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n (fun v => f (u,v)) (Icc a b)) < ⊤ := by
  let γ : ℝ → ℝ × ℝ := fun v => ((v-u)/2,(u+v)/2)
  have hγ : ∀ v, HasDerivAt γ (1/2,1/2) v := by
    intro v
    convert (((hasDerivAt_id v).sub (hasDerivAt_const v u)).div_const 2).prodMk
      (((hasDerivAt_const v u).add (hasDerivAt_id v)).div_const 2) using 1 <;> norm_num [γ]
  have heq (v : ℝ) : rhoTInv (γ v) = (u,v) := by dsimp [rhoTInv,γ]; ext <;> dsimp <;> ring
  have hmap : MapsTo γ (Icc a b) (rhoTDomain D) := by
    intro v hv
    change rhoTInv (γ v) ∈ D
    rw [heq]
    exact hS v hv
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, zDist (γ x) (γ y) ≤ |x-y| := by
    intro x _ y _
    dsimp only [zDist,γ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨abs_nonneg _,?_⟩
    nlinarith [sq_abs (x-y)]
  have hh := affine_trace_holder_of_holder hab (uniqueDiffOn_rhoTDomain hD)
    (contDiffOn_pullbackRhoT hf) hγ hmap (by norm_num) (by norm_num) hβ hlip hH
  have he : pullbackRhoT f ∘ γ = (fun v => f (u,v)) := by
    funext v
    change f (rhoTInv (γ v)) = f (u,v)
    rw [heq]
  rwa [he] at hh

/-- Graph node C3-UPG#restart-G4-gluing, actual source cone
: the old and far fourth radius jets supply the C4
outgoing gauge and its finite fourth beta Holder seminorm on all of S_k.
The overlap and all within-interval derivative identifications are proved. -/
theorem c3Upg_restartGauge {α a τ eta l0 : ℝ} {r : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hτa : τ < a) (hη : 0 < eta) (hητ : eta ≤ τ) (hstep : eta=l0/4)
    (hOld : ContDiffOn ℝ 4 r (centreTriangle 0 τ))
    (hFar : ContDiffOn ℝ 4 r (c3RestartFar a τ eta l0))
    (hOldH : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) < ⊤)
    (hFarH : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) < ⊤) :
    let u := τ-eta
    let t := min a (u+2*l0)
    ContDiffOn ℝ 4 (fun v => 2*r (u,v)) (Icc u t) ∧
    holderSemi1 (α-1/2) (Icc u t) (iteratedDerivWithin 4 (fun v => 2*r (u,v)) (Icc u t)) < ⊤ := by
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let ell := t-u
  let vB := τ-eta/2
  let uB := u+eta/4
  let Q := c3RestartFar a τ eta l0
  let χ := fun x => r (u,u+x)
  let G := fun v => 2*r (u,v)
  have hτ : 0 < τ := hη.trans_le hητ
  have hut : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith only [hη,hstep]
  have hell : eta < ell := by dsimp [ell,u]; linarith only [hut]
  have huB : 0 < uB := by dsimp [uB,u]; linarith only [hη,hητ]
  have hvBt : vB < t := by dsimp [vB]; linarith only [hut,hη]
  have hOldMap : MapsTo (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (Icc 0 eta) (centreTriangle 0 τ) := by
    intro x hx
    exact ⟨by dsimp [u]; linarith only [hητ],by linarith only [hx.1],by dsimp [u]; linarith only [hx.2]⟩
  have hFarMap : MapsTo (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (Icc (eta/2) ell) Q := by
    intro x hx
    refine ⟨⟨by dsimp [u]; linarith only [hητ],by dsimp [uB]; linarith only [hη]⟩,?_,?_⟩
    · dsimp [vB,u]; linarith only [hx.1]
    · change u+x ≤ t
      dsimp [ell] at hx
      linarith only [hx.2]
  have hχ : ContDiffOn ℝ 4 χ (Icc 0 ell) := MiscSmall.sw2Yglue_regular
    (by linarith only [hη] : eta/2 < eta) (by positivity : 0 < eta/2) hell.le
    (hOld.comp (by fun_prop) hOldMap) (hFar.comp (by fun_prop) hFarMap)
  have hG : ContDiffOn ℝ 4 G (Icc u t) := by
    have hm : MapsTo (fun v : ℝ => v-u) (Icc u t) (Icc 0 ell) := by
      intro v hv
      exact ⟨by linarith [hv.1],by dsimp [ell]; linarith [hv.2]⟩
    apply (contDiffOn_const.mul (hχ.comp (by fun_prop) hm)).congr
    intro v _
    change 2*r (u,v) = 2*r (u,u+(v-u))
    rw [show u+(v-u)=v by ring]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc huB).prod (uniqueDiffOn_Icc hvBt)
  have h1 := outgoing_holder_trace (u := u) (by dsimp [u]; linarith only [hη] : u < τ)
    (uniqueDiffOn_centreTriangle hτ) hOld (by linarith only [hα])
    (fun v hv => ⟨by dsimp [u]; linarith only [hητ],hv.1,hv.2⟩) hOldH
  have h2 := outgoing_holder_trace (u := u) hvBt hQ hFar (by linarith only [hα])
    (fun v hv => ⟨⟨by dsimp [u]; linarith only [hητ],by dsimp [uB]; linarith only [hη]⟩,hv⟩) hFarH
  have h1G : holderSemi1 (α-1/2) (Icc u τ) (iteratedDerivWithin 4 G (Icc u τ)) < ⊤ := by
    have he : iteratedDerivWithin 4 G (Icc u τ) =
        (fun v => 2*iteratedDerivWithin 4 (fun v => r (u,v)) (Icc u τ) v) := by
      funext v
      exact iteratedDerivWithin_const_mul_field 2 (fun v => r (u,v))
    rw [he]
    exact holder1_const_mul_finite h1
  have h2G : holderSemi1 (α-1/2) (Icc vB t) (iteratedDerivWithin 4 G (Icc vB t)) < ⊤ := by
    have he : iteratedDerivWithin 4 G (Icc vB t) =
        (fun v => 2*iteratedDerivWithin 4 (fun v => r (u,v)) (Icc vB t) v) := by
      funext v
      exact iteratedDerivWithin_const_mul_field 2 (fun v => r (u,v))
    rw [he]
    exact holder1_const_mul_finite h2
  exact ⟨hG,fourth_holder_glue hη (by linarith only [hα]) (by linarith only [hη]) hut hG h1G h2G⟩

end CriticalCollapse.Cxt273
