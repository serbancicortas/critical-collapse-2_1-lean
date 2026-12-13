module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedBondi
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.RetainedCone

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull

/-- The fixed background scalar datum uses the inverse of twice the radius.
Its jets are the Bondi jets of the supplied fields on the frozen carrier. -/
theorem exteriorIncoming_backgroundProfileJets {n : ℕ} {a V₀ Λ : ℝ} {E : Set (ℝ × ℝ)}
    {Ω r φ rV φV : ℝ × ℝ → ℝ}
    (ha : a < 0) (hV₀ : 0 < V₀)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hPos : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p)
    (hCenter : r (a,b0VGamma n a) = 0)
    (hSub : E ⊆ b0P n a V₀) (hE : UniqueDiffOn ℝ E)
    (hr : EqOn rV r E) (hφ : EqOn φV φ E) :
    let J := Icc 0 (r (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ r φ
    ∀ v, (a,v) ∈ E → ∀ j ≤ 2,
      iteratedDerivWithin j f J (rV (a,v)) = ((BdBondi.radial E rV)^[j] φV) (a,v) := by
  intro J f
  let D := b0P n a V₀
  let L := b0VGamma n a
  let I := Icc L V₀
  let R := fun v => r (a,v)
  let F := fun v => 2 * R v
  let P := fun ρ => φ (a,Function.invFunOn R I ρ)
  have hLV : L < V₀ := (b0Vchart_neg ha).trans hV₀
  have hSlice : MapsTo (fun v => (a,v)) I D := fun _ hv => ⟨le_rfl,ha,hv.1,hv.2⟩
  have hrD := hSol.2.2.2.1
  have hφD := hSol.2.2.2.2.1
  have hRd := hrD.differentiableOn (by norm_num)
  have hR : ContDiffOn ℝ 4 R I := hrD.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice
  have hRp (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    change 0 < derivWithin (fun z => r (a,z)) I v
    rw [(GammaCe.trace_hasDerivWithinAt hSlice (hRd _ (hSlice hv))).derivWithin
      (uniqueDiffOn_Icc hLV v hv)]
    exact hPos _ (hSlice hv)
  obtain ⟨_,hImage,hInv,hLeft,_,hInvReg⟩ := P66ExtB.radialChart_interval hLV hR hRp
  have hPJ : ContDiffOn ℝ 2 P (Icc (R L) (R V₀)) :=
    ((hφD.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice).of_le (by norm_num)).comp
      (hInvReg.of_le (by norm_num)) hInv
  have hRmono := exteriorSlice_strictMono hRd hSlice (fun _ hv => hPos _ (hSlice hv))
  have hFinj : InjOn F I := by
    intro x hx y hy he
    exact hRmono.injOn hx hy (by dsimp [F] at he; linarith)
  change R L = 0 at hCenter
  have hEq : EqOn f P J := by
    rw [show J = R '' I by rw [hImage,hCenter]]
    rintro _ ⟨v,hv,rfl⟩
    change φ (a,Function.invFunOn F I (F v)) = φ (a,Function.invFunOn R I (R v))
    rw [hFinj.leftInvOn_invFunOn hv,hLeft hv]
  intro v hv j hj
  have hv' : v ∈ I := ⟨(hSub hv).2.2.1,(hSub hv).2.2.2⟩
  have hRJ : R v ∈ J := by
    change R v ∈ Icc 0 (R V₀)
    rw [← hCenter,← hImage]
    exact mem_image_of_mem R hv'
  have hReg := exteriorBondi_regularity hSol.2.1 hrD hPos hφD
  rw [hr hv,iteratedDerivWithin_congr hEq hRJ,show J = Icc (R L) (R V₀) by rw [hCenter]]
  have hJet := exteriorBondi_profileJets (m := 2) hLV hrD hSlice (fun _ hz => hPos _ (hSlice hz))
    hPJ (fun i hi => hReg i (by omega)) j hj v hv'
  have hTransfer := exteriorBondi_radialRestrict hSub hE hRd hr hφ
    (m := 2) (fun i hi => hReg i (by omega))
  exact hJet.trans (hTransfer j hj hv).symm

/-- Transfer a common-radius estimate on the two scalar profiles to
the frozen evaluations. Both derivatives are evaluated at the exact
matching radius, including the two endpoints of the exterior interval. -/
theorem exteriorIncoming_frozenConvergence_of_profiles
    {PT Pbg : Set (ℝ × ℝ)} {a W C ε : ℝ} {JE J : Set ℝ}
    {rT φT rV φV : ℝ × ℝ → ℝ} {fT fV : ℝ → ℝ}
    (hImage : ∀ w ∈ Icc 0 W, ∃ v, (a,v) ∈ Pbg ∧ rT (a,w) = rV (a,v))
    (hExterior : ∀ w ∈ Icc 0 W, rT (a,w) ∈ JE)
    (hPert : ∀ w ∈ Icc 0 W, ∀ j ≤ 2,
      iteratedDerivWithin j fT JE (rT (a,w)) = ((BdBondi.radial PT rT)^[j] φT) (a,w))
    (hBg : ∀ v, (a,v) ∈ Pbg → ∀ j ≤ 2,
      iteratedDerivWithin j fV J (rV (a,v)) = ((BdBondi.radial Pbg rV)^[j] φV) (a,v))
    (hClose : ∀ ρ ∈ JE, ∀ j ≤ 2,
      |iteratedDerivWithin j fT JE ρ - iteratedDerivWithin j fV J ρ| ≤ C * ε) :
    (∀ w ∈ Icc 0 W, ∃ v, (a,v) ∈ Pbg ∧ rT (a,w) = rV (a,v)) ∧
    ∀ w v, w ∈ Icc 0 W → (a,v) ∈ Pbg → rT (a,w) = rV (a,v) →
      |φT (a,w) - φV (a,v)| ≤ C * ε ∧
      |bondiDr1 PT rT φT (a,w) - bondiDr1 Pbg rV φV (a,v)| ≤ C * ε ∧
      |bondiDr2 PT rT φT (a,w) - bondiDr2 Pbg rV φV (a,v)| ≤ C * ε := by
  refine ⟨hImage,?_⟩
  intro w v hw hv heq
  have hRow (j : ℕ) (hj : j ≤ 2) :
      |((BdBondi.radial PT rT)^[j] φT) (a,w) -
        ((BdBondi.radial Pbg rV)^[j] φV) (a,v)| ≤ C * ε := by
    have h := hClose (rT (a,w)) (hExterior w hw) j hj
    rwa [hPert w hw j hj,heq,hBg v hv j hj] at h
  exact ⟨hRow 0 (by decide),hRow 1 (by decide),hRow 2 (by decide)⟩

end CriticalCollapse.Cond
