module

public import CriticalCollapse.Proofs.NonColl.NullCorner
public import CriticalCollapse.Proofs.NonColl.LapseJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set CentreExt LocexJet2 LocexLean Loc4 Loc4b
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(i)–(iv)): all pure outgoing compatibility clauses, including the
actual log-lapse and the nonzero fifth-radius mismatch, for prescribed
cone data and two smooth frozen centre solutions. The prescribed cone
need not have a backward development. Its log-lapse is required only
to obey its defining Ray equation and vertex normalization. Constructing
the smooth centre reference and identifying the physical background
remain source-instantiation obligations; neither BN-07 nor an already
existing perturbed backward solution is assumed. -/
theorem nonCollapsingDataDefinition_prescribedConeJets
    {a b t δ Λ c ε : ℝ} {Ω r φ O R Φ : ℝ × ℝ → ℝ} {L : ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hat : a ≤ t) (hδ : 0 < δ) (htδ : t+δ ≤ b)
    (hΛ : Λ < 0) (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    (hsε : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) O R Φ)
    (hcsε : HasCenterData (centreTriangle a b)
      (fun s => (1-ε)*phiCenterLog c s) O R Φ)
    (hL : ContDiffOn ℝ 3 L (Icc 0 δ)) (hL0 : L 0 = 0)
    (hRay : ∀ h ∈ Icc 0 δ,
      derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h =
        derivWithin L (Icc 0 δ) h * derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h -
          r (t,t+h) * (derivWithin (fun s : ℝ => (1-ε)*φ (t,t+s)) (Icc 0 δ) h)^2) :
    (∀ j ≤ 5,
      iteratedDerivWithin j (fun h : ℝ => (1-ε)*φ (t,t+h)) (Icc 0 δ) 0 =
        iteratedDerivWithin j (fun h : ℝ => Φ (t,t+h)) (Icc 0 δ) 0) ∧
    (∀ j ≤ 4,
      iteratedDerivWithin j (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 =
        iteratedDerivWithin j (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0) ∧
    (∀ j ≤ 3,
      iteratedDerivWithin j L (Icc 0 δ) 0 =
        iteratedDerivWithin j (fun h : ℝ => Real.log (O (t,t+h))) (Icc 0 δ) 0) ∧
    (iteratedDerivWithin 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 -
      iteratedDerivWithin 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0 =
        (3*|Λ|/16)*ε*(2-ε)*c^2/t^2) ∧
    (iteratedDerivWithin 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 ≠
      iteratedDerivWithin 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0) := by
  have ht : t ∈ Icc a b := ⟨hat,by linarith⟩
  have ht0 : t < 0 := ht.2.trans_lt hb
  have htn : (t,t) ∈ centreTriangle a b := ⟨hat,le_rfl,ht.2⟩
  have hJ : UniqueDiffOn ℝ (Icc 0 δ) := uniqueDiffOn_Icc hδ
  have h0 : (0:ℝ) ∈ Icc 0 δ := left_mem_Icc.mpr hδ.le
  have hm : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ) (centreTriangle a b) := by
    intro h hh
    exact ⟨hat,by linarith [hh.1],by linarith [hh.2]⟩
  have hmr : MapsTo (fun h : ℝ => (h/2,t+h/2)) (Icc 0 δ)
      (rhoTDomain (centreTriangle a b)) := by
    intro h hh
    change a ≤ (t+h/2)-h/2 ∧ (t+h/2)-h/2 ≤ (t+h/2)+h/2 ∧ (t+h/2)+h/2 ≤ b
    constructor
    · linarith
    · constructor <;> linarith [hh.1,hh.2]
  have hFs : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ (phiCenterLog c) s := by
    intro s hs
    unfold phiCenterLog
    exact contDiffAt_const.mul (contDiffAt_id.neg.log (by change -s ≠ 0; linarith [hs.2]))
  have hFε : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ (fun s => (1-ε)*phiCenterLog c s) s :=
    fun s hs => contDiffAt_const.mul (hFs s hs)
  obtain ⟨hr,hΩ,hφ⟩ := nonCollapsingData_smoothFields hs
  obtain ⟨hR,hO,hΦ⟩ := nonCollapsingData_smoothFields hsε
  have hbg := nonCollapsingData_radialEquations hab hΛ (hs 2 (by norm_num)) hcs hFs
  have href := nonCollapsingData_radialEquations hab hΛ (hsε 2 (by norm_num)) hcsε hFε
  have hjet := nonCollapsingDataDefinition_actualConeJets
    (nonCollapsingData_radialTriangle hab) (nonCollapsingData_radialTriangle hab)
    hbg href (contDiffOn_pullbackRhoT hr) (contDiffOn_pullbackRhoT hΩ)
    (contDiffOn_pullbackRhoT hφ) (contDiffOn_pullbackRhoT hR)
    (contDiffOn_pullbackRhoT hO) (contDiffOn_pullbackRhoT hΦ)
    hJ h0 hmr hmr ht ht0 hΛ hc hε hε2
  have hpull (f : ℝ × ℝ → ℝ) (h : ℝ) :
      pullbackRhoT f (h/2,t+h/2) = f (t,t+h) := by
    unfold pullbackRhoT
    dsimp only [Function.comp_apply,rhoTInv]
    apply congrArg f
    ext <;> dsimp <;> ring
  simp only [hpull] at hjet
  have hline : ContDiffOn ℝ ∞ (fun h : ℝ => (t,t+h)) (Icc 0 δ) :=
    contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)
  have hReg (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (centreTriangle a b)) :=
    hf.comp hline hm
  have hlog : ContDiffOn ℝ ∞ (fun q => Real.log (O q)) (centreTriangle a b) :=
    hO.log (fun p hp => ((hsε 2 (by norm_num)).2.2.2.2.2.1 p hp).ne')
  have hRv : derivWithin (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0 = 1/2 := by
    have H := nonCollapsingData_affineTraceJets (hsε 2 (by norm_num)).2.1 hJ
      (t,t) (0,1) (by simpa [MapsTo] using hm) 1 (hR.of_le (by simp)) 0 h0
    simpa [← partialV_eq_dirD,iteratedDerivWithin_one,
      (hcsε.2 (t,t) htn rfl).1] using H
  have hLj := nonCollapsingDataDefinition_lapseJets_of_ray hJ hJ h0 h0
    ((hReg r hr).of_le (by simp))
    (contDiffOn_const.mul ((hReg φ hφ).of_le (by simp))) hL
    ((hReg R hR).of_le (by simp)) ((hReg Φ hΦ).of_le (by simp))
    ((hReg _ hlog).of_le (by simp)) hRay
    (nonCollapsingData_coneRay (hsε 3 (by norm_num)) hJ hm) hjet.2.1
    (fun j hj => hjet.1 j (by omega))
    (by simpa [(hcsε.2 (t,t) htn rfl).2.2.2.2.1] using hL0)
    (by change derivWithin (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0 ≠ 0
        rw [hRv]; norm_num)
  exact ⟨hjet.1,hjet.2.1,hLj,hjet.2.2.1,hjet.2.2.2⟩

end CriticalCollapse.NonColl
