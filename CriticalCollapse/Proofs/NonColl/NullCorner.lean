module

public import CriticalCollapse.Proofs.NonColl.ActualConeJets
public import CriticalCollapse.Proofs.C3Gauge.Normalized
public import CriticalCollapse.Proofs.LocexFrozen208.Bridge
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section

namespace CriticalCollapse.NonColl

open Set CentreExt LocexJet2 LocexLean Loc4 Loc4b
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06, radial/time coordinates): the actual physical centre triangle
has the regular half-domain geometry required by the landed recursion,
including both one-sided temporal endpoints. -/
theorem nonCollapsingData_radialTriangle {a b : ℝ} (hab : a < b) :
    JetDomain (rhoTDomain (centreTriangle a b)) (Icc a b) := by
  have heq : rhoTDomain (centreTriangle a b) = deltaJ a (b-a) := by
    simpa using C3Gauge.loc4Gauge_deltaJ a (b-a)
  refine ⟨uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hab),?_,?_,
    uniqueDiffOn_Icc hab,?_⟩
  · rw [heq]
    exact subset_closure_interior_deltaJ a (sub_pos.mpr hab)
  · intro p hp
    have hsub : rhoTDomain (centreTriangle a b) ⊆ Ici (0:ℝ) ×ˢ (univ : Set ℝ) := by
      intro q hq
      change a ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ b at hq
      refine ⟨?_,mem_univ _⟩
      change 0 ≤ q.1
      linarith only [hq.2.1]
    have H := interior_mono hsub hp
    simpa only [interior_prod_eq,interior_Ici,interior_univ,mem_prod,mem_Ioi,
      mem_univ,and_true] using H
  · intro t ht
    change a ≤ t-0 ∧ t-0 ≤ t+0 ∧ t+0 ≤ b
    simpa using And.intro ht.1 (And.intro (le_refl t) ht.2)

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06, source equations): the frozen double-null solution and centre
normalization imply the radial/time equation carrier used by the jet
recursion. All equations and all first centre jets are derived. -/
theorem nonCollapsingData_radialEquations
    {a b Λ : ℝ} {r Ω φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hΛ : Λ < 0)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasCenterData (centreTriangle a b) F Ω r φ)
    (hF : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ F t) :
    LocexJet2.CentreJetEquations (rhoTDomain (centreTriangle a b)) (Icc a b) Λ
      (pullbackRhoT r) (pullbackRhoT Ω) (pullbackRhoT φ) F := by
  have H := localExistenceAtCenter_rhoTReformulation hΛ hab hs
    (LocexFrozen208.isCenterNormalized_of_hasCenterData hc)
    (LocexFrozen208.model2HasCenterData_of_hasCenterData hc
      (fun t ht => hF t ⟨ht.1,ht.2.2⟩))
  refine ⟨fun q hq => hs.2.2.2.2.2.1 _ hq,
    fun q hq _ => H.2.2.1 q hq,
    fun q hq _ => H.2.1 q hq,
    fun q hq _ => H.2.2.2.1 q hq,?_⟩
  intro t ht
  have htn : (t,t) ∈ centreTriangle a b := ⟨ht.1,le_rfl,ht.2⟩
  have htr : (0,t) ∈ rhoTDomain (centreTriangle a b) := by
    simpa [mem_rhoTDomain_iff,rhoTInv] using htn
  obtain ⟨hr0,hr1,_,_,hφ0,hφ1⟩ := H.2.2.2.2 t htr
  have hΩ0 : pullbackRhoT Ω (0,t) = 1 := by
    simpa [pullbackRhoT,rhoTInv] using (hc.2 (t,t) htn rfl).2.2.2.2.1
  have hΩ1 : partialU (rhoTDomain (centreTriangle a b)) (pullbackRhoT Ω) (0,t) = 0 := by
    rw [partialU_pullbackRhoT
      ((nonCollapsingData_radialTriangle hab).unique_diff _ htr)
      (hs.2.2.1.differentiableOn (by norm_num) _ (by simpa [rhoTInv] using htn))]
    simp [rhoTInv,(hc.2 (t,t) htn rfl).2.2.2.2.2.1,
      (hc.2 (t,t) htn rfl).2.2.2.2.2.2]
  exact ⟨hr0,hr1,hΩ0,hΩ1,hφ0,hφ1⟩

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06): the smoothness required for the actual jet computation follows
from the source assertion of every classical order, with the same fields. -/
theorem nonCollapsingData_smoothFields {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {r Ω φ : ℝ × ℝ → ℝ}
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω r φ) :
    ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ φ D := by
  refine ⟨contDiffOn_infty.mpr (fun k => ?_),
    contDiffOn_infty.mpr (fun k => ?_),contDiffOn_infty.mpr (fun k => ?_)⟩
  · exact (hs (max k 2) (le_max_right _ _)).2.2.2.1.of_le
      (by exact_mod_cast (show k ≤ max k 2+1 by omega))
  · exact (hs (max k 2) (le_max_right _ _)).2.2.1.of_le
      (by exact_mod_cast le_max_left k 2)
  · exact (hs (max k 2) (le_max_right _ _)).2.2.2.2.1.of_le
      (by exact_mod_cast le_max_left k 2)

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(iii)): the frozen Ray v equation restricts to the actual
one-sided outgoing cone, including its vertex. Every ordinary cone
derivative is identified with the frozen within-domain partial. -/
theorem nonCollapsingData_coneRay
    {D : Set (ℝ × ℝ)} {J : Set ℝ} {Λ t : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hJ : UniqueDiffOn ℝ J)
    (hm : MapsTo (fun h : ℝ => (t,t+h)) J D) :
    ∀ h ∈ J,
      derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) J) J h =
        derivWithin (fun s : ℝ => Real.log (Ω (t,t+s))) J h *
          derivWithin (fun s : ℝ => r (t,t+s)) J h -
            r (t,t+h) * (derivWithin (fun s : ℝ => φ (t,t+s)) J h)^2 := by
  have he : (fun h : ℝ => (t,t)+h • (0,1)) = (fun h : ℝ => (t,t+h)) := by
    funext h
    ext <;> simp
  have htrace (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f D) (j : ℕ) (hj : j ≤ 2) :
      ∀ h ∈ J, iteratedDerivWithin j (fun s : ℝ => f (t,t+s)) J h =
        ((partialV D)^[j] f) (t,t+h) := by
    have H := nonCollapsingData_affineTraceJets hs.2.1 hJ (t,t) (0,1)
      (by rwa [he]) j (hf.of_le (by exact_mod_cast hj))
    simpa [show ∀ h : ℝ, (t,t)+h • (0,1) = (t,t+h) from
      fun h => congrFun he h,← partialV_eq_dirD] using H
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hL2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le (by norm_num)).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  intro h hh
  have H := (GtMisc.gt22_pureRadius_equations hs (hm hh)).2
  have hsecond : derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) J) J h =
      partialV D (partialV D r) (t,t+h) := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,
      Function.iterate_succ_apply',Function.iterate_zero_apply] using
        htrace r hr2 2 (by norm_num) h hh
  rw [hsecond]
  simpa only [← iteratedDerivWithin_one,
    htrace r hr2 1 (by norm_num) h hh,htrace φ hφ2 1 (by norm_num) h hh,
    htrace (fun q => Real.log (Ω q)) hL2 1 (by norm_num) h hh,
    Function.iterate_succ_apply,Function.iterate_one,Function.iterate_zero_apply] using H

end CriticalCollapse.NonColl
