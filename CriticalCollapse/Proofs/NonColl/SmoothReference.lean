module

public import CriticalCollapse.Proofs.NonColl.PrescribedConeJets
public import CriticalCollapse.Proofs.LocexFrozen208.Final
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter Topology CentreExt
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06, BRANCH-NEGATIVE section 3.4): local centre existence constructs
the smooth reference with the rescaled datum. On one positive vertex
interval, every prescribed log-lapse satisfying Ray v and normalization
then has all four actual outgoing compatibility clauses. The interval
and reference are chosen before the prescribed lapse. There is no
assumed perturbed backward solution, reference solution, jet table,
or BN-06/BN-07 premise. This is the pure-data part; mixed traces and
the identification with the full physical background remain separate. -/
theorem nonCollapsingDataDefinition_cornerReference
    {t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (htb : t < b) (hb : b < 0) (hΛ : Λ < 0) (hc : c ≠ 0)
    (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle t b) Ω r φ)
    (hcs : HasCenterData (centreTriangle t b) (phiCenterLog c) Ω r φ) :
    ∃ δ ∈ Ioc (0:ℝ) (b-t), ∃ O R Φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle t (t+δ)) O R Φ) ∧
      HasCenterData (centreTriangle t (t+δ)) (fun s => (1-ε)*phiCenterLog c s) O R Φ ∧
      ∀ L : ℝ → ℝ, ContDiffOn ℝ 3 L (Icc 0 δ) → L 0 = 0 →
        (∀ h ∈ Icc 0 δ,
          derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h =
            derivWithin L (Icc 0 δ) h * derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h -
              r (t,t+h) * (derivWithin (fun s : ℝ => (1-ε)*φ (t,t+s)) (Icc 0 δ) h)^2) →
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
  have ht0 : t < 0 := htb.trans hb
  let F : ℝ → ℝ := fun s => (1-ε)*phiCenterLog c s
  have hF : ContDiffOn ℝ ∞ F (Iio 0) := by
    have hlog : ContDiffOn ℝ ∞ (fun s : ℝ => Real.log (-s)) (Iio 0) :=
      contDiffOn_id.neg.log (fun s hs => neg_ne_zero.mpr (ne_of_lt hs))
    exact contDiffOn_const.mul (contDiffOn_const.mul hlog)
  obtain ⟨η,hη,Hη⟩ := LocexFrozen208.localExistenceAtCenter_proof Λ hΛ t F
    ⟨Iio 0,isOpen_Iio.mem_nhds ht0,hF⟩
  let δ := min η (b-t)/2
  have hδ : 0 < δ := half_pos (lt_min hη (sub_pos.mpr htb))
  have hδη : δ < η := by
    have hh := min_le_left η (b-t)
    dsimp only [δ]
    linarith
  have hδb : δ ≤ b-t := by
    have hh := min_le_right η (b-t)
    dsimp only [δ]
    linarith
  have htd : t < t+δ := by linarith
  obtain ⟨O,R,Φ,href,hcref,_hunique⟩ := Hη (t+δ) ⟨htd,by linarith⟩
  have hsub : centreTriangle t (t+δ) ⊆ centreTriangle t b :=
    fun p hp => ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
  have hs' : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle t (t+δ)) Ω r φ :=
    fun k hk => Model2.isDoubleNullSolution_mono (hs k hk) hsub (uniqueDiffOn_centreTriangle htd)
  have hcs' := LocRi191.hasCenterData_restrict (hs 2 (by norm_num)) hcs hsub
    (uniqueDiffOn_centreTriangle htd)
  refine ⟨δ,⟨hδ,hδb⟩,O,R,Φ,href,hcref,?_⟩
  intro L hL hL0 hRay
  exact nonCollapsingDataDefinition_prescribedConeJets htd (by linarith) le_rfl hδ le_rfl
    hΛ hc hε hε2 hs' hcs' href hcref hL hL0 hRay

end CriticalCollapse.NonColl
