module

public import CriticalCollapse.Proofs.NonColl.TwoSidedReference
public import CriticalCollapse.Proofs.NonColl.PhysicalLapseJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter Topology CentreExt
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(i)--(iv)): the actual prescribed cone jets match a constructed
smooth centre solution on BOTH sides of the vertex. The reference and
positive width precede the prescribed lapse. Its only conditions are
the defining Ray equation, positivity, regularity and normalization.
The exact fifth-radius obstruction is retained. -/
theorem nonCollapsingDataDefinition_twoSidedConeJets
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ) :
    ∃ δ ∈ Ioc (0:ℝ) (min (t-a) (b-t)), ∃ O R Φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ
        (centreTriangle (t-δ) (t+δ)) O R Φ) ∧
      HasCenterData (centreTriangle (t-δ) (t+δ))
        (fun s => (1-ε)*phiCenterLog c s) O R Φ ∧
      ∀ C : ℝ → ℝ, ContDiffOn ℝ 3 C (Icc 0 δ) →
        (∀ h ∈ Icc 0 δ, 0 < C h) → C 0 = 1 →
        (∀ h ∈ Icc 0 δ,
          derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h =
            derivWithin (fun s => Real.log (C s)) (Icc 0 δ) h *
              derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h -
                r (t,t+h)*(derivWithin (fun s : ℝ => (1-ε)*φ (t,t+s)) (Icc 0 δ) h)^2) →
        (∀ j ≤ 5, iteratedDerivWithin j (fun h : ℝ => (1-ε)*φ (t,t+h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => Φ (t,t+h)) (Icc 0 δ) 0) ∧
        (∀ j ≤ 4, iteratedDerivWithin j (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0) ∧
        (∀ j ≤ 3, iteratedDerivWithin j (fun h => Real.log (C h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => Real.log (O (t,t+h))) (Icc 0 δ) 0) ∧
        (∀ j ≤ 3, iteratedDerivWithin j (fun h => Real.sqrt (C h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => Real.sqrt (O (t,t+h))) (Icc 0 δ) 0) ∧
        (iteratedDerivWithin 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 -
          iteratedDerivWithin 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0 =
            (3*|Λ|/16)*ε*(2-ε)*c^2/t^2) ∧
        (iteratedDerivWithin 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 ≠
          iteratedDerivWithin 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0) := by
  have ht0 : t < 0 := htb.trans hb
  have hF : ContDiffOn ℝ ∞ (fun s => (1-ε)*phiCenterLog c s) (Iio 0) := by
    unfold phiCenterLog
    exact contDiffOn_const.mul (contDiffOn_const.mul
      (contDiffOn_id.neg.log (fun s hs => neg_ne_zero.mpr (ne_of_lt hs))))
  obtain ⟨δ,hδ,O,R,Φ,href,hcref,_⟩ := nonCollapsingData_twoSidedReference
    hΛ (lt_min (sub_pos.mpr hat) (sub_pos.mpr htb))
    ⟨Iio 0,isOpen_Iio.mem_nhds ht0,hF⟩
  have hδa : δ ≤ t-a := hδ.2.trans (min_le_left _ _)
  have hδb : δ ≤ b-t := hδ.2.trans (min_le_right _ _)
  have hsub : centreTriangle (t-δ) (t+δ) ⊆ centreTriangle a b := by
    intro p hp
    exact ⟨by linarith [hp.1],hp.2.1,by linarith [hp.2.2]⟩
  have hab' : t-δ < t+δ := by linarith [hδ.1]
  have hs' : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ
      (centreTriangle (t-δ) (t+δ)) Ω r φ :=
    fun k hk => Model2.isDoubleNullSolution_mono (hs k hk) hsub
      (uniqueDiffOn_centreTriangle hab')
  have hcs' := LocRi191.hasCenterData_restrict (hs 2 (by norm_num)) hcs hsub
    (uniqueDiffOn_centreTriangle hab')
  refine ⟨δ,hδ,O,R,Φ,href,hcref,?_⟩
  intro C hC hCpos hC0 hRay
  have hjets := nonCollapsingDataDefinition_prescribedConeJets hab'
    (by linarith) (by linarith [hδ.1]) hδ.1 le_rfl hΛ hc hε hε2
    hs' hcs' href hcref (hC.log (fun h hh => (hCpos h hh).ne'))
    (by simp [hC0]) hRay
  have hline : ContDiffOn ℝ 3 (fun h : ℝ => (t,t+h)) (Icc 0 δ) :=
    contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)
  have hm : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ)
      (centreTriangle (t-δ) (t+δ)) := by
    intro h hh
    exact ⟨by linarith [hδ.1],by linarith [hh.1],by linarith [hh.2]⟩
  have hO : ContDiffOn ℝ 3 (fun h : ℝ => O (t,t+h)) (Icc 0 δ) :=
    (href 3 (by norm_num)).2.2.1.comp hline hm
  have hphysical := nonCollapsingData_physicalLapseJets
    (uniqueDiffOn_Icc hδ.1) (uniqueDiffOn_Icc hδ.1)
    (left_mem_Icc.mpr hδ.1.le) (left_mem_Icc.mpr hδ.1.le) hC hO hCpos
    (fun h hh => (href 3 (by norm_num)).2.2.2.2.2.1 _ (hm hh)) hjets.2.2.1
  exact ⟨hjets.1,hjets.2.1,hjets.2.2.1,hphysical,hjets.2.2.2⟩

end CriticalCollapse.NonColl
