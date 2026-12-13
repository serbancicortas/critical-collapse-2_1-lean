module

public import CriticalCollapse.Proofs.NonColl.CornerConstruction
public import CriticalCollapse.Proofs.NonColl.TwoSidedConeJets
public import CriticalCollapse.Proofs.NonColl.CornerObstruction

@[expose] public section

namespace CriticalCollapse.NonColl

open Set CentreExt Loc4 Loc4b
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439 footnote; BN-06(iv)): the actual Definition 6.1 radius
prescription and rescaled logarithmic centre datum have no C4 mixed
solution on ANY sufficiently small corner. The smooth reference, lapse
prescription and nonzero fifth-radius mismatch are all constructed from
the background equations. No BN-06/BN-07 or perturbed solution is assumed. -/
theorem nonCollapsingDataDefinition_noC4Corner
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ) :
    ∃ δ ∈ Ioc (0:ℝ) (min (t-a) (b-t)), ∀ η ∈ Ioc (0:ℝ) δ,
      ¬ ∃ O R Φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 4 Λ (Geom.kM (t-η) t (t+η)) O R Φ ∧
        HasCenterData (Geom.kM (t-η) t (t+η))
          (fun s => (1-ε)*phiCenterLog c s) O R Φ ∧
        (∀ v ∈ Icc t (t+η), R (t,v) = r (t,v)) := by
  have hforward : centreTriangle t b ⊆ centreTriangle a b :=
    fun p hp => ⟨hat.le.trans hp.1,hp.2.1,hp.2.2⟩
  have hsF := Model2.isDoubleNullSolution_mono (hs 2 (by norm_num)) hforward
    (uniqueDiffOn_centreTriangle htb)
  have hcF := LocRi191.hasCenterData_restrict (hs 2 (by norm_num)) hcs hforward
    (uniqueDiffOn_centreTriangle htb)
  obtain ⟨p,hp,hpos⟩ := nonCollapsingData_positiveCone htb hsF hcF
  have htp : t < t+p := by linarith [hp.1]
  have hpb : t+p ≤ b := by linarith [hp.2]
  have hsubP : centreTriangle a (t+p) ⊆ centreTriangle a b :=
    fun q hq => ⟨hq.1,hq.2.1,hq.2.2.trans hpb⟩
  have hsP : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a (t+p)) Ω r φ :=
    fun k hk => Model2.isDoubleNullSolution_mono (hs k hk) hsubP
      (uniqueDiffOn_centreTriangle (hat.trans htp))
  have hcP := LocRi191.hasCenterData_restrict (hs 2 (by norm_num)) hcs hsubP
    (uniqueDiffOn_centreTriangle (hat.trans htp))
  obtain ⟨δ,hδ,O,R,Φ,href,hcref,H⟩ := nonCollapsingDataDefinition_twoSidedConeJets
    hat htp (hpb.trans_lt hb) hΛ hc hε hε2 hsP hcP
  have hδp : δ ≤ p := by simpa using hδ.2.trans (min_le_right _ _)
  have hm : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ) (centreTriangle t b) :=
    fun h hh => ⟨le_rfl,by linarith [hh.1],by linarith [hh.2,hp.2]⟩
  have hmB : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ) (centreTriangle a b) :=
    fun h hh => hforward (hm hh)
  have hline : ContDiffOn ℝ ∞ (fun h : ℝ => (t,t+h)) (Icc 0 δ) :=
    contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)
  obtain ⟨hr,hΩ,hφ⟩ := nonCollapsingData_smoothFields hs
  have hrC := hr.comp hline hmB
  have hφC := hφ.comp hline hmB
  have hdr (h : ℝ) (hh : h ∈ Icc 0 δ) :
      derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h =
        partialV (centreTriangle t b) r (t,t+h) := by
    have htline := nonCollapsingData_affineTraceJets hsF.2.1 (uniqueDiffOn_Icc hδ.1)
      (t,t) (0,1) (by simpa [MapsTo] using hm) 1
      (hsF.2.2.2.1.of_le (by norm_num)) h hh
    simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using htline
  have hrv : ∀ h ∈ Icc 0 δ, 0 < derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h := by
    intro h hh
    rw [hdr h hh]
    exact hpos h ⟨hh.1,hh.2.trans hδp⟩
  obtain ⟨C,hC,hCp,hC0,hODE,_⟩ := Eps290.nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior
    hδ.1 (by norm_num : (0:ℝ)<1) ε (hrC.of_le (by simp)) (hφC.of_le (by simp)) hrv
  have hRay : ∀ h ∈ Icc 0 δ,
      derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h =
        derivWithin (fun s => Real.log (C s)) (Icc 0 δ) h *
          derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h -
            r (t,t+h)*(derivWithin (fun s : ℝ => (1-ε)*φ (t,t+s)) (Icc 0 δ) h)^2 := by
    intro h hh
    have he := (hODE h hh).derivWithin (uniqueDiffOn_Icc hδ.1 h hh)
    have he' := (eq_div_iff (hrv h hh).ne').mp he
    rw [derivWithin_const_mul_field]
    dsimp only [Function.comp_def] at he'
    linarith
  have hjets := H C hC hCp hC0 hRay
  have hbad := hjets.2.2.2.2.2
  have hδorig : δ ≤ min (t-a) (b-t) := le_min
    (hδ.2.trans (min_le_left _ _)) (hδp.trans hp.2)
  refine ⟨δ,⟨hδ.1,hδorig⟩,?_⟩
  intro η hη
  have hsub : centreTriangle (t-η) (t+η) ⊆ centreTriangle (t-δ) (t+δ) := by
    intro q hq
    exact ⟨by linarith [hq.1,hη.2],hq.2.1,by linarith [hq.2.2,hη.2]⟩
  have hηtri : t-η < t+η := by linarith [hη.1]
  have hrefη := Model2.isDoubleNullSolution_mono (href 4 (by norm_num)) hsub
    (uniqueDiffOn_centreTriangle hηtri)
  have hcrefη := LocRi191.hasCenterData_restrict (href 2 (by norm_num)) hcref hsub
    (uniqueDiffOn_centreTriangle hηtri)
  have hmR : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ)
      (centreTriangle (t-δ) (t+δ)) :=
    fun h hh => ⟨by linarith [hδ.1],by linarith [hh.1],by linarith [hh.2]⟩
  have hRC : ContDiffOn ℝ 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) :=
    (href 4 (by norm_num)).2.2.2.1.comp (hline.of_le (by simp)) hmR
  have hrestrict (f : ℝ → ℝ) (hf : ContDiffOn ℝ 5 f (Icc 0 δ)) :
      iteratedDerivWithin 5 f (Icc 0 η) 0 = iteratedDerivWithin 5 f (Icc 0 δ) 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset (Icc_subset_Icc le_rfl hη.2)
        (uniqueDiffOn_Icc hη.1) (uniqueDiffOn_Icc hδ.1) hf (left_mem_Icc.mpr hη.1.le)]
  apply nonCollapsingDataDefinition_noC4_of_radiusMismatch
    (by linarith [hη.1]) (by linarith [hη.1]) hΛ hrefη hcrefη
  have hrc5 : ContDiffOn ℝ 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) := hrC.of_le (by simp)
  simpa only [add_sub_cancel_left,hrestrict (fun h => r (t,t+h)) hrc5,
    hrestrict (fun h => R (t,t+h)) hRC] using hbad

end CriticalCollapse.NonColl
