module

public import CriticalCollapse.Proofs.NonColl.SmoothReference
public import CriticalCollapse.Proofs.NonColl.PhysicalLapseJets
public import CriticalCollapse.Proofs.Eps290.ExteriorLapse

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter Topology CentreExt Loc4b
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06, vertex neighbourhood): the normalized radius derivative is
positive on a genuine outgoing segment. Positivity is derived from
the frozen centre data and continuity, rather than added as a premise. -/
theorem nonCollapsingData_positiveCone
    {t b Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (htb : t < b) (hs : IsDoubleNullSolution 2 Λ (centreTriangle t b) Ω r φ)
    (hc : HasCenterData (centreTriangle t b) F Ω r φ) :
    ∃ δ ∈ Ioc (0:ℝ) (b-t), ∀ h ∈ Icc 0 δ,
      0 < partialV (centreTriangle t b) r (t,t+h) := by
  let J := Icc (0:ℝ) (b-t)
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,(sub_pos.mpr htb).le⟩
  have hm : MapsTo (fun h : ℝ => (t,t+h)) J (centreTriangle t b) := by
    intro h hh
    exact ⟨le_rfl,by linarith [hh.1],by linarith [hh.2]⟩
  have hline : ContinuousOn (fun h : ℝ => (t,t+h)) J :=
    continuousOn_const.prodMk (continuousOn_const.add continuousOn_id)
  have hv : ContinuousOn (fun h : ℝ => partialV (centreTriangle t b) r (t,t+h)) J :=
    ((Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1).continuousOn).comp hline hm
  have hp0 : 0 < partialV (centreTriangle t b) r (t,t+(0:ℝ)) := by
    simp [(hc.2 (t,t) ⟨le_rfl,le_rfl,htb.le⟩ rfl).1]
  have H : ∀ᶠ h in 𝓝[J] 0, 0 < partialV (centreTriangle t b) r (t,t+h) :=
    (hv 0 h0).eventually (Ioi_mem_nhds hp0)
  obtain ⟨U,hU,h0U,hsub⟩ := mem_nhdsWithin.mp H
  obtain ⟨ρ,hρ,hBall⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let δ := min (b-t) (ρ/2)
  refine ⟨δ,⟨lt_min (sub_pos.mpr htb) (half_pos hρ),min_le_left _ _⟩,?_⟩
  intro h hh
  apply hsub
  refine ⟨hBall ?_,hh.1,hh.2.trans (min_le_left _ _)⟩
  apply Metric.mem_ball.mpr
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact (hh.2.trans (min_le_right _ _)).trans_lt (by linarith)

/-- Graph nodes P:non-collapsing-data-definition#jet-compatibility and
P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1 and BN-06): a smooth frozen background centre solution
constructs both the actual prescribed positive cone lapse and the
rescaled smooth centre reference, with all four outgoing compatibility
clauses and exact nonzero fifth-radius mismatch. The source ODE and
its complete uniqueness clause are conclusions. No backward existence,
reference solution, positive cone derivative, Ray prescription or
compatibility hypothesis is imposed. Full mixed-corner existence and
transverse trace assembly remain separate obligations. -/
theorem nonCollapsingDataDefinition_constructedCornerData
    {t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (htb : t < b) (hb : b < 0) (hΛ : Λ < 0) (hc : c ≠ 0)
    (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle t b) Ω r φ)
    (hcs : HasCenterData (centreTriangle t b) (phiCenterLog c) Ω r φ) :
    ∃ δ ∈ Ioc (0:ℝ) (b-t), ∃ O R Φ : ℝ × ℝ → ℝ, ∃ C : ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle t (t+δ)) O R Φ) ∧
      HasCenterData (centreTriangle t (t+δ)) (fun s => (1-ε)*phiCenterLog c s) O R Φ ∧
      ContDiffOn ℝ 3 C (Icc 0 δ) ∧ (∀ h ∈ Icc 0 δ, 0 < C h) ∧ C 0 = 1 ∧
      (∀ h ∈ Icc 0 δ, HasDerivWithinAt (fun s => Real.log (C s))
        ((derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h +
          r (t,t+h)*((1-ε)*derivWithin (fun s : ℝ => φ (t,t+s)) (Icc 0 δ) h)^2) /
            derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h) (Icc 0 δ) h) ∧
      (∀ other : ℝ → ℝ, (∀ h ∈ Icc 0 δ, 0 < other h) → other 0 = 1 →
        (∀ h ∈ Icc 0 δ, HasDerivWithinAt (fun s => Real.log (other s))
          ((derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h +
            r (t,t+h)*((1-ε)*derivWithin (fun s : ℝ => φ (t,t+s)) (Icc 0 δ) h)^2) /
              derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h) (Icc 0 δ) h) →
        EqOn other C (Icc 0 δ)) ∧
      (∀ j ≤ 5,
        iteratedDerivWithin j (fun h : ℝ => (1-ε)*φ (t,t+h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => Φ (t,t+h)) (Icc 0 δ) 0) ∧
      (∀ j ≤ 4,
        iteratedDerivWithin j (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0) ∧
      (∀ j ≤ 3,
        iteratedDerivWithin j (fun h => Real.log (C h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => Real.log (O (t,t+h))) (Icc 0 δ) 0) ∧
      (∀ j ≤ 3,
        iteratedDerivWithin j (fun h => Real.sqrt (C h)) (Icc 0 δ) 0 =
          iteratedDerivWithin j (fun h : ℝ => Real.sqrt (O (t,t+h))) (Icc 0 δ) 0) ∧
      (iteratedDerivWithin 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 -
        iteratedDerivWithin 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0 =
          (3*|Λ|/16)*ε*(2-ε)*c^2/t^2) ∧
      (iteratedDerivWithin 5 (fun h : ℝ => r (t,t+h)) (Icc 0 δ) 0 ≠
        iteratedDerivWithin 5 (fun h : ℝ => R (t,t+h)) (Icc 0 δ) 0) := by
  obtain ⟨δp,hδp,hpos⟩ := nonCollapsingData_positiveCone htb (hs 2 (by norm_num)) hcs
  have htp : t < t+δp := by linarith [hδp.1]
  have hpSub : centreTriangle t (t+δp) ⊆ centreTriangle t b :=
    fun p hp => ⟨hp.1,hp.2.1,by linarith [hδp.2,hp.2.2]⟩
  have hsp : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle t (t+δp)) Ω r φ :=
    fun k hk => Model2.isDoubleNullSolution_mono (hs k hk) hpSub (uniqueDiffOn_centreTriangle htp)
  have hcsp := LocRi191.hasCenterData_restrict (hs 2 (by norm_num)) hcs hpSub
    (uniqueDiffOn_centreTriangle htp)
  obtain ⟨δ,hδ,O,R,Φ,href,hcref,hcompat⟩ :=
    nonCollapsingDataDefinition_cornerReference htp (by linarith [hδp.2]) hΛ hc hε hε2 hsp hcsp
  have hδδp : δ ≤ δp := by simpa using hδ.2
  have hδb : δ ≤ b-t := hδδp.trans hδp.2
  have hJ := uniqueDiffOn_Icc hδ.1
  have hm : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ) (centreTriangle t b) :=
    fun h hh => ⟨le_rfl,by linarith [hh.1],by linarith [hh.2]⟩
  have hline : ContDiffOn ℝ ∞ (fun h : ℝ => (t,t+h)) (Icc 0 δ) :=
    contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)
  obtain ⟨hr,hΩ,hφ⟩ := nonCollapsingData_smoothFields hs
  have hrC := hr.comp hline hm
  have hφC := hφ.comp hline hm
  have hdr : ∀ h ∈ Icc 0 δ,
      derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h =
        partialV (centreTriangle t b) r (t,t+h) := by
    have H := nonCollapsingData_affineTraceJets (hs 2 (by norm_num)).2.1 hJ (t,t) (0,1)
      (by simpa [MapsTo] using hm) 1 (hr.of_le (by simp))
    simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using H
  have hrv : ∀ h ∈ Icc 0 δ, 0 < derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h := by
    intro h hh
    rw [hdr h hh]
    exact hpos h ⟨hh.1,hh.2.trans hδδp⟩
  obtain ⟨C,hC,hCpos,hC0,hODE,hunique⟩ :=
    Eps290.nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior hδ.1 (by norm_num : (0:ℝ)<1) ε
      (hrC.of_le (by simp)) (hφC.of_le (by simp)) hrv
  have hRay : ∀ h ∈ Icc 0 δ,
      derivWithin (derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ)) (Icc 0 δ) h =
        derivWithin (fun s => Real.log (C s)) (Icc 0 δ) h *
          derivWithin (fun s : ℝ => r (t,t+s)) (Icc 0 δ) h -
            r (t,t+h)*(derivWithin (fun s : ℝ => (1-ε)*φ (t,t+s)) (Icc 0 δ) h)^2 := by
    intro h hh
    have H := (hODE h hh).derivWithin (hJ h hh)
    rw [derivWithin_const_mul_field]
    have H' := (eq_div_iff (hrv h hh).ne').mp H
    dsimp only [Function.comp_def] at H'
    linarith
  have hjets := hcompat (fun h => Real.log (C h))
    (hC.log (fun h hh => (hCpos h hh).ne')) (by simp [hC0]) hRay
  have hmRef : MapsTo (fun h : ℝ => (t,t+h)) (Icc 0 δ) (centreTriangle t (t+δ)) :=
    fun h hh => ⟨le_rfl,by linarith [hh.1],by linarith [hh.2]⟩
  have hORef : ContDiffOn ℝ 3 (fun h : ℝ => O (t,t+h)) (Icc 0 δ) :=
    (href 3 (by norm_num)).2.2.1.comp (hline.of_le (by simp)) hmRef
  have hOPos : ∀ h ∈ Icc 0 δ, 0 < O (t,t+h) :=
    fun h hh => (href 3 (by norm_num)).2.2.2.2.2.1 _ (hmRef hh)
  have hphysical := nonCollapsingData_physicalLapseJets hJ hJ
    (left_mem_Icc.mpr hδ.1.le) (left_mem_Icc.mpr hδ.1.le) hC hORef hCpos hOPos hjets.2.2.1
  exact ⟨δ,⟨hδ.1,hδb⟩,O,R,Φ,C,href,hcref,hC,hCpos,hC0,hODE,hunique,
    hjets.1,hjets.2.1,hjets.2.2.1,hphysical,hjets.2.2.2.1,hjets.2.2.2.2⟩

end CriticalCollapse.NonColl
