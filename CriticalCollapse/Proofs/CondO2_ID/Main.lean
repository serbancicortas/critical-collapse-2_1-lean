module

public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
import CriticalCollapse.Proofs.CondO2_ID.FirstStripAlgebra
import CriticalCollapse.Proofs.LocRi191.BackwardMixed
import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- RR-O2 §2 for both supplied solutions on each closed characteristic in the first strip.
The chart relation uses the power chart, and all trace derivatives are taken on
the closed characteristic, which can be a singleton at the matching point. -/
theorem o2Id_firstStripIdentities : Skel.O2_ID := by
  intro n hn Λ hΛ c
  have hc := (RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)).2
  have hα : alphaC c < 2 := by
    unfold alphaC
    calc
      c ^ 2 * (c ^ 2 + 1) ≤ 1 * (c ^ 2 + 1) := by
        exact mul_le_mul_of_nonneg_right hc.le (by positivity)
      _ < 2 := by linarith only [hc]
  refine ⟨(2 - alphaC c) / 40, div_pos (sub_pos.mpr hα) (by norm_num), le_rfl, ?_⟩
  intro _ _
  obtain ⟨Ug, hUg, hgeom⟩ := o2Id_firstStripCharacteristic hn hΛ
  obtain ⟨Ua, hUa, C, hC, halgebra⟩ := o2Id_firstStripAlgebra hn hΛ
  obtain ⟨Uq, hUq, hquotient⟩ := o2Id_firstStripQuotient hn hΛ
  let U := min Ug (min Ua Uq)
  refine ⟨U, lt_min hUg (lt_min hUa hUq), 1 / 2, by norm_num, C, hC, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBar _ ε hε
    ce m S DB vc uc kε kb K Ω r φ D Ωε rε φε hD hSol S' hpast _ hPos p hp
  have huCut {W : ℝ} (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨(neg_le_neg hW).trans huIn.1, huIn.2⟩
  have huG := huCut (min_le_left Ug (min Ua Uq))
  have huA := huCut ((min_le_right Ug (min Ua Uq)).trans (min_le_left Ua Uq))
  have huQ := huCut ((min_le_right Ug (min Ua Uq)).trans (min_le_right Ua Uq))
  have hε' : ε ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨hε.1, hε.2.le.trans (min_le_left _ _)⟩
  obtain ⟨hce, _, hu, hv, _, hstart, hchar⟩ := hgeom uIn huG ε hε' hpast p hp
  obtain ⟨hL, hchart, hkb, hAε, hAb, hBε, hBb, hK⟩ :=
    halgebra uIn huA ε hε' hpast p hp (hPos p hp).1 (hPos p hp).2
  have hratio := hquotient uIn huQ V₀ hV₀ Ωb rb φb hBar ε hε'
    D Ωε rε φε hD hSol S' hpast hPos p hp
  refine ⟨hL, hchart, hkb, hAε, hAb, hBε, hBb, hK, hratio, ?_⟩
  have hBg : IsDoubleNullSolution 2 Λ DB Ω r φ :=
    LocRi191.gtContU_solution_two
      (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hBar).1
  have hab : p.1 ∈ Icc p.1 (uc p.2) := ⟨le_rfl, (o2Mj_curveOrder hce hΛ hu hv).mp hstart⟩
  intro D' O R Φ d hd
  have hData : IsDoubleNullSolution 2 Λ D' O R Φ ∧
      characteristicRegion ce Λ p.1 p.2 ⊆ D' ∧
      ∀ z ∈ characteristicRegion ce Λ p.1 p.2, 0 < partialV D' R z := by
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨hSol, fun z hz => hD (hpast.1 (hchar hz).1), fun z hz => (hPos z (hchar hz).1).1⟩
    · exact ⟨hBg, fun _ hz => (hchar hz).2, fun z hz => (hPos z (hchar hz).1).2⟩
  obtain ⟨hSol', hSub, hR⟩ := hData
  obtain ⟨hterminal, hflow, hinverse, hlog, hlogRadius⟩ :=
    o2Id_characteristicRepresentation (d := d) hSol' hce hΛ hu hv hstart hSub hR
  exact ⟨hterminal, o2Id_traceRiccati (d := d) hSol' hce hΛ hu hv hstart hSub hR p.1 hab,
    hflow, hinverse, hlog, hlogRadius⟩

set_option linter.unusedVariables false in
/-- The fixed conditional interface for the closed-characteristic O2-ID identities.
The solution and positivity hypotheses of `Skel.O2_ID` suffice, so this proof is
independent of the first-strip seam jump and of the RR-F1-FA cutoff. -/
theorem O2_ID_of_skel
    (h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :
      Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps) :
    Skel.O2_ID :=
  o2Id_firstStripIdentities

end CriticalCollapse.Cond
