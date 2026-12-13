module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.PhysicalFamily
public import CriticalCollapse.Proofs.BnChainE.TopData
import CriticalCollapse.Proofs.CondCOV_NEGFAM.TerminalLapse
import CriticalCollapse.Proofs.BnChainA.CoordinateInverse
import CriticalCollapse.Proofs.BnChainA.LapseRescaling
import CriticalCollapse.Proofs.Gt14p2.CentreJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainB BnChainA BnChainE DoubleNull Elem FrontierBP Geom LocRi191

set_option autoImplicit false

/-- The positive outgoing slope of the standing background in its original chart,
including at points of its lower incoming boundary. -/
theorem COV_ROOT_background_slope {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI u V₀ : ℝ}
    (hΛ : Λ < 0) (hV : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (bg : IsB0Background n Λ κ CE CI u V₀ Ω r φ) :
    ∀ p ∈ b0P n u V₀, 0 < partialV (b0P n u V₀) r p := by
  rintro ⟨s,v⟩ hp
  have hs : s ∈ Ico u 0 := ⟨hp.1,hp.2.1⟩
  have hv : v ∈ Icc (b0VGamma n s) V₀ := hp.2.2
  have g := b0GaugeFf_fromSolution_of_inputs hn hΛ hs.2
    (CovRootA.covRestrictDerived_sol_of_inputs hn hs hV bg.1)
    (B0Univ.b0Extpos_restrict hV bg.1 bg.2.2.1 hs) hV
  have sub : b0P n s V₀ ⊆ b0P n u V₀ := fun _ h => ⟨hs.1.trans h.1,h.2⟩
  rw [← Model2.partialV_subset sub (CovRootA.uniqueDiffOn_b0P hn hV)
    (show (s,v) ∈ b0P n s V₀ from ⟨le_rfl,hs.2,hv⟩)
    (bg.1.1.2.2.2.1.differentiableOn (by norm_num) _ hp)]
  linarith only [(g.2.1 v hv).1,(g.2.1 v hv).2]

/-- The native maximal member supplies the prescribed top and centre traces
on the closed polygon used by the BN-19 stability route. -/
theorem COV_ROOT_retained_stability_member {n : ℕ} (hn : 4 ≤ n)
    {Λ κ CE CI u V₀ S ε : ℝ} (hΛ : Λ < 0) (hV : 0 < V₀) (he : 0 < ε)
    {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ} {K : ℝ → ℝ}
    (bg : IsB0Background n Λ κ CE CI u V₀ Ωb rb φb)
    (member : RetainedCone n Λ u V₀ S ε Ωb rb φb K Ω r φ) :
    let t := uEps ε
    let W := invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) S
    let I := Icc (b0VGamma n t) W
    let D := kM u t (K W)
    u < t ∧ W ∈ Icc 0 V₀ ∧ t < K W ∧
    IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t (K W)) ∧ IsDoubleNullSolution 3 Λ D Ω r φ ∧
    (∀ V ∈ I, let z := bndTopData (b0P n u V₀) Ωb rb φb ε V
      r (t,K V) = z.1 ∧ Ω (t,K V)*derivWithin K I V = Real.exp z.2.1 ∧ φ (t,K V) = z.2.2) ∧
    (∀ p ∈ D ∩ centerLine, r p = 0 ∧ Ω p = 1 ∧ partialV D r p = 1/2 ∧
      hawkingMass Λ D Ω r p = 0 ∧ φ p = (1-ε)*phiCenterLog (b0c n) p.1) := by
  intro t W I D
  obtain ⟨⟨_,htK,hKX,sol,_,_⟩,hut,ht,hW,chart,_,J,XL,hJ,dev,_,hFull,hΩ,hr,hφ,top,scale⟩ := member
  let l := b0VGamma n t
  let P := b0P n u V₀
  let L := Icc l V₀
  have hl : l < 0 := b0Vchart_neg ht
  have hw : l < W := hl.trans hW.1
  have sub : I ⊆ L := Icc_subset_Icc_right hW.2.le
  have hEnd : K W ≤ K V₀ := (chart.mapsTo ⟨hw.le,hW.2.le⟩).2
  have hX : t < K W := htK.trans hKX
  have hImage : K l = t := by
    have hleft : l ∈ L := ⟨le_rfl,(hl.trans hV).le⟩
    have htL : t ∈ Icc t (K V₀) := ⟨le_rfl,hX.le.trans hEnd⟩
    have inv := chart.mapsTo_inv htL
    have h := chart.strictMonoOn.monotoneOn hleft inv inv.1
    rw [chart.rightInvOn htL] at h
    exact le_antisymm h (chart.mapsTo hleft).1
  have deriv (v : ℝ) (hv : v ∈ I) : derivWithin K I v = J v :=
    (hJ v).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw v hv)
  have smallChart := (bnc01_compact_diffeomorphism hw (chart.contDiffOn.mono sub)
    (fun v hv => (deriv v hv).symm ▸ (hJ v).2)).1
  rw [hImage] at smallChart
  refine ⟨hut,⟨hW.1.le,hW.2.le⟩,hX,smallChart,sol,?_,?_⟩
  · have line (v : ℝ) (hv : v ∈ I) : (t,v) ∈ P := ⟨hut.le,ht,sub hv⟩
    have slope (v : ℝ) (hv : v ∈ I) := COV_ROOT_background_slope hn hΛ hV bg (t,v) (line v hv)
    have zero : (0:ℝ) ∈ I := ⟨hl.le,hW.1.le⟩
    let power := fun v => (2:ℝ)^(ε*(2-ε)) *
      (Gt36.bondiGamma P Ωb rb (t,v))^((1-ε)^2) * partialV P rb (t,v)
    have lapsePos (v : ℝ) (hv : v ∈ I) := bg.1.1.2.2.2.2.2.1 _ (line v hv)
    have logPower (v : ℝ) (hv : v ∈ I) :
        Real.log (power v / partialV P rb (t,v)) =
          (1-ε)^2*Real.log (Ωb (t,v)/partialV P rb (t,v)) + ε*(2-ε)*Real.log 2 := by
      unfold power Gt36.bondiGamma
      rw [mul_div_cancel_right₀ _ (slope v hv).ne', Real.log_mul
        (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne'
        (Real.rpow_pos_of_pos (div_pos (lapsePos v hv) (slope v hv)) _).ne',
        Real.log_rpow (by norm_num : (0:ℝ)<2),Real.log_rpow (div_pos (lapsePos v hv) (slope v hv)),add_comm]
    have powerPos (v : ℝ) (hv : v ∈ I) : 0 < power v :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (div_pos (lapsePos v hv) (slope v hv)) _)) (slope v hv)
    have extSub : regionExt u V₀ ⊆ P := fun p hp =>
      ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
    have atZero : (t,0) ∈ regionExt u V₀ := ⟨hut.le,ht,le_rfl,hV.le⟩
    have slopeEq := Model2.partialV_subset extSub (CovRootA.uniqueDiffOn_regionExt hV) atZero
      (bg.1.1.2.2.2.1.differentiableOn (by norm_num) _ (extSub atZero))
    have ratio := bn02_actual_lapse_rescaling (n := n) he (lapsePos 0 zero) (powerPos 0 zero)
      (slopeEq.symm ▸ slope 0 zero) (slopeEq.symm ▸ logPower 0 zero)
    have anchor := scale 0 ⟨le_rfl,hV.le⟩
    have nz : bnTildeJacobian n u V₀ Ωb rb ε 0 ≠ 0 := by
      intro h
      rw [h,div_zero] at ratio
      exact (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _) (lapsePos 0 zero)).ne' ratio.symm
    have topLapse := COV_NEGFAM_terminal_lapse_from_seam hw zero bg.1.1 sol line
      (fun v hv => show (t,v) ∈ D from ⟨hut.le,le_rfl,hv⟩) smallChart (fun v _ => hJ v)
      slope (fun v hv => (top v (sub hv)).1) (fun v hv => (top v (sub hv)).2)
      ((div_left_inj' nz).mp (anchor.trans ratio.symm))
    intro v hv
    refine ⟨(top v (sub hv)).1,?_,(top v (sub hv)).2⟩
    rw [deriv v hv,topLapse v hv]
    change power v = Real.exp _
    apply Real.log_injOn_pos (powerPos v hv) (Real.exp_pos _)
    rw [Real.log_exp]
    have eqn := logPower v hv
    rw [Real.log_div (powerPos v hv).ne' (slope v hv).ne',
      Real.log_div (lapsePos v hv).ne' (slope v hv).ne'] at eqn
    change Real.log (power v) = ε*(2-ε)*Real.log 2 +
      (1-ε)^2*(Real.log (Ωb (t,v))-Real.log (partialV P rb (t,v))) + Real.log (partialV P rb (t,v))
    linarith only [eqn]
  · have subD : D ⊆ dev.domain := by
      rw [hFull]
      exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hEnd⟩
    have ud := gtContU_uniqueDiff_kM hut hX
    have center (p : ℝ × ℝ) (hp : p ∈ D ∩ centerLine) := dev.centre p ⟨subD hp.1,hp.2⟩
    rintro ⟨s,v⟩ ⟨hp,hc⟩
    change s = v at hc
    subst v
    obtain ⟨rz,hv,om,sc⟩ := center (s,s) ⟨hp,rfl⟩
    have hv' := (Model2.partialV_subset subD ud hp
      (dev.solution.2.2.2.1.differentiableOn (by norm_num) _ (subD hp))).trans hv
    rw [hr] at rz hv'
    rw [hΩ] at om
    rw [hφ] at sc
    refine ⟨rz,om,hv',?_,by simpa [phiCenterLog,mul_assoc,neg_mul] using sc⟩
    have diag : {y : ℝ | (y,y) ∈ D} = Icc u t := by
      ext y
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,le_rfl,h.2.trans hX.le⟩⟩
    have sum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      (sol.2.2.2.1.differentiableOn (by norm_num) _ hp)
      (fun y hy => hr ▸ (center (y,y) ⟨hy,rfl⟩).1)
      (diag ▸ uniqueDiffOn_Icc hut s ⟨hp.1,hp.2.1⟩) (ud _ hp) hp
    exact GT14p.gt14p_hawkingMass_zero_at_centre rz om (by linarith only [sum,hv']) hv'

end CriticalCollapse.Cond
