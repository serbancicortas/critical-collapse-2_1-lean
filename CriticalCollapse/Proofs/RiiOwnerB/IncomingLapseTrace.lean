module

public import CriticalCollapse.Proofs.Ria279.LapseRadius
public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.RiiOwnerB.GlobalBootstrapData

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1765): the full landed RI first-derivative theorem and frozen
Garfinkle derivative estimate imply the actual incoming logarithmic lapse
trace bound. No lapse trace estimate is assumed. -/
theorem incoming_lapse_trace_bound {n : ℕ} (hn : 4 ≤ n) (c Λ : ℝ)
    (hc : c ^ 2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionI c Λ uIn,
        |partialU (regionI c Λ uIn) (fun q => Real.log (Ω q)) p| ≤ C*|p.1|^(-1:ℝ) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  obtain ⟨C,hC,UI,hUI,HI⟩ := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hcB.1 hcB.2.1
  refine ⟨min 1 UI,lt_min one_pos hUI,C+1,by positivity,?_⟩
  intro uIn huIn Ω r φ hSol hData p hp
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,min_le_right (1:ℝ) UI],huIn.2⟩
  have hu1 : -1 ≤ uIn := by linarith [huIn.1,min_le_left (1:ℝ) UI]
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.2.1]; linarith [hp.1]
  have hD0 : regionI c Λ uIn ⊆ GarfExact.D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have hj := GarfExact.garfExact_log_jet c (hD0 hp)
  have hjDiff : DifferentiableWithinAt ℝ (GarfExact.logLapse c) (regionI c Λ uIn) p :=
    hj.differentiableAt.differentiableWithinAt
  have hLog : DifferentiableWithinAt ℝ (fun q => Real.log (Ω q)) (regionI c Λ uIn) p :=
    ((hSol.2.2.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt.log
      (hSol.2.2.2.2.2.1 p hp).ne').differentiableWithinAt
  have heq : EqOn (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q))
      (fun q => Real.log (Ω q)-GarfExact.logLapse c q) (regionI c Λ uIn) := by
    intro q hq
    dsimp only
    rw [GarfProv.lapse_eq c (hD0 hq)]
    simp only [GarfExact.lapse,Real.log_exp]
  have H := (HI uIn huI Ω r φ hSol hData p hp).2.1
  rw [partialU_congr heq hp,partialU_sub (hSol.2.1 p hp) hLog hjDiff] at H
  have hGarEq : (fun q => Real.log (GarfExact.lapse c q)) = GarfExact.logLapse c := by
    funext q
    simp only [GarfExact.lapse,Real.log_exp]
  have HG := GarfEight.garfEight_lapseU c (hD0 hp)
  rw [hGarEq,(hj.partials (hD0 hp)).1] at HG
  have hjetU : partialU (regionI c Λ uIn) (GarfExact.logLapse c) p = GarfExact.logU c p := by
    simpa using partialU_eq_of_hasFDerivWithinAt hj.hasFDerivWithinAt (hSol.2.1 p hp)
  have HG' : |partialU (regionI c Λ uIn) (GarfExact.logLapse c) p| ≤ |p.1|^(-1:ℝ) := by
    rw [hjetU]
    exact HG.trans ((mul_le_mul_of_nonneg_right hcB.2.1.le (by positivity)).trans_eq (one_mul _))
  have hδ := (Ria279.improveA1_exponent hcB.1 hcB.2.1).2.1
  have hpw := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hδ] :
    (-1:ℝ) ≤ 1+alphaC c/(2*c^2)-alphaC c)
  have H' := H.trans (mul_le_mul_of_nonneg_left hpw hC.le)
  have ht := abs_add_le
    (partialU (regionI c Λ uIn) (fun q => Real.log (Ω q)) p-
      partialU (regionI c Λ uIn) (GarfExact.logLapse c) p)
    (partialU (regionI c Λ uIn) (GarfExact.logLapse c) p)
  simp only [sub_add_cancel] at ht
  exact ht.trans ((add_le_add H' HG').trans_eq (by ring))

end CriticalCollapse.RiiOwnerB
