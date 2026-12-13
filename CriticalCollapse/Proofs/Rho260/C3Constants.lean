module

public import CriticalCollapse.Proofs.Rho260.CoreNonneg
public import CriticalCollapse.Proofs.Rho260.Ext3Data
public import CriticalCollapse.Proofs.C3xCont212.Quant3
public import CriticalCollapse.Proofs.C3Ab3Full.Abel
public import CriticalCollapse.Proofs.Pers251.EtaBar

@[expose] public section
namespace CriticalCollapse.Rho260
open Set Filter Topology YClass Rho254 Core239 ReadyD179 C3xCont212 Gt18L2

/-- The constant term c_2 of T_3^* at lower sizes K,K,,426–427;. -/
noncomputable def rhoC3T0 (Λ α K : ℝ) : ℝ := tThreeStar Λ α K K 0 0

/-- The coefficient c_3 when both top sizes are bounded by the trace norm,
,426. -/
noncomputable def rhoC3T1 (α K : ℝ) : ℝ := 2*(1+74*K)*(1+cA α)

/-- The constant term c_0 of C_SN,,426. -/
noncomputable def rhoC3S0 (Λ α K : ℝ) : ℝ := cSN3 Λ α K K 0 0

/-- The coefficient c_1 of C_SN,,426. -/
noncomputable def rhoC3S1 (Λ α K : ℝ) : ℝ :=
  (112*bigL2 Λ K+2592*smallL3 Λ α K K^2)*rhoC3T1 α K

/-- The source absorption threshold delta_Y: the largest d≤1 with
 d^(1-beta) C_AB3(c_0'+c_1')≤1/2, using the extended second-order datum bound c_E M. -/
noncomputable def rhoC3DeltaY (Λ α M : ℝ) : ℝ :=
  let K := Inv216.ballRadius α (cE*M)
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧
    d^(1-(α-1/2))*c3Ab3CA α *
      (rhoC3T0 Λ α K*(cE*M)+2*rhoC3S0 Λ α K+
       rhoC3T1 α K*(cE*M)+2*rhoC3S1 Λ α K) ≤ 1/2}

/-- The rho-free k=3 threshold delta_3^0,. -/
noncomputable def rhoC3Delta0 (Λ α M : ℝ) : ℝ :=
  min (deltaStar Λ α (cE*M))
    (min (delta3X Λ α (Inv216.ballRadius α (cE*M)) (Inv216.ballRadius α (cE*M)))
      (rhoC3DeltaY Λ α M))

/-- The capped k=3 solve interval delta^3,. -/
noncomputable def rhoC3Delta (Λ α M ρ : ℝ) : ℝ :=
  min (rhoC3Delta0 Λ α M) (64/17*rhoHat ρ)

/-- The rho-free model reach v_3^0,. -/
noncomputable def rhoC3V0 (Λ α M : ℝ) : ℝ := 15/16*rhoC3Delta0 Λ α M

/-- The final restricted k=3 model triangle width,. -/
noncomputable def rhoC3VStar (Λ α M ρ : ℝ) : ℝ := min (rhoC3V0 Λ α M) (2*ρ)

/-- Graph node C3-CT-MAIN#rho-extension: delta_Y
is positive, and bounded by one, independently of M_3 and rho_*. -/
theorem rhoC3DeltaY_pos {Λ α M : ℝ} (hα : 1/2 < α ∧ α < 1) :
    0 < rhoC3DeltaY Λ α M ∧ rhoC3DeltaY Λ α M ≤ 1 := by
  let K := Inv216.ballRadius α (cE*M)
  let C := c3Ab3CA α*(rhoC3T0 Λ α K*(cE*M)+2*rhoC3S0 Λ α K+
    rhoC3T1 α K*(cE*M)+2*rhoC3S1 Λ α K)
  have hp : 0 < 1-(α-1/2) := by linarith [hα.2]
  have hc : Continuous (fun d : ℝ => d^(1-(α-1/2))*C) :=
    (Real.continuous_rpow_const hp.le).mul_const C
  have hz : (0:ℝ)^(1-(α-1/2))*C = 0 := by rw [Real.zero_rpow hp.ne',zero_mul]
  have ht : ∀ᶠ d in 𝓝 (0:ℝ), d^(1-(α-1/2))*C < 1/2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [hz]; norm_num))
  obtain ⟨e,he,hev⟩ := Metric.eventually_nhds_iff.mp ht
  let d := min (e/2) (1/2:ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hde : dist d 0 < e := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hm : d ∈ {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ d^(1-(α-1/2))*C ≤ 1/2} :=
    ⟨hd.le,(min_le_right _ _).trans (by norm_num),(hev hde).le⟩
  have hbd : BddAbove {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ d^(1-(α-1/2))*C ≤ 1/2} :=
    ⟨1,fun _ h => h.2.1⟩
  have hD : rhoC3DeltaY Λ α M = sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ d^(1-(α-1/2))*C ≤ 1/2} := by
    unfold rhoC3DeltaY
    dsimp only [C,K]
    simp only [mul_assoc]
  rw [hD]
  refine ⟨hd.trans_le (le_csSup hbd hm),?_⟩
  apply csSup_le ⟨d,hm⟩
  intro x hx
  exact hx.2.1

/-- Graph node C3-CT-MAIN#rho-extension (339–348):
all k=3 widths are positive and the free reach is at most 15/16. -/
theorem rhoC3_constants_pos {Λ α M ρ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hM : 0 ≤ M) (hρ : 0 < ρ) :
    0 < rhoC3Delta0 Λ α M ∧ rhoC3Delta0 Λ α M ≤ 1 ∧
    0 < rhoC3Delta Λ α M ρ ∧ 0 < rhoC3V0 Λ α M ∧ rhoC3V0 Λ α M ≤ 15/16 ∧
    0 < rhoC3VStar Λ α M ρ := by
  have hME : 0 ≤ cE*M := mul_nonneg (by norm_num [cE]) hM
  have hK := Inv216.ballRadius_ge_one hα.1 hME
  have hδ := deltaStar_nonnegData_pos (Λ := Λ) hα hME
  have h3 := Znorm186.delta3X_pos (Λ := Λ) hα.2 hK (zero_le_one.trans hK)
  have hY := (rhoC3DeltaY_pos (Λ := Λ) (M := M) hα).1
  have h0 : 0 < rhoC3Delta0 Λ α M := lt_min hδ (lt_min h3 hY)
  have h01 : rhoC3Delta0 Λ α M ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hh : 0 < rhoHat ρ := lt_min hρ (by norm_num)
  have hv : 0 < rhoC3V0 Λ α M := by unfold rhoC3V0; positivity
  exact ⟨h0,h01,lt_min h0 (by positivity),hv,
    by unfold rhoC3V0; linarith,lt_min hv (by positivity)⟩

/-- Graph node C3-CT-MAIN#rho-extension: the cap
still covers min(v_3^0,2rho_*), rather than merely a smaller multiple of rho_*. -/
theorem rhoC3_reach {Λ α M ρ H : ℝ} (hρ : 0 < ρ)
    (hv1 : rhoC3V0 Λ α M ≤ 1)
    (hH : 15/16*rhoC3Delta Λ α M ρ ≤ H) :
    rhoC3VStar Λ α M ρ ≤ H := by
  have hmin : rhoC3VStar Λ α M ρ ≤ 2*rhoHat ρ := by
    unfold rhoC3VStar rhoHat
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by linarith))
  have hcap : rhoC3VStar Λ α M ρ ≤ 15/16*(64/17*rhoHat ρ) := by
    have hh : 0 < rhoHat ρ := lt_min hρ (by norm_num)
    linarith
  have h : rhoC3VStar Λ α M ρ ≤ 15/16*rhoC3Delta Λ α M ρ := by
    unfold rhoC3Delta
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 15/16)]
    exact le_min (min_le_left _ _) hcap
  exact h.trans hH

end CriticalCollapse.Rho260
