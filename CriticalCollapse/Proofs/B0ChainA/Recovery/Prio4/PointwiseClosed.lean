module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RadiusThird
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceC0Contracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThirdClosed
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.FourthClosed
public import CriticalCollapse.Proofs.RiiOwnerC.RegularityNodes

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseThirdBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set Filter Topology

section LapseInput
variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A)
include hn hΛ hA

/-- Graph node P:main-proposition-region-ii#extension-to-C0-minus,
quantitative interior component (L.1684--1817): all displayed estimates
on one actual source chart, with every supplier instantiated internally
and one uniform coefficient. Standing A remains universal. -/
theorem pointwiseII :
      ∃ UE > 0, ∃ CE > 0, ∀ c : ℝ,
        c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) → ∀ uIn ∈ Ico (-UE) 0,
        ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ →
        HasCenterData D (phiCenterLog c) Ω r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let Ω2V : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let rV : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let φV : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let RV := regionIIV n c Λ uIn
      let P := RV
      let N : ℝ := n
      let α := alphaC c
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      (∀ p ∈ RV,
        -- `C0 estimates II`
        CE⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ CE * |p.1| ∧
        CE⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ CE * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        CE⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ CE * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        CE⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ CE * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ CE * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ CE * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          CE * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ CE * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CE * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ CE * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          CE * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ CE * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ CE * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Prio3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := Prio2.duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Uu,hUu,Cu,hCu,Hu⟩ := Prio2.lapseU_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Prio2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Prio2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Prio2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Prio2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := Prio2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨Ur3,hUr3,Cr3,hCr3,Hr3⟩ := Prio2.mainPropositionRegionII_rThirdDerivatives n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Prio3.dV3Phi n hn Λ hΛ A hA
  obtain ⟨U4,hU4,C4,hC4,H4⟩ := dV4R n hn Λ hΛ A hA
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := lapseThird_bounds_and_extension n hn Λ hΛ A hA
  let C := 1+C0+Cd+Cu+Cv+Cr+C1+C2+Cl+Cr3+C3+C4+CL
  have hC : 0 < C := by dsimp [C]; positivity
  have k0 : C0 ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have kd : Cd ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have ku : Cu ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have kv : Cv ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have kr : Cr ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have k1 : C1 ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have k2 : C2 ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have kl : Cl ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have kr3 : Cr3 ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have k3 : C3 ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have k4 : C4 ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have kL : CL ≤ C := by dsimp [C]; linarith only [hC0,hCd,hCu,hCv,hCr,hC1,hC2,hCl,hCr3,hC3,hC4,hCL]
  have ki0 : C⁻¹ ≤ C0⁻¹ := inv_anti₀ hC0 k0
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Ud,Uu,Uv,Ur,U1,U2,Ul,Ur3,U3,U4,UL] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve
  let P := regionIIV n c Λ uIn
  let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
  let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
  let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have huu : uIn ∈ Ico (-Uu) 0 := ⟨by linarith [huIn.1,HU Uu (by simp)],huIn.2⟩
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have hul : uIn ∈ Ico (-Ul) 0 := ⟨by linarith [huIn.1,HU Ul (by simp)],huIn.2⟩
  have hur3 : uIn ∈ Ico (-Ur3) 0 := ⟨by linarith [huIn.1,HU Ur3 (by simp)],huIn.2⟩
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have hu4 : uIn ∈ Ico (-U4) 0 := ⟨by linarith [huIn.1,HU U4 (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have H0S := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have HdS := Hd c hc uIn hud Ω r φ hSol hData hCurve
  have HuS := Hu c hc uIn huu Ω r φ hSol hData hCurve
  have HvS := Hv c hc uIn huv Ω r φ hSol hData hCurve
  have HrS := Hr c hc uIn hur Ω r φ hSol hData hCurve
  have H1S := H1 c hc uIn hu1 Ω r φ hSol hData hCurve
  have H2S := H2 c hc uIn hu2 Ω r φ hSol hData hCurve
  have HlS := Hl c hc uIn hul Ω r φ hSol hData hCurve
  have Hr3S := Hr3 c hc uIn hur3 Ω r φ hSol hData hCurve
  have H3S := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have H4S := H4 c hc uIn hu4 Ω r φ hSol hData hCurve
  have HLS := HL c hc uIn huL Ω r φ hSol hData hCurve
  dsimp only
  intro p hp
  have liftBound {x w B : ℝ} (hBC : B ≤ C) (hw : 0 ≤ w) (h : x ≤ B*w) : x ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right hBC hw)
  have lowerBound {x w : ℝ} (hw : 0 ≤ w) (h : C0⁻¹*w ≤ x) : C⁻¹*w ≤ x :=
    (mul_le_mul_of_nonneg_right ki0 hw).trans h
  have HC := H0S.1.2.1 p hp
  have HD := HdS.2.1 p hp
  have HF := H1S.2.1 p hp
  have HU := HuS.2.1 p hp
  have HV := HvS.2.1 p hp
  have HR := HrS.2.1 p hp
  have HS := H2S.2.1 p hp
  have HL2 := HlS.2.1 p hp
  have HR3 := Hr3S.2.1 p hp
  have HP3 := (H3S.1 p hp).2
  have HL3 := HLS.2 p hp
  have HR4 := H4S.2.1 p hp
  simp only [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_ofNat,
    Nat.cast_one,neg_div] at HC HD HF HU HV HR HS HL2 HR3 HP3 HL3 HR4 ⊢
  refine ⟨lowerBound (by positivity) HC.1.1,liftBound k0 (by positivity) HC.1.2,
    lowerBound (by positivity) HC.2.1.1,liftBound k0 (by positivity) HC.2.1.2,
    lowerBound (by positivity) HC.2.2.1.1,liftBound k0 (by positivity) HC.2.2.1.2,
    lowerBound (by positivity) HC.2.2.2.1.1,liftBound k0 (by positivity) HC.2.2.2.1.2,
    liftBound kd (by positivity) HD,liftBound k1 (by positivity) HF.2.1,
    liftBound k1 (by positivity) HF.2.2,liftBound ku (by positivity) HU.2,
    liftBound kv (by positivity) HV.2,liftBound kr (by positivity) HR.1,
    liftBound kr (by positivity) HR.2,liftBound k2 (by positivity) HS.2.2.1,
    liftBound k2 (by positivity) HS.2.2.2,liftBound kl (by positivity) HL2.1,
    liftBound kl (by positivity) HL2.2.2,liftBound kr3 (by positivity) HR3.1,
    liftBound kr3 (by positivity) HR3.2.1,liftBound kr3 (by positivity) HR3.2.2,
    liftBound k3 (by positivity) HP3,liftBound kL (by positivity) HL3,
    liftBound k4 (by positivity) HR4⟩

end LapseInput
end CriticalCollapse.B0ChainARecovery.Prio4
