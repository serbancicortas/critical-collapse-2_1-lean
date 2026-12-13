module

public import CriticalCollapse.Proofs.P66ExtB.PhysicalPaperData
public import CriticalCollapse.Proofs.P66ExtB.SourceMixedRestriction
public import CriticalCollapse.Proofs.P66ExtB.SourceFieldAssembly
public import CriticalCollapse.Proofs.P66ExtB.JacobianFromRows
public import CriticalCollapse.Proofs.NCData.Regions

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set P51x289 B0 Elem NCData

private theorem physicalNegativeRectangle (n : ℕ) (hn : 4 ≤ n) {Λ a ε₀ : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hε₀ : 0 < ε₀)
    (haP : |a| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) :
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    ∃ θ > 0, θ ≤ ε₀ ∧ ∀ ε ∈ Ioo 0 θ, vneg ε < 0 ∧
      Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  intro vneg
  have hbase : |a| < (curveCoeffEps (b0c n) Λ 0) ^ (-(1 / (b0c n ^ 2 + 1))) := by
    simpa [curveCoeffEps,zEps,cEps,b0K,b0z] using haP
  obtain ⟨σ,hσ,hOrder⟩ := exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' hbase
  obtain ⟨θ,hθ,hCut⟩ :=
    cutoff_uniform_threshold (abs_pos.mpr ha.ne) (lt_min hε₀ hσ)
  refine ⟨θ,hθ.1,hθ.2.trans ((min_le_left _ _).trans (min_le_left _ _)),?_⟩
  intro ε hε
  obtain ⟨hεmin,_,hAbs⟩ := hCut ε hε
  have heNeg := uEps_neg hε.1
  have hae : a < uEps ε := by
    rw [abs_of_neg heNeg,abs_of_neg ha] at hAbs
    linarith
  obtain ⟨hce,hs⟩ := hOrder ε hε.1 (hεmin.2.trans_le (min_le_right _ _))
  have hve := vCurveEps_neg (b0c n) Λ ε (uEps ε) hΛ hce heNeg
  have hgt := vCurveEps_gt_u_onInterval hΛ hce ha heNeg hs (uEps ε) ⟨hae.le,le_rfl⟩
  refine ⟨b0Vchart_neg hve,?_⟩
  intro p hp
  have hp1 := hp.1.2.trans_lt heNeg
  have hl := (b0Vchart_le_iff (by omega : 1 ≤ n) hp1 hve).2 (hp.1.2.trans hgt.le)
  exact ⟨hp.1.1,hp1,hl.trans hp.2.1,hp.2.2⟩

/-- The physical background used by P66-JAC and its successors
(P66-BOOTSTRAP §§3.0–3.1 and TeX L2494, L2634), with the complete exterior
rows and matching jets on their original domains. The cutoff places the strip
with the perturbed endpoint inside the negative background. -/
theorem physicalBackground_with_paper_data (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let κ := kappaLN n (b0c n) Λ
    let q := b0c n^2
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let Sminus := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
    (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
        partialV (b0P n a V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
    IsDoubleNullSolution 3 Λ D Ω r φ ∧
    IsDoubleNullSolution 3 Λ Sminus Ω r φ ∧
    (∀ ε ∈ Ioo 0 ε₁, vneg ε < 0 ∧ Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆ Sminus) ∧
    (∀ p ∈ Sminus, 0 < partialV Sminus r p) ∧
    (∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-b0alpha n) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))) ∧
    (∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Sminus)^[j] r) (u,0))) := by
  intro κ q
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UB,VB,C_H,hUB,hVB,hCH,hBackground⟩ := physicalLimit_with_paper_data n hn Λ hΛ
  obtain ⟨UR,VR,CE,hUR,hVR,hCE,hRows⟩ :=
    sourceRows_from_landed_limit n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UP,hUP,_,hP⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  refine ⟨min UP (min UB UR),min VB VR,CE,lt_min hUP (lt_min hUB hUR),lt_min hVB hVR,hCE,?_⟩
  intro a V₀ ε₀ ha haU hV₀ hV₀E hε₀
  have haB := (haU.trans (min_le_right _ _)).trans (min_le_left UB UR)
  have haR := (haU.trans (min_le_right _ _)).trans (min_le_right UB UR)
  have haP := hP a (haU.trans (min_le_left _ _))
  obtain ⟨B,F,ΩE,rE,φE,Ωm,rm,φm,Ω,r,φ,_,_,hs,hΩ,hr,hφ,_,_,_,_,hsm,hSlopeM,eM,eE,hGlobal,hPaper,hCenter⟩ :=
    hBackground a V₀ ha haB hV₀ (hV₀E.trans (min_le_left _ _))
  let I := Ico a (0 : ℝ)
  let D := exterior a V₀
  let Dm := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let P := b0P n a V₀
  have hDP : D ⊆ P := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hMP : Dm ⊆ P := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV₀.le⟩
  have hsPos := GarfProv.solution_congr eE.1 eE.2.1 eE.2.2 hs
  have hsNeg := GarfProv.solution_congr eM.1 eM.2.1 eM.2.2 hsm
  have hSlope : ∀ p ∈ Dm, 0 < partialV Dm r p := by
    intro p hp
    rw [Calc.partialV_congr eM.2.1 hp]
    exact hSlopeM p hp
  have eJet {f : ℝ × ℝ → ℝ} {k j : ℕ} (hf : ContDiffOn ℝ k f P) (hj : j ≤ k)
      {u : ℝ} (hu : u ∈ I) :
      ((partialV D)^[j] f) (u,0) = ((partialV Dm)^[j] f) (u,0) := by
    have hp : (u,0) ∈ D := ⟨hu,le_rfl,hV₀.le⟩
    have hm : (u,0) ∈ Dm := ⟨hu.1,hu.2,(b0Vchart_neg (n := n) hu.2).le,le_rfl⟩
    exact (Ren227.iterate_partialV_subset hDP hsPos.2.1 hGlobal.2.1 hf hj hp).trans
      (Ren227.iterate_partialV_subset hMP hsNeg.2.1 hGlobal.2.1 hf hj hm).symm
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) P :=
    hGlobal.2.2.1.log (fun p hp => (hGlobal.2.2.2.2.2.1 p hp).ne')
  have hJets : ∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Dm)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Dm)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Dm)^[j] r) (u,0)) :=
    fun _ hu => ⟨rfl,rfl,rfl,fun _ hj => eJet hGlobal.2.2.2.2.1 hj hu,
      fun _ hj => eJet hlog hj hu,fun _ hj => eJet hGlobal.2.2.2.1 hj hu⟩
  have hAllRows := hRows a V₀ haR ha hV₀ (hV₀E.trans (min_le_right _ _)) B F Ω r φ hsPos
    (sourceLimit_congr eE.1 hΩ) (sourceLimit_congr eE.2.1 hr) (sourceLimit_congr eE.2.2 hφ)
  obtain ⟨θ,hθ,hθε,hDomain⟩ := physicalNegativeRectangle n hn hΛ ha hε₀
    (physicalCurveCutoff n hΛ ha haP)
  exact ⟨Ω,r,φ,θ,hθ,hθε,⟨hGlobal,hPaper,hCenter⟩,hsPos,hsNeg,hDomain,hSlope,hAllRows,hJets⟩

end CriticalCollapse.P66ExtB
