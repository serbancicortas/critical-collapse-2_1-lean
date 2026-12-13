module

public import CriticalCollapse.Proofs.Remainder.Init
public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Elem

/-- Graph node H4-AREA, initial matching-curve bound (H4-CHECK L110–114,
REGION-I-FOURTH L58–60,296–306). Apply the full landed R1F-INIT estimate
to the restriction of the same smooth paper-chart background used in
Region II. The single coefficient covers the whole matching curve. -/
theorem h4Area_r1fInit_on_paper_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0,
      let c := b0c n
      let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
      let UF := R1fu287.r1fU_UF Λ hΛ c hc.1 hc.2
      ∀ uIn ∈ Ico (-UF) 0,
        let R := CriticalCollapse.regionI c Λ uIn
        ∀ Ω r φ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ (B0.b0D uIn) Ω r φ →
          HasCenterData (B0.b0D uIn) (phiCenterLog c) Ω r φ →
          ∀ u ∈ Ico uIn 0,
            (∀ k ≤ 3,
              |((partialV R)^[k] (fun q => Real.sqrt (r q)*partialV R φ q))
                (u,vCurve c Λ u)| ≤ C*|vCurve c Λ u|^(-(1/2:ℝ)-(k:ℝ))) ∧
            let t := vCurve c Λ u
            let I := Icc (B0.b0Vchart n ((u+t)/2)) (B0.b0Vchart n t)
            |iteratedDerivWithin 3
              (fun V => Real.sqrt (r (u,-(V^(2*n))))*
                derivWithin (fun W => φ (u,-(W^(2*n)))) I V) I (B0.b0Vchart n t)| ≤
                  C*|B0.b0Vchart n t|^((n:ℝ)-4) := by
  obtain ⟨C,hC,H⟩ := Remainder.r1fInit n hn Λ hΛ
  refine ⟨C,hC,?_⟩
  intro c hc UF uIn huIn R Ω r φ hsol hcenter
  have hcut := R1fu287.r1fU_mem_prop31Thresholds hΛ hc.1 hc.2 huIn
  have hR := R1fu287.regionI_uniqueDiffOn hΛ hc.1 hc.2 huIn.2 hcut.2.2.2.1
  have hcne : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hRD : R ⊆ B0.b0D uIn := fun p hp =>
    ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  exact H c hc.1 hc.2 (b0c_sq_eq n hn) uIn huIn Ω r φ
    (Model2.isDoubleNullSolution_mono hsol hRD hR)
    (R1fu287.hasCenterData_mono hsol hcenter hRD hR)

end CriticalCollapse.C3Fwd
