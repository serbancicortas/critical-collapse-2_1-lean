module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedCurveRows
public import CriticalCollapse.Proofs.Prio12.FirstStripSweepPhysicalCurve

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 B0x287 Elem NCData Rrx294

/-- RR-64-B1, RR64B-CLOSE §3.1. The prescribed cone's standing
background data give the simultaneous matching rows for the
normalized mixed sweep, including the positive outgoing slope.
The width constants are chosen before the cone and perturbation. -/
theorem rr64b1_prescribedSweepRows {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let d := cEps (b0c n) eps
      let β := 2-alphaC d
      let I := regionIEps uIn t (b0c n) Λ eps
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        UniqueDiffOn ℝ I → I ⊆ D → IsDoubleNullSolution 3 Λ D Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        ∀ u ∈ Icc uIn t,
          let z := (u,vCurve d Λ u)
          let ν := partialV D r z
          let γ := Model2.renormLapse D Ω r z
          let Θ := Model2.renormDvPhi D r φ z
          z ∈ I ∧ 1/4 ≤ ν ∧ |r z-(z.2-u)/2| ≤ C*|u|^3 ∧
          |partialU D r z+1/2| ≤ C*|u|^2 ∧ |ν-1/2| ≤ C*|u|^β ∧
          abs (Θ^2*ν-d^2/|z.2|) ≤ C*(|u|^β*|z.2|^(-1:ℝ)) ∧
          |Real.log (γ/(4*|Λ|⁻¹*|u|^(-alphaC d)))| ≤ C*|u|^β := by
  obtain ⟨UR,hUR,eR,heR,CR,hCR,HR⟩ := rr64A_prescribedPhysicalCurveRows hn hΛ
  let M := CR+Real.sqrt (max 1 (|Λ|^2))
  let C := max CR (max CR (8*M*(1+M)^2+M*(2+M)))
  have hC : 0 < C := hCR.trans_le (le_max_left _ _)
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨UP,hUP,eP,heP,HP⟩ :=
    Prio12.rr64b1_sweepCurveOfPhysicalRows hnR hc' hΛ hCR (A := C) le_rfl
  refine ⟨min UR UP,lt_min hUR hUP,min eR eP,lt_min heR heP,C,hC,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t d β I D Ω r φ hI hID hS hCI hTrace
  have huR : uIn ∈ Ico (-UR) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heR' : eps ∈ Ioo (0:ℝ) (min eR (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heP' : eps ∈ Ioo (0:ℝ) eP :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hRows := HR uIn huR V0 hV0 Ωb rb φb hSb hCb eps heR' Ω r φ
    (Model2.isDoubleNullSolution_mono hS hID hI) hCI hTrace
  have hS₂ : IsDoubleNullSolution 2 Λ D Ω r φ :=
    LocRi191.gtContU_solution_two hS
  intro u hu'
  exact ⟨(hRows u hu').1,HP uIn huP eps heP' hI hID hS₂ hRows u hu'⟩

end CriticalCollapse.RrChainC
