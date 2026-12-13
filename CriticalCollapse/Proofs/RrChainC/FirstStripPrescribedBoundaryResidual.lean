module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedSweepRows
public import CriticalCollapse.Proofs.Prio12.FirstStripClosedScalarBoundary

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 B0x287 Elem NCData Rrx294 EpsChainB

/-- RR-64-B1, RR64B-CLOSE §3.1. On the closed matching segment
of the prescribed solution, a smooth representative of the clipped
approximation has the source scalar derivative errors. -/
theorem rr64b1_prescribedBoundaryResidual {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ M > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let d := cEps (b0c n) eps
      let I := regionIEps uIn t (b0c n) Λ eps
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        uIn < t → UniqueDiffOn ℝ I → I ⊆ D → IsDoubleNullSolution 3 Λ D Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        let R := regionII d Λ uIn
        ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 Φ R ∧
          EqOn Φ (phiA d Λ θ φC) {p | p.1 ∈ Icc uIn t ∧
            p.2 ∈ Icc (vCurve d Λ p.1) (vCurve d Λ t)} ∧
          ∀ u ∈ Icc uIn t,
            let z := (u,vCurve d Λ u)
            Φ z = φ z ∧
            |partialV D φ z-partialV R Φ z| ≤ M*|u|^(3/2-alphaC d)*|z.2|^(-1/2:ℝ) ∧
            |partialU D φ z-partialU R Φ z| ≤ M*|u|^(1-alphaC d)*Real.sqrt (|z.2|/|u|) := by
  obtain ⟨UP,hUP,eP,heP,C,hC,HP⟩ := rr64A_prescribedPhysicalCurveRows hn hΛ
  obtain ⟨US,hUS,eS,heS,_,_,HS⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨eW,heW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  let U := min UP (min US UO)
  let e := min eP (min eS (min eW (1/16)))
  let Kmax := max 1 (|Λ|^2)
  let L := 2*C+Kmax
  let B := 4*(C+1/4)
  let M := (L+B+L*B)*(1+C)
  have hKmax : 0 < Kmax := zero_lt_one.trans_le (le_max_left _ _)
  have hL : 0 < L := by dsimp [L]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨U,lt_min hUP (lt_min hUS hUO.1),
    e,lt_min heP (lt_min heS (lt_min heW (by norm_num))),3*M,by positivity,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t d I D Ω r φ hIn hI hID hS hCI hTrace θ φC R
  have huCut (Y : ℝ) (hY : U ≤ Y) : uIn ∈ Ico (-Y) 0 :=
    ⟨(neg_le_neg hY).trans hu.1,hu.2⟩
  have heCut (Y : ℝ) (hY : e ≤ Y) : eps ∈ Ioo (0:ℝ) (min Y (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hY le_rfl)⟩
  have huO := huCut UO ((min_le_right _ _).trans (min_le_right _ _))
  have heO := heCut (1/16) ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨_,hWide,_⟩ := HO (b0c n) hc uIn huO eps heO
  have he16 := heO.2.le.trans (min_le_left _ _)
  have hd : 0 < d := mul_pos (by linarith only [he16]) (b0Par_c_pos n hn)
  obtain ⟨ha,ha1,_,_,_⟩ := HW (b0c n) hc' eps
    ⟨he.1.le,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have ht := uEps_neg he.1
  have hK : Riid288.curveK d Λ ≤ Kmax := (firstStrip_curveCoefficient_uniform hΛ ha).2
  have hP := HP uIn (huCut UP (min_le_left _ _)) V0 hV0 Ωb rb φb hSb hCb
    eps (heCut eP (min_le_left _ _)) Ω r φ (Model2.isDoubleNullSolution_mono hS hID hI) hCI hTrace
  have hR := HS uIn (huCut US ((min_le_right _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps (heCut eS ((min_le_right _ _).trans (min_le_left _ _)))
    hI hID hS hCI hTrace
  have hS₂ := LocRi191.gtContU_solution_two hS
  obtain ⟨Φ,hΦ,hEq,hError⟩ :=
    Prio12.rr64A_closedScalarBoundary hd ha ha1 hΛ hIn ht hC.le hK hS₂.2.1
      (hS₂.2.2.2.1.of_le (by norm_num)) hS₂.2.2.2.2.1 (fun u hu => by
        let z := (u,vCurve d Λ u)
        obtain ⟨hz,_,hRadius,_,hSlope,hScalar,_⟩ := hP u hu
        have hν := (hR u hu).2.1
        have hu0 := hu.2.trans_lt ht
        have hWide' : u < z.2 := by
          change u < vCurve d Λ u
          rw [← congrFun (Eps290.vCurveEps_eq_vCurve (b0c n) Λ eps) u]
          exact hWide u hu
        have hv0 := Riixi300.xi_vCurve_neg_of_neg hd.ne' hΛ hu0
        have hr := hCI.1 z hz
        have hrpos := lt_of_le_of_ne hr.1 (fun hz0 => hWide'.ne (hr.2.mp hz0.symm))
        have hu1 : |u| ≤ 1 := by
          rw [abs_of_neg hu0]
          exact (neg_le.mp (huO.1.trans hu.1)).trans (hUO.2.trans (by norm_num))
        have hY : |z.2| ≤ |u| := by
          rw [abs_of_neg hv0,abs_of_neg hu0]
          exact neg_le_neg hWide'.le
        have hDν := Model2.partialV_subset hID hI hz
          (hS₂.2.2.2.1.differentiableOn (by norm_num) z (hID hz))
        have hDφ := Model2.partialV_subset hID hI hz
          (hS₂.2.2.2.2.1.differentiableOn (by norm_num) z (hID hz))
        have hG : GarfExact.phiV d z = d/(|z.2|+Real.sqrt (|u| * |z.2|)) := by
          unfold GarfExact.phiV GarfExact.a GarfExact.b
          congr 1
          rw [abs_of_neg hu0,abs_of_neg hv0,Real.sqrt_mul (neg_nonneg.mpr hu0.le)]
          nlinarith only [Real.sq_sqrt (neg_nonneg.mpr hv0.le)]
        exact ⟨hID hz,hrpos,hν,hY,hu1,by
          rw [abs_of_neg hv0] at hRadius
          simpa only [sub_neg_eq_add,add_comm] using hRadius,
          hDν ▸ hSlope,hDφ ▸ (hG ▸ hScalar)⟩)
  refine ⟨Φ,hΦ,hEq,?_⟩
  intro u hu z
  obtain ⟨hValue,_,hV,hU⟩ := hError u hu
  change |partialV D φ z-partialV R Φ z| ≤ M*|u|^(3/2-alphaC d)*|z.2|^(-1/2:ℝ) at hV
  change |partialU D φ z-partialU R Φ z| ≤
    (d^2+2)*M*|u|^(1-alphaC d)*Real.sqrt (|z.2|/|u|) at hU
  refine ⟨hValue,hV.trans ?_,hU.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hM])
      (by positivity)) (by positivity)
  · have hCoeff : (d^2+2)*M ≤ 3*M :=
      mul_le_mul_of_nonneg_right (by linarith only [ha1]) hM.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoeff (by positivity)) (by positivity)

end CriticalCollapse.RrChainC
