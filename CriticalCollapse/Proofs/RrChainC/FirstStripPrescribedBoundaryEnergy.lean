module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedBoundaryResidual
public import CriticalCollapse.Proofs.RrChainC.FirstStripClippedBoundaryEnergy

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData EpsChainB B0 B0x287 Rrx294

/-- RR-64-B1, L.1629 and L.1662. The two scalar boundary energies
on the covered first strip follow from the prescribed physical
matching traces, with uniform constants for the real perturbed index. -/
theorem rr64b1_prescribedBoundaryEnergy {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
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
        let c := b0c n
        let a := d^2
        let b := 1-a
        let m := 1/(2*b)
        let β := 2-alphaC d
        let K := (curveCoeffEps c Λ eps)^b
        let VC := fun u : ℝ => -(K*|u|^β)
        let uC := fun V : ℝ => -(|V|/K)^(1/β)
        let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
        let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        ∀ B ⊆ S, B ⊆ D → UniqueDiffOn ℝ B →
        (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ B) →
        let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' B
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let ψ := fun q => φ (w q)-phiA d Λ θ φC (w q)
        ∀ p ∈ T,
          (∫ V in VC p.1..p.2, (partialV T ψ (uC V,V))^2) ≤
            C*|p.1|^(2+(4*m-1)/(4*m^2)) ∧
          (∫ u in p.1..uC p.2, |u|^a*(partialU T ψ (u,VC u))^2) ≤
            C*|p.1|^((5*m-1)/(2*m^2)) := by
  obtain ⟨U,hU,eB,heB,M,hM,HB⟩ := rr64b1_prescribedBoundaryResidual hn hΛ
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hnR]
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨eW,heW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  let C₀ := 2*(n:ℝ)*M*H^(n:ℝ)+M
  let C := C₀^2*(H^(2*(n:ℝ)+1)+(n:ℝ))
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨min U UO,lt_min hU hUO.1,min eB (min eW (1/16)),
    lt_min heB (lt_min heW (by norm_num)),C,by dsimp [C]; positivity,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t d I D Ω r φ hIn hI hID hS hCI hTrace
    c a b m β K VC uC S θ φC B hBS hBD hB hMatch T w ψ p hp
  have heB' : eps ∈ Ioo (0:ℝ) (min eB (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have huB : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huO : uIn ∈ Ico (-UO) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heO : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min ((min_le_right _ _).trans (min_le_right _ _)) le_rfl)⟩
  obtain ⟨_,hWide,_⟩ := HO c hc uIn huO eps heO
  have heW' : eps ∈ Icc (0:ℝ) eW :=
    ⟨he.1.le,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨ha,ha1,hm,hmn,_⟩ := HW c hc' eps heW'
  have hm3 : 3 ≤ m := by
    change (n:ℝ)-0.02 ≤ m at hm
    linarith only [hnR,hm]
  have hK := (firstStripPower_coefficient_uniform hΛ ha ha1).2
  have hS₂ := LocRi191.gtContU_solution_two hS
  obtain ⟨Φ,hΦ,hEq,hRows⟩ :=
    HB uIn huB V0 hV0 Ωb rb φb hSb hCb eps heB' hIn hI hID hS hCI hTrace
  obtain ⟨hOut,hInc⟩ :=
    rr64b1_clippedBoundaryEnergy hΛ he.1 ha ha1 hH hM.le hm3 hmn hK hBS hBD hB
      (hS₂.2.2.2.2.1.differentiableOn (by norm_num)) (hΦ.differentiableOn (by norm_num))
      hEq (fun u hu => by
        have hz := hMatch u hu
        have hZ : u < vCurve d Λ u :=
          congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u ▸ hWide u hu
        have hu0 := hu.2.trans_lt (uEps_neg he.1)
        have hv0 := firstStrip_negativeOutgoing hΛ he.1
          (sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)) _ (hBS hz)
        have hY : |vCurve d Λ u| ≤ |u| := by
          rw [abs_of_neg hv0,abs_of_neg hu0]
          exact neg_le_neg hZ.le
        exact ⟨hz,hY,(hRows u hu).2⟩) p hp
  refine ⟨hOut.trans ?_,hInc.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    change C₀^2*H^(2*(n:ℝ)+1) ≤ C
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn0.le) (sq_nonneg C₀)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    change C₀^2*(n:ℝ) ≤ C
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg C₀)

end CriticalCollapse.RrChainC
