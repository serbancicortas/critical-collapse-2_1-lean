module

public import CriticalCollapse.Proofs.CondRR_64_B2.PhysicalAgreement
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem GammaCe Geom LocRi191 NCData RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- The landed B1 construction gives C³ regularity for every compatible
supplied solution on the fixed B1 range. Equality of the physical fields
is proved on the entire mixed polygon. -/
theorem rr64B2_regularity_on_B1_range {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 ≤ A) :
    let hB1 := rr64B1_constructedSourceContract hn hΛ A hA
    let U := hB1.choose
    let e := hB1.choose_spec.2.choose
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let c := b0c n
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
    (∀ v, (t,v) ∈ G →
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
    ∀ source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ,
      source.domainEps = G → EqOn Ω source.OmegaEpsSq G →
      EqOn r source.radiusEps G → EqOn φ source.phiEps G →
      IsDoubleNullSolution 3 Λ (G ∪ B) Ω r φ := by
  intro hB1 U e uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he c t G B Ω r φ
    hSol hC hTrace source hSource hΩ hr hφ
  obtain ⟨_, heCap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBuild⟩ :=
    hB1.choose_spec.2.choose_spec
  obtain ⟨_, _, _, _, _, _, dev, _, _, hG, hCentre, hData, hQ, hB, _, _, _, _, _, _,
    source', _, _, _, hSource', hΩ', hr', hφ', _⟩ :=
    hBuild uIn hu V₀ hV₀ Ωb rb φb hBg hBgC eps he
  let X := epsilonSeam c Λ eps
  let Q := kM uIn t X
  have hDom : dev.domain = Q := dev.sub.antisymm hQ
  have hDev : IsDoubleNullSolution 3 Λ Q dev.lapse dev.radius dev.scalar := hDom ▸ dev.solution
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans heCap
  have heOne : eps < 1 := he16.trans_lt (by norm_num)
  have hc : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hd : cEps c eps ≠ 0 := mul_ne_zero (sub_pos.mpr heOne).ne' hc
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd (uEps_neg he.1)
  have hGQ : G ⊆ Q := hG.trans dev.sub
  have hBQ : B ⊆ Q := hB.trans dev.sub
  have hTrace' (v : ℝ) (hv : v ∈ Icc t X) :
      r (t,v) = dev.radius (t,v) ∧ φ (t,v) = dev.scalar (t,v) := by
    have hvG : (t,v) ∈ G := hSource ▸ source.coneEps v hv
    exact ⟨(hTrace v hvG).1.trans (hData v hvG).1.symm,
      (hTrace v hvG).2.trans (hData v hvG).2.symm⟩
  obtain ⟨eΩ, er, eφ⟩ := rr64B2_physicalAgreement (uIn := uIn)
    (Ω := Ω) (r := r) (φ := φ) (Ω' := dev.lapse) (r' := dev.radius) (φ' := dev.scalar)
    hX source source' hGQ hBQ hΛ
    hSol (gtContU_solution_two hDev) hC hCentre hSource hSource' hΩ hr hφ hΩ' hr' hφ' hTrace'
  have hUnion : G ∪ B = Q := (rr64B2_polygonGeometry hX hGQ hBQ).1
  rw [hUnion]
  exact GarfProv.solution_congr eΩ er eφ hDev

end CriticalCollapse.Cond
