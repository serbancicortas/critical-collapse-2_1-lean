module

public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseSeamTransport
public import CriticalCollapse.Proofs.RrChainA.SignedExponential
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GammaCe GarfExact Rij276 RrChainA

/-- RR-F1-L1 at order zero and R63B-4 K4e (RR-63B-STEPS §5.2).
The improved signed first-jet bound yields the renormalized physical
lapse estimate and the physical estimate with the exact unsigned
seam primitive. Both use the original improved radius weight. -/
theorem r63b4_zeroLapseFromSignedSeam {a b eps c Λ u v C M T : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ)
    (hG : D.domainEps ⊆ D0) (hc : 3/4 ≤ c^2)
    (hua : u ≤ a) (huv : u ≤ v) (hvb : v ≤ b) (hv : v < 0) (hC : 0 ≤ C)
    (hSeg : ∀ t ∈ Icc u v, (u,t) ∈ D.domainEps)
    (hd : HasCenterData D.domainEps (phiCenterLog c) D.OmegaEpsSq D.radiusEps D.phiEps)
    (hR : ∀ t ∈ Icc u v, 0 ≤ partialV D.domainEps D.radiusEps (u,t)) :
    let L := logLapseError D.OmegaEpsSq c
    let h1 := fun t => eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,t)/
      partialV D.domain D.radius (a,t))
    let H := if a < v then eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) else 0
    let r := D.radiusEps (u,v)
    let G := lapse c (u,v)
    let W := r*|u|^(2*c^2+1/2)*|v|^(-2*c^2+1/2)
    |L (u,v)| ≤ M →
    |H| ≤ T →
    (∀ t ∈ Icc u v,
      |partialV D.domainEps L (u,t)-(if a < t then h1 t else 0)| ≤
        C*D.radiusEps (u,t)*(|u|^(c^2+1/2)*|t|^(-c^2-1/2))) →
    |D.OmegaEpsSq (u,v)*Real.exp (-H)-G| ≤ Real.exp (M+T)*(4*C)*W ∧
    |D.OmegaEpsSq (u,v)-G| ≤ Real.exp M*((4*C)*W+G*|H|) := by
  intro L h1 H r G W hL hH hRows
  have hp := hSeg v ⟨huv,le_rfl⟩
  have hp0 := hG hp
  have hΩ := D.solutionEps.2.2.2.2.2.1 (u,v) hp
  have hGpos := (garfExact_solution c 2 le_rfl).2.2.2.2.2.1 (u,v) hp0
  have hr : 0 ≤ r := (hd.1 _ hp).1
  let J := |u|^(c^2+1/2)*|v|^(-c^2+1/2)
  have hLog : |L (u,v)-H| ≤ (4*C)*r*J :=
    r63b4_improvedLogLapseSeamTransport D hG hc hua huv hvb hv hC hSeg hd hR hRows
  have hPow : G*(r*J) ≤ W := by
    have hGbound := (GarfEight.garfEight_lapseSize c hp0).2.2.1
    have hu0 := abs_pos.mpr (huv.trans_lt hv).ne
    have hv0 := abs_pos.mpr hv.ne
    calc
      _ ≤ (|u|/|v|)^(c^2)*(r*J) :=
        mul_le_mul_of_nonneg_right hGbound (by positivity)
      _ = _ := by
        dsimp only [J,W]
        rw [Real.div_rpow hu0.le hv0.le, div_eq_mul_inv, ← Real.rpow_neg hv0.le]
        rw [show 2*c^2+1/2 = c^2+(c^2+1/2) by ring,
          show -2*c^2+1/2 = -c^2+(-c^2+1/2) by ring,
          Real.rpow_add hu0 (c^2) (c^2+1/2),Real.rpow_add hv0 (-c^2) (-c^2+1/2)]
        ring
  have hLogBound : |L (u,v)-H| ≤ M+T :=
    (abs_sub _ _).trans (add_le_add hL hH)
  have hNorm := (rrF1L1_normalizedLapseDifference hΩ hGpos hLogBound).2
  have hPhys := (rrF1L1_normalizedLapseDifference (H := 0) hΩ hGpos
    (by simpa only [L,logLapseError,sub_zero] using hL)).2
  have hPhys' : |D.OmegaEpsSq (u,v)-G| ≤ Real.exp M*G*|L (u,v)| := by
    simpa only [G,L,logLapseError,neg_zero,Real.exp_zero,mul_one,sub_zero] using hPhys
  have hWeight (N : ℝ) : Real.exp N*G*((4*C)*r*J) ≤ Real.exp N*(4*C)*W := by
    calc
      _ = (Real.exp N*(4*C))*(G*(r*J)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  refine ⟨hNorm.trans ((mul_le_mul_of_nonneg_left hLog (by positivity)).trans (hWeight _)),?_⟩
  have hSum : |L (u,v)| ≤ (4*C)*r*J+|H| := by
    have hTri := abs_add_le (L (u,v)-H) H
    rw [sub_add_cancel] at hTri
    exact hTri.trans (add_le_add hLog le_rfl)
  calc
    _ ≤ Real.exp M*G*|L (u,v)| := hPhys'
    _ ≤ Real.exp M*G*((4*C)*r*J+|H|) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = Real.exp M*G*((4*C)*r*J)+Real.exp M*(G*|H|) := by ring
    _ ≤ Real.exp M*(4*C)*W+Real.exp M*(G*|H|) := add_le_add (hWeight _) le_rfl
    _ = _ := by ring

end CriticalCollapse.Prio7
