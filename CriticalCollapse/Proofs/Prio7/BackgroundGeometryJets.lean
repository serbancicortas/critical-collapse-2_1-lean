module

public import CriticalCollapse.Proofs.RrChainB.SourceEnergyGeometry
public import CriticalCollapse.Proofs.Prio7.RegionIPositivity

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe Ri211

/-- Graph node RR-63-DC2 (RR-63D-C2, sections 3.1 and 5.1):
the background radius, outgoing/incoming first jets, outgoing second jet,
absolute lapse and incoming logarithmic lapse estimates follow directly
from the landed uniform Region I theorem at z-1. The incoming logarithmic
bound uses the lower lapse and first incoming lapse estimate, with no
assumed logarithmic derivative or Garfinkle logarithmic formula. -/
theorem rr63Dc2_backgroundGeometryJets {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ B ≥ 1, ∃ U > 0, U ≤ 1 ∧
    ∀ c uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn < 0 → |uIn| ≤ U →
    ∀ O r phi : ℝ × ℝ → ℝ,
    let D := regionK (c^2) (curveCoeffEps c L 0/4) uIn
    IsDoubleNullSolution 3 L D O r phi →
    HasCenterData D (phiCenterLog c) O r phi →
    ∀ p ∈ D,
      0 ≤ r p ∧ r p ≤ |p.1| ∧
      1/2 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
      1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 ∧
      |O p| ≤ B*|p.1/p.2|^(c^2) ∧
      |partialV D (partialV D r) p| ≤ B*r p*|p.1/p.2|^(c^2+1) ∧
      |partialU D (fun q => Real.log (O q)) p| ≤ B/|p.1| := by
  obtain ⟨C0,hC0,C,hC,U,hU,hU1,HU⟩ := Ria279.rr63aU_estimates7 hn hL
  let B := C^2+C+1
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith only [sq_nonneg C,hC]
  have hCB : C ≤ B := by dsimp [B]; nlinarith only [sq_nonneg C]
  have hC2B : C^2 ≤ B := by dsimp [B]; linarith only [hC]
  refine ⟨B,hB1,U,hU,hU1,?_⟩
  intro c uIn hc hu hcut O r phi D hs hd p hp
  have hs2 : IsDoubleNullSolution 2 L D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),
      hs.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have H := HU c (curveCoeffEps c L 0/4) uIn
    (RrChainB.rr63Dc2I2_backgroundParameter hn hc) hu hcut O r phi hs2 hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hOlo,hOhi,_⟩ := H.1 p hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hOu,_⟩ := H.2.1 p hp
  obtain ⟨_,hrv,hruL,hruU,_,hrmax,_⟩ := (H.2.2.1.1 p hp).1
  have hrvv := (H.2.2.1.2.1 p hp).2.2.2.2
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hO : 0 < O p := hs.2.2.2.2.2.1 p hp
  have hr : 0 ≤ r p := (hd.1 p hp).1
  have hunit : r p ≤ |p.1| := by
    rw [abs_of_neg hp.2.1]
    linarith only [hrmax,hv,hp.2.1]
  have hlog : |partialU D (fun q => Real.log (O q)) p| ≤ C^2/|p.1| := by
    rw [GT03.partialU_log (hs.2.1 p hp)
      (hs.2.2.1.differentiableOn (by norm_num) p hp) hO.ne',abs_mul,abs_inv,abs_of_pos hO]
    have hpow : (|p.1|/|p.2|)^(c^2) ≤ C*O p := by
      have hm := mul_le_mul_of_nonneg_left hOlo hC.le
      simpa only [← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] using hm
    calc
      _ ≤ (O p)⁻¹*(C*(|p.1|/|p.2|)^(c^2)/|p.1|) :=
        mul_le_mul_of_nonneg_left hOu (inv_nonneg.mpr hO.le)
      _ ≤ (O p)⁻¹*(C*(C*O p)/|p.1|) := by gcongr
      _ = C^2/|p.1| := by field_simp
  refine ⟨hr,hunit,rr63B_backgroundOutgoingLower hK hL.le hs hd p hp,
    hrv,hruL,hruU,?_,?_,hlog.trans (by gcongr)⟩
  · rw [abs_of_pos hO,abs_div]
    exact hOhi.trans (by gcongr)
  · rw [abs_div]
    exact hrvv.trans (by gcongr)

end CriticalCollapse.Prio7
