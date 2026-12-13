module

public import CriticalCollapse.Proofs.BnChainA.LandedConeData
public import CriticalCollapse.Proofs.BnChainA.CommonConeRay

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 B0x287 Elem

/-- BND-O1 outgoing data. The two Def. 6.1
logarithmic gamma formulas agree in the physical chart. The shared
quotient identity includes the vertex, the overlap and V=0. -/
private theorem physicalCone_logGamma {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 a VC ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {O OB G : ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0) (ha : a ∈ Ico uIn 0) (hVC : VC < 0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hInt : ∀ v ∈ Ico a 0,
      Real.log (O v / partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)) =
        (1-ε)^2 * Real.log (paperLapse n Ω (a,v) /
          partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)) + ε*(2-ε)*Real.log 2)
    (hExt : ∀ V ∈ Icc VC V0,
      Real.log (OB V / partialV (b0P n uIn V0) r (a,V)) =
        (1-ε)^2 * Real.log (Ω (a,V) / partialV (b0P n uIn V0) r (a,V)) + ε*(2-ε)*Real.log 2)
    (hGneg : ∀ V ∈ Ico (b0VGamma n a) 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (hGext : EqOn G OB (Icc VC V0)) :
    ∀ V ∈ Icc (b0VGamma n a) V0,
      Real.log (G V / partialV (b0P n uIn V0) r (a,V)) =
       (1-ε)^2 * Real.log (Ω (a,V) / partialV (b0P n uIn V0) r (a,V)) + ε*(2-ε)*Real.log 2 := by
  obtain ⟨_,hDer,_⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hs
  have hn1 : 1 ≤ n := by omega
  have hcast : ((2*n-1:ℕ):ℝ)=2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  intro V hV
  by_cases hv : V < 0
  · let v := b0vOfV n V
    have hvneg : v < 0 := b0vOfV_neg hv
    have hinv : b0Vchart n v = V := b0Vchart_b0vOfV hn1 hv
    have hav : a ≤ v := (b0Vchart_le_iff hn1 ha.2 hvneg).mp
      (by simpa only [hinv,b0VGamma] using hV.1)
    have hp : (a,v) ∈ b0D uIn := ⟨ha.1,hav,hvneg⟩
    let J := 2*(n:ℝ)*|V|^(2*(n:ℝ)-1)
    have hJ : 0 < J := mul_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega : 0 < n)))
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
    have hSlope : partialV (b0D uIn) (fun p => r (toUV n p)) (a,v) =
        partialV (b0P n uIn V0) r (a,V) / J := by
      simpa only [toUV,b0VGamma,hinv,J] using hDer (a,v) hp
    have hLapse : paperLapse n Ω (a,v) = Ω (a,V) / J := by
      simp only [paperLapse,toUV,hinv,J]
    have hG : G V = J * O v := by
      simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV,hcast,J,v] using
        hGneg V ⟨hV.1,hv⟩
    have h := hInt v ⟨hav,hvneg⟩
    rw [hSlope,hLapse,div_div_div_cancel_right₀ hJ.ne',div_div_eq_mul_div,
      mul_comm (O v) J,← hG] at h
    exact h
  · have hV' : V ∈ Icc VC V0 := ⟨hVC.le.trans (le_of_not_gt hv),hV.2⟩
    rw [hGext hV']
    exact hExt V hV'

/-- BND-O1 outgoing data. The actual Def. 6.1
physical trace satisfies the outgoing Raychaudhuri equation on the entire
closed cone. The proof differentiates the joined gamma identity in the
physical chart, so the constraint holds also at V=0 and the endpoints. -/
theorem bndO1_physical_cone_ray {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 a VC ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {O OB R P G : ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0) (ha : a ∈ Ico uIn 0) (hVC : VC < 0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hTrace : ∀ V ∈ Icc (b0VGamma n a) V0, R V=r (a,V) ∧ P V=(1-ε)*φ (a,V))
    (hInt : ∀ v ∈ Ico a 0,
      Real.log (O v / partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)) =
        (1-ε)^2 * Real.log (paperLapse n Ω (a,v) /
          partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)) + ε*(2-ε)*Real.log 2)
    (hExt : ∀ V ∈ Icc VC V0,
      Real.log (OB V / partialV (b0P n uIn V0) r (a,V)) =
        (1-ε)^2 * Real.log (Ω (a,V) / partialV (b0P n uIn V0) r (a,V)) + ε*(2-ε)*Real.log 2)
    (cG : ContDiffOn ℝ 3 G (Icc (b0VGamma n a) V0))
    (pG : ∀ V ∈ Icc (b0VGamma n a) V0, 0 < G V)
    (hGneg : ∀ V ∈ Ico (b0VGamma n a) 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (hGext : EqOn G OB (Icc VC V0))
    (hSlope : ∀ V ∈ Icc (b0VGamma n a) V0, 0 < derivWithin R (Icc (b0VGamma n a) V0) V) :
    let T := Icc (b0VGamma n a) V0
    ∀ V ∈ T, derivWithin (fun t => Real.log (G t)) T V * derivWithin R T V =
      derivWithin (derivWithin R T) T V + R V * (derivWithin P T V)^2 := by
  intro T
  let D := b0P n uIn V0
  let S := derivWithin R T
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc ((b0Vchart_neg ha.2).trans hV0)
  have hcone : ∀ V ∈ T, (a,V) ∈ D := fun V hV => ⟨ha.1,ha.2,hV⟩
  have hEqR : EqOn R (fun V => r (a,V)) T := fun V hV => (hTrace V hV).1
  have hr : ContDiffOn ℝ 4 R T :=
    (hs.2.2.2.1.comp (by fun_prop) hcone).congr hEqR
  have hEqS : EqOn S (fun V => partialV D r (a,V)) T := by
    intro V hV
    rw [show S V = _ from derivWithin_congr hEqR (hEqR hV)]
    exact (GammaCe.trace_hasDerivWithinAt hcone
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hcone V hV))).derivWithin (hT V hV)
  have slopeEq (V : ℝ) (hV : V ∈ T) : S V = partialV D r (a,V) := hEqS hV
  have hPositive : ∀ V ∈ T, 0 < partialV D r (a,V) := by
    intro V hV
    rw [← slopeEq V hV]
    exact hSlope V hV
  have hSD : ContDiffOn ℝ 3 S T := hr.derivWithin hT (by norm_num)
  have hw : ContDiffOn ℝ 3 (fun t => Real.log (G t)) T := cG.log (fun V hV => (pG V hV).ne')
  have hg := physicalCone_logGamma hn huIn hV0 ha hVC hs hInt hExt hGneg hGext
  intro V hV
  have hφ : HasDerivWithinAt P ((1-ε)*partialV D φ (a,V)) T V :=
    ((GammaCe.trace_hasDerivWithinAt hcone
      (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hcone V hV))).const_mul (1-ε)).congr
      (fun Y hY => (hTrace Y hY).2) (hTrace V hV).2
  have hGamma : HasDerivWithinAt (fun t => Real.log (G t / S t))
      ((1-ε)^2*(r (a,V) * (partialV D φ (a,V))^2 / partialV D r (a,V))) T V := by
    refine (((GammaCe.solution_logGamma_derivative hs hcone hPositive hV).const_mul
      ((1-ε)^2)).add_const (ε*(2-ε)*Real.log 2)).congr (fun Y hY => ?_) ?_
    · rw [hEqS hY]; exact hg Y hY
    · rw [hEqS hV]; exact hg V hV
  have hSplit : EqOn (fun t => Real.log (G t/S t))
      (fun t => Real.log (G t) - Real.log (S t)) T :=
    fun Y hY => Real.log_div (pG Y hY).ne' (hSlope Y hY).ne'
  have hGamma' := (((hw.differentiableOn (by norm_num) V hV).hasDerivWithinAt.sub
    (((hSD.differentiableOn (by norm_num) V hV).hasDerivWithinAt).log (hSlope V hV).ne')).congr
    (fun Y hY => hSplit hY) (hSplit hV)).derivWithin (hT V hV)
  rw [hGamma.derivWithin (hT V hV), ← slopeEq V hV, ← (hTrace V hV).1] at hGamma'
  change derivWithin (fun t => Real.log (G t)) T V * S V =
    derivWithin S T V + R V * (derivWithin P T V)^2
  rw [hφ.derivWithin (hT V hV)]
  apply (eq_div_iff (hSlope V hV).ne').mp
  rw [add_div, show R V * ((1-ε)*partialV D φ (a,V))^2 / S V =
    (1-ε)^2 * (R V * (partialV D φ (a,V))^2 / S V) by ring]
  linarith only [hGamma']

end CriticalCollapse.BnChainA
