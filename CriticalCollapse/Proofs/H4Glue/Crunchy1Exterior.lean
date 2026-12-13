module

public import CriticalCollapse.Proofs.H4Glue.Crunchy1ExteriorInstance
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L227–246): the landed full background
provides the actual exterior fields. The integral identity, joint continuity,
one-sided derivative and fourth-scalar bound share one coefficient chosen
before the cone and exterior width. -/
theorem h4Ext_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let w := (2*(n:ℝ)-1)/(2*(n:ℝ))+1
    ∃ U > 0, ∃ B > 0, ∃ K > 0,
      ∀ uin (huin : uin ∈ Ico (-U) 0), ∀ b (hb : b ∈ Ioc 0 B),
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (B0.b0P n uin b) Ω r φ ∧
      let Q := h4ExteriorRectangle uin b huin.2 hb.1
      ContinuousOn (fun p : ℝ × ℝ => ∫ t in p.1..0, v Q 3
        (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,p.2)) Q.domain ∧
      ∀ u ∈ Ico uin 0,
        ContDiffOn ℝ 4 (fun V => φ (u,V)) (Icc 0 b) ∧
        ContinuousOn (iteratedDerivWithin 4 (fun V => φ (u,V)) (Icc 0 b)) (Icc 0 b) ∧
        ∀ V ∈ Icc 0 b,
          (iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V =
              ∫ t in u..0, v Q 3
                (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V)) ∧
          |iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V| ≤
              K*|u|^(4*w+1/2) ∧
          |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc 0 b) V| ≤ K*|u|^(4*w) ∧
          HasDerivWithinAt
            (iteratedDerivWithin 2
              (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b))
            (∫ t in u..0, v Q 3
              (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V))
            (Icc 0 b) V := by
  dsimp only
  obtain ⟨U,B,κ,CE,CI,hU,hB,hκ,hCE,hCI,H⟩ := B0ChainC.b0Bg_source n hn Λ hΛ
  let C := CE*(1+κ/2)+2
  have hC : 2 ≤ C := by dsimp only [C]; nlinarith only [hCE,hκ]
  have hCp : 0 < C := by linarith only [hC]
  have hEC : CE ≤ C := by dsimp only [C]; nlinarith only [hCE,hκ]
  have hκC : CE*(κ/2) ≤ C := by dsimp only [C]; linarith only [hCE]
  let w := (2*(n:ℝ)-1)/(2*(n:ℝ))+1
  have hw : 0 < w := by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 < (2*(n:ℝ)-1)/(2*(n:ℝ)) := div_pos (by linarith) (by positivity)
    dsimp only [w]
    linarith only [hq]
  let δ := (1/(4*C))^(w⁻¹)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδpow : δ^w = 1/(4*C) := Real.rpow_inv_rpow (by positivity) hw.ne'
  let K := 1+(100*C^12)/(4*w-1/2+1)+8*(max (2*C^8) ((100*C^12)/(4*w-1/2+1)))^3
  have hden : 0 < 4*w-1/2+1 := by linarith only [hw]
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min U δ,lt_min hU hδ,B,hB,K,hK,?_⟩
  intro uin huin b hb
  have huOld : |uin| ≤ U := by rw [abs_of_neg huin.2]; linarith only [huin.1,min_le_left U δ]
  obtain ⟨Ω,r,φ,hSOL,hmono,hext,hrpos,hdata,_hci,_hce,h41,h51⟩ := H uin b huOld huin.2 hb.1 hb.2
  refine ⟨Ω,r,φ,hSOL.1,?_⟩
  have hsmall : C*|uin|^w ≤ 1/4 := by
    have habs : |uin| ≤ δ := by
      rw [abs_of_neg huin.2]
      linarith only [huin.1,min_le_right U δ]
    have hp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg uin) habs hw.le) hCp.le
    rw [hδpow] at hp
    have heq : C*(1/(4*C)) = 1/4 := by field_simp
    exact heq ▸ hp
  exact (h4Ext_source_instance hn huin.2 hb.1 rfl hκ hCE hC hEC hκC hsmall hSOL.1 h51).2

end CriticalCollapse.H4Glue
