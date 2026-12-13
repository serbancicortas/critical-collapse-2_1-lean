module

public import CriticalCollapse.Proofs.Znorm186.UnsmoothedMT2
public import CriticalCollapse.Proofs.Znorm186.ScalarOperator
public import CriticalCollapse.Proofs.Znorm186.JetNorm

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open Loc4Tame157 _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-MT2(c) (459): the exact full
X-alpha bound for the actual scalar correction, with all source
estimates and the vanishing-centre condition discharged. -/
theorem ctxMt2_sourceNorm {Λ α t₀ δ k z₁ Z : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁) (hZ : 0 ≤ Z) (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    fieldCkNorm 2 (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))+
      fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≤
      δ^(1-(α-1/2))*(110*mt2Ell k z₁^3+180*mt2Ell k z₁^2*topTripleNorm 2 (deltaJ t₀ δ) X+
        432*mt2Ell k z₁^2*Z) := by
  let D := deltaJ t₀ δ
  let l := mt2Ell k z₁
  let T := topTripleNorm 2 D X
  let d := δ^(1-(α-1/2))
  let N := scalarSource t₀ δ X
  let B := 2*k^3+2*k^2*T
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hT0 : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hl0 : 0 ≤ l := by dsimp [l,mt2Ell]; positivity
  have hkl : k ≤ l := by
    have hk3 : k ≤ k^3 := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ k^2+k by positivity)]
    dsimp [l,mt2Ell]
    nlinarith [pow_nonneg hk0 3,mul_nonneg (pow_nonneg hk0 3) hz₁]
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hN := (ctxRepr_scalarEquation hδ0 hX).1
  have habs := ctxMt2_scalarSource_first_abs hδ0 hX hκ
  have hnorm := ctxMt2_scalarSource_first_zNorm hδ0 hδ1 hα hα1 hz₁ hZ hX hκ hz hz2 false
  have hlinear : ∀ p ∈ D, |N p| ≤ B*p.1 := by
    intro p hp
    exact radial_bound hδ0 hN (gtCt14Uniqueness_sourceCentre hδ0 hX) (habs true) hp
  have hc0 : ∀ g : ℝ × ℝ → ℝ, (∀ p ∈ D, |g p| ≤ B) → SideS.sideC0Norm t₀ δ g ≤ B := by
    intro g hg
    apply csSup_le
    · exact ⟨|g (0,t₀)|, (0,t₀), by exact ⟨le_rfl,by linarith,by simp,by linarith⟩, rfl⟩
    · rintro y ⟨p,hp,rfl⟩
      exact hg p hp
  have hC1 : DsS3.sideC1Norm t₀ δ N ≤ B := by
    apply max_le
    · apply hc0 N
      intro p hp
      exact (hlinear p hp).trans (by nlinarith [hp.2.1])
    · exact max_le (hc0 _ (habs true)) (hc0 _ (habs false))
  have hj := sideS_jetBound_two hδ0 (by linarith : δ ≤ 2) hB0 hB0 hN hlinear hC1
  have hreg := SideS3.gtCtS0_C2 hδ0 hN
  have hck : fieldCkNorm 2 D (sideS N) ≤ 2*B*δ := by
    have he : (2*B+2*B)*(δ/2) = 2*B*δ := by ring
    rw [he] at hj
    exact fieldCkNorm_le_of_jetDist hu hreg (by positivity) hj
  have hδpow : δ ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (show 1-(α-1/2) ≤ 1 by linarith)
  have hck' : fieldCkNorm 2 D (sideS N) ≤ 2*B*d := hck.trans (by gcongr)
  have hsemi : zSemi α D N ≤ ENNReal.ofReal (3*d*B) := (ctxMt2_unsmoothed hδ0 hδ1 hα hα1 hX hκ).1
  have htop := scalar_second_semi hδ0 hδ1 hα hα1 hN
    (lt_of_le_of_lt hsemi ENNReal.ofReal_lt_top) (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top)
  have htop' : zTop 2 α D (sideS N) ≤ ENNReal.ofReal (4*(3*d*B+9*d*(2*l^3+4*l^2*(T+3*Z)))) := by
    refine htop.trans ((mul_le_mul' le_rfl (add_le_add hsemi (mul_le_mul' le_rfl hnorm))).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      show (4:ENNReal) = ENNReal.ofReal (4:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  have hseminorm := (fieldSemis_le_zTop hu hreg (by positivity) htop').2.2
  have hh := add_le_add hck' hseminorm
  change fieldCkNorm 2 D (sideS N)+fieldCombinedSemi 2 (α-1/2) α D (sideS N) ≤ _
  refine hh.trans ?_
  have hk2 : k^2 ≤ l^2 := pow_le_pow_left₀ hk0 hkl 2
  have hk3 : k^3 ≤ l^3 := pow_le_pow_left₀ hk0 hkl 3
  have hb : 14*B+72*l^3+144*l^2*T+432*l^2*Z ≤ 110*l^3+180*l^2*T+432*l^2*Z := by
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_right hk2 hT0,pow_nonneg hl0 3,mul_nonneg (sq_nonneg l) hT0]
  have he : 2*B*d+4*(3*d*B+9*d*(2*l^3+4*l^2*(T+3*Z))) =
      d*(14*B+72*l^3+144*l^2*T+432*l^2*Z) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hb hd

end CriticalCollapse.Znorm186
