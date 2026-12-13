module

public import CriticalCollapse.Proofs.Upg277.ScalarTame
public import CriticalCollapse.Proofs.GtChain176.ScalarHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), actual scalar Holder propagation
(619–622): the pure third-scalar Holder norm is
affine in the top sup cap T and edge Holder cap E. Its coefficient
depends only on the low C3 radius/C2 scalar cap, radius gap and
rectangle lengths, and is fixed before the fields, T and E. -/
theorem c3Upg_scalar_pure_holder_tame_uniform (r0 K ell : ℝ)
    (hr0 : 0 < r0) (hK : 0 ≤ K) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ u0 u1 v0 v1 γ T E : ℝ),
      u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      0 ≤ γ → γ ≤ 1 → 0 ≤ T → 0 ≤ E → ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 3 Q r (fun _ => 0) K → JetDist 2 Q φ (fun _ => 0) K →
      JetDist 4 Q r (fun _ => 0) T → JetDist 3 Q φ (fun _ => 0) T →
      (∀ p ∈ Q, r0 ≤ r p) →
      (∀ u ∈ Icc u0 u1, ∀ u' ∈ Icc u0 u1,
        |pd Q true (pd Q true (pd Q true φ)) (u,v0)-pd Q true (pd Q true (pd Q true φ)) (u',v0)| ≤ E*|u-u'|^γ) →
      (∀ v ∈ Icc v0 v1, ∀ v' ∈ Icc v0 v1,
        |pd Q false (pd Q false (pd Q false φ)) (u0,v)-pd Q false (pd Q false (pd Q false φ)) (u0,v')| ≤ E*|v-v'|^γ) →
      ∀ d : Bool, ZClass.holderSemi γ Q (pd Q d (pd Q d (pd Q d φ))) ≤
        ENNReal.ofReal (C*(1+T+E)) := by
  obtain ⟨B0,hB0,hLow⟩ := c3Upg_scalarForcing_low_uniform r0 K hr0 hK
  obtain ⟨J,hJ,hHigh⟩ := c3Upg_scalarRemainder_tame_uniform r0 K hr0 hK
  let B := B0+J+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB0B : B0 ≤ B := by dsimp [B]; linarith
  have hJB : J ≤ B := by dsimp [B]; linarith
  let a := Real.exp (B*ell)
  let b := 2*ell^2*B*a+B*ell
  let c := ell^2*B*a+B*ell
  let C := 1+a+b+c
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u0 u1 v0 v1 γ T E hu hv huLen hvLen hγ0 hγ1 hT hE Ω r φ Q hs br bp bTr bTp hr hedgeU hedgeV
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have hreg := c3Hol_scalarRemainders_regular hs.2.1 cr cp hrad
  have ca (d : Bool) : ContDiffOn ℝ 3 (scalarCoeff Q d r) Q := c3Hol_scalarCoeff_regular hs.2.1 cr hrad d
  have ba (d : Bool) : JetDist 2 Q (scalarCoeff Q d r) (fun _ => 0) B :=
    ((hLow Q hs.2.1 r φ cr cp br bp hr d).1).mono hB0B
  have bR0 (d : Bool) : JetDist 0 Q (scalarRemainder3 Q d r φ) (fun _ => 0) B :=
    ((hLow Q hs.2.1 r φ cr cp br bp hr d).2).mono hB0B
  have bR1 (d : Bool) : JetDist 1 Q (scalarRemainder3 Q d r φ) (fun _ => 0) (B*(1+T)) :=
    (hHigh Q hs.2.1 r φ cr cp br bp hr T hT bTr bTp d).mono
      (mul_le_mul_of_nonneg_right hJB (by positivity))
  have fcont (d : Bool) : ContinuousOn (pd Q d (pd Q d (pd Q d φ))) Q :=
    (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 (pd_contDiffOn hs.2.1 cp d) d) d).continuousOn
  have fb (d : Bool) : ∀ p ∈ Q, |pd Q d (pd Q d (pd Q d φ)) p| ≤ T := by
    intro p hp
    simpa only [sub_zero] using (((bTp.pd_zero d).pd_zero d).pd_zero d).zero p hp
  have ab (d : Bool) : ∀ p ∈ Q, |scalarCoeff Q d r p| ≤ B := by
    intro p hp
    simpa only [sub_zero] using (ba d).zero p hp
  have rb (d : Bool) : ∀ p ∈ Q, |scalarRemainder3 Q d r φ p| ≤ B := by
    intro p hp
    simpa only [sub_zero] using (bR0 d).zero p hp
  have al (d : Bool) := c3Hol_jet_lipschitz ((ca d).of_le (by norm_num)) (ba d).lower
  have rl (d : Bool) := c3Hol_jet_lipschitz (hreg.2 d).2 (bR1 d)
  have ht := c3Hol_scalar_top_transport hu hv hs hrad
  have hnum : (E+ell^2*(B*T+B*(1+T)))*Real.exp (B*ell)+(B*T+B)*ell ≤ C*(1+T+E) := by
    have he : E*a ≤ (1+T+E)*a := mul_le_mul_of_nonneg_right (by linarith) ha.le
    have ht : T*b ≤ (1+T+E)*b := mul_le_mul_of_nonneg_right (by linarith) hb
    have hc' : c ≤ (1+T+E)*c := by nlinarith [mul_nonneg (by linarith : 0 ≤ T+E) hc]
    change (E+ell^2*(B*T+B*(1+T)))*a+(B*T+B)*ell ≤ C*(1+T+E)
    dsimp [C,b,c] at *
    nlinarith
  intro d
  cases d
  · exact (Long.ctxHol_linear_rectangle_holder_lipschitz_v hell hu.le huLen hvLen hγ0 hγ1
      hB hB (by positivity : 0 ≤ B*(1+T)) hT hB hE
      (fcont false) (ca false).continuousOn (hreg.2 false).2.continuousOn
      (ab false) (rb false) (fb false)
      (fun v hv' v' hv'' u hu' => (al false).2 u hu' v hv' v' hv'')
      (fun v hv' v' hv'' u hu' => (rl false).2 u hu' v hv' v' hv'') hedgeV ht.2).trans
        (ENNReal.ofReal_le_ofReal hnum)
  · exact (Long.ctxHol_linear_rectangle_holder hell hv.le huLen hvLen hγ0 hγ1
      hB hB (by positivity : 0 ≤ B*(1+T)) hT hB hE
      (fcont true) (ca true).continuousOn (hreg.2 true).2.continuousOn
      (ab true) (rb true) (fb true) (al true).1 (rl true).1 hedgeU ht.1).trans
        (ENNReal.ofReal_le_ofReal hnum)

end CriticalCollapse.Upg277
