module

public import CriticalCollapse.Proofs.BnChainA.FirstStripConeBounds
public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 Elem GammaCe NCData Rrx294 RrChainC RiiEps
open scoped ContDiff

/-- BNASM-C0 (BNASM-CLOSE L.69–71). The physical first-strip slope on
the common development transfers to old V, including both endpoints of
the cone segment between the matching curve and the first-strip seam. -/
theorem bnasmC0_common_firstStrip_cone_slope {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ l > 0, ∃ cS > 0,
    ∀ ε ∈ Ioc (0 : ℝ) e, ∀ vStar < 0,
    let c := b0c n
    let t := uEps ε
    let a := vCurveEps c Λ ε uIn
    let b := epsilonSeam c Λ ε
    let H := bnc01CommonCoordinate n vStar
    let χ := H ∘ b0Vchart n
    let J := Icc uIn b
    let H₂ := fun p : ℝ × ℝ => (p.1,H p.2)
    uIn < t → t ≤ b → uIn ≤ a → a < b → b < 0 →
    ∀ χi : ℝ → ℝ, DoubleNull.IsIncrDiffeoOn 4 χ χi J (Icc uIn (χ b)) →
    ∀ B ≥ (0 : ℝ),
    let Dold := bndRetainedOldV n uIn t B
    ∀ (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ),
      DifferentiableOn ℝ r D →
      MapsTo H₂ Dold D →
      (∀ p ∈ firstStrip c Λ uIn ε, (p.1,χ p.2) ∈ D ∧
        l * (1 + |p.1|^((cEps c ε)^2+2)*|p.2|^(-(cEps c ε)^2)) ≤
          derivWithin χ J p.2 * partialV D r (p.1,χ p.2)) →
      ∀ V ∈ Icc (b0Vchart n a) (epsilonVSeam n c Λ ε),
        cS ≤ partialV Dold (r ∘ H₂) (uIn,V) := by
  obtain ⟨e,he,he16,hChart⟩ := bnasmC0_firstStrip_chart n hn Λ hΛ
  refine ⟨e,he,he16,?_⟩
  intro uIn hu l hl
  let j := Real.exp (-8*Real.log 2)
  let L := l*|uIn|^(3:ℝ)
  let cS := (2*(n:ℝ)*(j/(4*(n:ℝ)+1)))*L
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu0 : 0 < |uIn| := abs_pos.mpr hu.2.ne
  have hu1 : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  refine ⟨cS,by dsimp [cS,j,L]; positivity,?_⟩
  intro ε hε vStar hStar c t a b H χ J H₂ ht htb hua hab hb χi hχ B hB Dold D r hr hRetained hRows
  let v := inverseOutgoingChart n
  let I := Icc (b0Vchart n a) (epsilonVSeam n c Λ ε)
  have hbEq : epsilonVSeam n c Λ ε = b0Vchart n b := by
    simp [epsilonVSeam,b0Vchart,b]
  have hI : b0Vchart n a < epsilonVSeam n c Λ ε := by
    rw [hbEq]
    exact (b0Vchart_lt_iff hn1 (hab.trans hb) hb).mpr hab
  have hneg (V : ℝ) (hV : V ∈ I) : V < 0 :=
    hV.2.trans_lt (hbEq.symm ▸ b0Vchart_neg hb)
  have hInv (V : ℝ) (hV : V ∈ I) : b0Vchart n (v V) = V := by
    rw [show v V = b0vOfV n V from inverseOutgoingChart_eq_b0vOfV _ _,
      b0Vchart_b0vOfV hn1 (hneg V hV)]
  have hvBounds (V : ℝ) (hV : V ∈ I) : a ≤ v V ∧ v V ≤ b := by
    have hv : v V < 0 := by
      rw [show v V = b0vOfV n V from inverseOutgoingChart_eq_b0vOfV _ _]
      exact b0vOfV_neg (hneg V hV)
    exact ⟨(b0Vchart_le_iff hn1 (hab.trans hb) hv).mp ((hInv V hV).symm ▸ hV.1),
      (b0Vchart_le_iff hn1 hv hb).mp (by rw [hInv V hV,← hbEq]; exact hV.2)⟩
  have hNative (V : ℝ) (hV : V ∈ I) : (uIn,v V) ∈ firstStrip c Λ uIn ε :=
    ⟨⟨le_rfl,ht.le,(hvBounds V hV).1,(hvBounds V hV).2.trans hb.le⟩,(hvBounds V hV).2⟩
  have hvMap : MapsTo v I J := fun V hV => ⟨hua.trans (hvBounds V hV).1,(hvBounds V hV).2⟩
  have hMem (V : ℝ) (hV : V ∈ I) : (uIn,χ (v V)) ∈ D := (hRows _ (hNative V hV)).1
  have hChartEq (V : ℝ) (hV : V ∈ I) : χ (v V) = H V := by
    change H (b0Vchart n (v V)) = H V
    rw [hInv V hV]
  have hOld (V : ℝ) (hV : V ∈ I) : (uIn,V) ∈ Dold :=
    ⟨le_rfl,ht.le,((b0Vchart_le_iff hn1 hu.2 (hab.trans hb)).mpr hua).trans hV.1,
      (hneg V hV).le.trans hB⟩
  have hH₂ : Differentiable ℝ H₂ :=
    differentiable_fst.prodMk
      (((bnc01_common_smooth hn1 hStar).1.differentiable (by simp)).comp differentiable_snd)
  have hrOld := hr.comp hH₂.differentiableOn hRetained
  have hCov := bnasmC0_closed_cone_covariance_within hI hOld hMem
    (fun V hV => hrOld _ (hOld V hV)) (fun V hV => hr _ (hMem V hV))
    (fun V hV => ((hχ.contDiffOn.differentiableOn (by norm_num) _ (hvMap hV)).hasDerivWithinAt.comp
      V (inverseOutgoingChart_hasDerivAt n V).hasDerivWithinAt hvMap))
    (fun V hV => by change r (uIn,H V) = r (uIn,χ (v V)); rw [hChartEq V hV])
  intro V hV
  have hVneg := hneg V hV
  have hVpos := neg_pos.mpr hVneg
  have hc := b0c_sq_eq n hn
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hε16 := hε.2.trans he16
  have hd1 := (rrP_parameterShifts hc0 hc1 hε.1.le hε16).2.2.2.2.1.trans_lt hc1
  have hL : L ≤ l*|uIn|^((cEps c ε)^2+2) := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)) hl.le
  have hSlope :
      L*|v V|^(-(cEps c ε)^2) ≤ derivWithin χ J (v V)*partialV D r (uIn,χ (v V)) := by
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hl.le).trans
      (hRows _ (hNative V hV)).2
  let m := (2*(n:ℝ)-1)*ε*(2-ε)
  have hcMul : 2*(n:ℝ)*c^2 = 2*(n:ℝ)-1 := by
    change 2*(n:ℝ)*(b0c n)^2 = _
    rw [hc]
    field_simp
  have hExp : (2*(n:ℝ)-1)+(2*(n:ℝ))*(-(cEps c ε)^2) = m := by
    dsimp [m,cEps]
    linear_combination -((1-ε)^2) * hcMul
  have hProd : outgoingJacobian n V * |v V|^(-(cEps c ε)^2) = (2*(n:ℝ))*(-V)^m := by
    have hN : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
      have hN' : 1 ≤ 2*n := by omega
      push_cast [Nat.cast_sub hN']
      ring
    have hv : |v V| = (-V)^(2*n : ℕ) := by
      dsimp [v,inverseOutgoingChart]
      rw [abs_neg,abs_of_nonneg (pow_nonneg hVpos.le _)]
    have hW : ((2*n : ℕ) : ℝ) = 2*(n:ℝ) := by push_cast; rfl
    rw [outgoingJacobian,hv,← Real.rpow_natCast_mul hVpos.le,← Real.rpow_natCast _ (2*n-1),
      mul_assoc,← Real.rpow_add hVpos,hN,hW,hExp]
  have hm : 1+m ≤ 4*(n:ℝ)+1 := by
    have hm' : ε*(2-ε) ≤ 1 := by nlinarith only [sq_nonneg (1-ε)]
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : 0 ≤ 2*(n:ℝ)-1 := by linarith only [hnR]
    have h := mul_le_mul_of_nonneg_left hm' hn'
    dsimp [m]
    linarith only [h,hn0]
  have hStart : -1 ≤ b0Vchart n a := by
    have haNeg := hab.trans hb
    have haAbs : |a| ≤ 1 := by rw [abs_of_neg haNeg]; linarith only [hu.1,hua]
    change -1 ≤ -|a|^(1/(2*(n:ℝ)))
    exact neg_le_neg (Real.rpow_le_one (abs_nonneg _) haAbs (by positivity))
  have hj : j ≤ (4*(n:ℝ)+1)*(-V)^m :=
    (hChart c hc ε hε _ hStart hI htb V hV).2.1.trans
      (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hVpos.le _))
  have hPower : j/(4*(n:ℝ)+1) ≤ (-V)^m :=
    (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hj)
  calc
    cS ≤ (2*(n:ℝ)*(-V)^m)*L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by positivity)) (by positivity)
    _ = outgoingJacobian n V*(L*|v V|^(-(cEps c ε)^2)) := by rw [← hProd]; ring
    _ ≤ outgoingJacobian n V*(derivWithin χ J (v V)*partialV D r (uIn,χ (v V))) :=
      mul_le_mul_of_nonneg_left hSlope (outgoingJacobian_pos hn1 hVneg).le
    _ = partialV Dold (r ∘ H₂) (uIn,V) := by rw [hCov V hV]; ring

end CriticalCollapse.BnChainA
