module

public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.NonColl.WholeConeChart

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 Elem NCData Rrx294 RrChainA

/-- STRIP2-G/J, GT-CONT §2.9 and RR-P4: the epsilon seam lies strictly
between the vertex and the background matching point. The same uniform
cone and epsilon cutoffs work for every permitted cone. -/
theorem strip2G_sourceSeamBetween (n : ℕ) (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      ∀ eps : ℝ, 0 < eps → eps ≤ e → uIn < uEps eps →
        uEps eps < epsilonSeam (b0c n) Λ eps ∧
        epsilonSeam (b0c n) Λ eps < b0vC n Λ (uEps eps) ∧
        b0vC n Λ (uEps eps) < 0 ∧
        b0VGamma n (uEps eps) < epsilonVSeam n (b0c n) Λ eps ∧
        epsilonVSeam n (b0c n) Λ eps < b0VC n Λ (uEps eps) := by
  obtain ⟨_,_,K,hK,hKbound⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U := 1/(2*K+1)
  let e4 := 1/(16*(1+|Real.log (|Λ|) / Real.log 4|))
  let e := min (1/16) e4
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : U ≤ 1 := by
    dsimp only [U]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have he4 : 0 < e4 := by dsimp [e4]; positivity
  refine ⟨U,hU,e,lt_min (by norm_num) he4,min_le_left _ _,?_⟩
  intro uIn huIn huInU eps he he' hut
  let c := b0c n
  let t := uEps eps
  let v := epsilonSeam c Λ eps
  let b := b0vC n Λ t
  have ht : t < 0 := uEps_neg he
  have he16 : eps ≤ 1/16 := he'.trans (min_le_left _ _)
  have het : eps ≤ e4 := he'.trans (min_le_right _ _)
  have hc := (b0Par_c_sq_mem n hn).1
  have hce : cEps c eps ≠ 0 :=
    sq_pos_iff.mp (by linarith [(rrP_parameterShifts hc.1 hc.2 he.le he16).2.2.2.1])
  have hK0 : 0 < curveCoeffEps c Λ 0 := rrP_curveCoefficient_pos hΛ
  have hcoeff : curveCoeffEps c Λ 0 = b0K n Λ := by
    unfold curveCoeffEps zEps cEps b0K b0z c
    change (4 : ℝ)^(-2-1/(2*((1-(0:ℝ))*b0c n)^2))*|Λ|^(1/((1-(0:ℝ))*b0c n)^2) = _
    rw [sub_zero,one_mul]
  have hv : v = -(curveCoeffEps c Λ eps * |t|^((cEps c eps)^2+2)) :=
    rrP_curveFormula hce t
  have hb : b = -(curveCoeffEps c Λ 0 * |t|^(c^2+2)) := by
    unfold b b0vC c
    rw [hcoeff,neg_mul]
  have htpos : 0 < |t| := abs_pos.mpr ht.ne
  have htU : |t| ≤ U := by
    rw [abs_of_neg ht]
    have hh := huInU
    rw [abs_of_neg huIn] at hh
    linarith
  have hp : |t|^((cEps c eps)^2+1) ≤ |t| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htpos
      (htU.trans hU1) (by linarith only [sq_nonneg (cEps c eps)] : 1 ≤ (cEps c eps)^2+1)
  have hcoef : curveCoeffEps c Λ eps ≤ K :=
    (hKbound c eps (b0c_sq_eq n hn) he.le he16).2
  have hKU : K*U < 1 := by
    dsimp only [U]
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have hprod := (mul_le_mul hcoef (hp.trans htU) (Real.rpow_nonneg (abs_nonneg _) _) hK.le).trans_lt hKU
  have hprod' := mul_lt_mul_of_pos_right hprod htpos
  have hfactor : |t|^((cEps c eps)^2+2) = |t|^((cEps c eps)^2+1)*|t| := by
    nth_rw 3 [← Real.rpow_one |t|]
    rw [← Real.rpow_add htpos]
    congr 1
    ring
  have htv : t < v := by
    rw [hv,hfactor,← mul_assoc]
    rw [abs_of_neg ht] at hprod' ⊢
    linarith only [hprod']
  have hBpos : 0 < curveCoeffEps c Λ 0 * |t|^(c^2+2) :=
    mul_pos hK0 (Real.rpow_pos_of_pos htpos _)
  have hb0 : b < 0 := by rw [hb]; exact neg_neg_of_pos hBpos
  have hvb : v < b := by
    have hh := rrP_endpointCurveComparison hΛ hc.1 hc.2 he he16 het
    rw [hv,hb]
    change 2*(curveCoeffEps c Λ 0*|t|^(c^2+2)) ≤
        curveCoeffEps c Λ eps*|t|^((cEps c eps)^2+2) at hh
    linarith only [hh,hBpos]
  have hn1 : 1 ≤ n := by omega
  exact ⟨htv,hvb,hb0,(b0Vchart_lt_iff hn1 ht (hvb.trans hb0)).mpr htv,
    (b0Vchart_lt_iff hn1 (hvb.trans hb0) hb0).mpr hvb⟩

/-- STRIP2-G/J, GT-CONT §2.9: a whole-cone chart which agrees with the
paper's inverse chart up to the background curve sends the earlier
epsilon seam to its original v coordinate, with the exact paper
Jacobian there. -/
theorem strip2G_wholeCone_seamChart {n : ℕ} (hn : 1 ≤ n) {t v b : ℝ}
    (htb : t < b) (htv : t ≤ v) (hvb : v ≤ b) (hb : b < 0) {K J : ℝ → ℝ}
    (hK : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hJ : ∀ V, HasDerivAt K (J V) V) :
    K (b0Vchart n v) = v ∧
    J (b0Vchart n v) = GammaCe.outgoingJacobian n (b0Vchart n v) := by
  have ht := htb.trans hb
  have hv := hvb.trans_lt hb
  have hLV := (b0Vchart_le_iff hn ht hv).2 htv
  have hVB := (b0Vchart_le_iff hn hv hb).2 hvb
  have hmem : b0Vchart n v ∈ Icc (b0Vchart n t) (b0Vchart n b) := ⟨hLV,hVB⟩
  have hdiff := uniqueDiffOn_Icc ((b0Vchart_lt_iff hn ht hb).2 htb) _ hmem
  have hderiv := GammaCe.inverseOutgoingChart_hasDerivAt n (b0Vchart n v)
  refine ⟨?_,hdiff.eq_deriv _ (hJ _).hasDerivWithinAt
    (hderiv.hasDerivWithinAt.congr (fun _ hx => hK hx) (hK hmem))⟩
  rw [hK hmem,GammaCe.inverseOutgoingChart_eq_b0vOfV]
  have hV := b0Vchart_neg (n := n) hv
  have hinv := b0Vchart_b0vOfV hn hV
  exact le_antisymm
    ((b0Vchart_le_iff hn (b0vOfV_neg hV) hv).mp hinv.le)
    ((b0Vchart_le_iff hn hv (b0vOfV_neg hV)).mp hinv.symm.le)

/-- STRIP2-G/J, Definition 6.1 and GT-CONT §2.9. In the exact
original-coordinate part of the chosen chart, the physical cone
prescription gives the original radius, scalar and lapse values.
The Jacobian cancellation is valid also at the vertex and seam. -/
theorem strip2G_wholeCone_negativeTrace {n : ℕ} (hn : 1 ≤ n) {t v b V0 eps : ℝ}
    (htv : t < v) (hvb : v < b) (hb : b < 0) (hV0 : 0 ≤ V0)
    {K J O G : ℝ → ℝ} {r φ W R F : ℝ × ℝ → ℝ}
    (hEq : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hDer : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hNegative : ∀ V ∈ Ico (b0Vchart n t) 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (hFullTrace : ∀ V ∈ Icc (b0Vchart n t) V0,
      R (t,K V) = r (t,V) ∧ W (t,K V)*J V = G V ∧ F (t,K V) = (1-eps)*φ (t,V)) :
    ∀ w ∈ Icc t v, K (b0Vchart n w) = w ∧
        R (t,w) = r (t,b0Vchart n w) ∧ W (t,w) = O w ∧
        F (t,w) = (1-eps)*φ (t,b0Vchart n w) := by
  intro w hw
  have ht : t < 0 := htv.trans (hvb.trans hb)
  have hw0 : w < 0 := hw.2.trans_lt (hvb.trans hb)
  let V := b0Vchart n w
  have hV0neg : V < 0 := b0Vchart_neg hw0
  have hVlo : b0Vchart n t ≤ V := (b0Vchart_le_iff hn ht hw0).2 hw.1
  obtain ⟨hKV,hJV⟩ := strip2G_wholeCone_seamChart hn (htv.trans hvb) hw.1
    (hw.2.trans hvb.le) hb hEq (fun y => (hDer y).1)
  change K V = w at hKV
  change J V = GammaCe.outgoingJacobian n V at hJV
  have hVmem : V ∈ Icc (b0Vchart n t) (b0Vchart n b) :=
    ⟨hVlo,(b0Vchart_le_iff hn hw0 hb).2 (hw.2.trans hvb.le)⟩
  have hinv : GammaCe.inverseOutgoingChart n V = w := (hEq hVmem).symm.trans hKV
  obtain ⟨hR,hW,hF⟩ := hFullTrace V ⟨hVlo,hV0neg.le.trans hV0⟩
  rw [hKV] at hR hW hF
  have hG : G V = O w * J V := by
    calc
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V) :=
        hNegative V ⟨hVlo,hV0neg⟩
      _ = J V * O w := by rw [hJV,GammaCe.outgoingJacobian_sourceFormula n hV0neg,hinv]
      _ = O w * J V := mul_comm _ _
  exact ⟨hKV,hR,mul_right_cancel₀ (hDer V).2.ne' (hW.trans hG),hF⟩

end CriticalCollapse.RrChainD
