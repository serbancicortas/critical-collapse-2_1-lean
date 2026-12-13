module

public import CriticalCollapse.Proofs.Prio12.Strip2CoveredPointwise
public import CriticalCollapse.Proofs.RrChainD.GChartSolution

@[expose] public section

namespace CriticalCollapse.Prio10
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC RrChainD DoubleNull

/-- RR-65-4 (STRIP2-CLOSE §§3–4), internal covered-strip assembly.
The four higher estimates use the printed physical label, recovered by
the inverse of the source renormalizing chart. This retains S1 and both
solution clauses on the very same fields as the G0–G4 and lapse rows. -/
theorem rr654_rows_on_covered_prescribed_strip {n : ℕ} {c Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (CZ : ℝ) (hCZ : 1 ≤ CZ) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ eps
      let t := uEps eps
      let G := strip2 uIn t vE
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.phi (t,V) = D.phi (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc vE 0, V < 0 →
        E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t, |partialU E.domainEps E.phiEps (u,vE)| ≤ CZ*|u|^(-1:ℝ)) →
      (∀ p ∈ G,
        CZ⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) ≤ partialV E.domainEps E.radiusEps p ∧
        partialV E.domainEps E.radiusEps p ≤ CZ*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        CZ⁻¹*|p.1|^(c^2) ≤ E.OmegaEpsSq p ∧ E.OmegaEpsSq p ≤ CZ*|p.1|^(c^2) ∧
        |E.radiusEps p-|p.1|/2| ≤ CZ*|p.1|^(c^2+2) ∧
        |partialU E.domainEps E.radiusEps p+1/2| ≤ CZ*|p.1|^(c^2+1)) →
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
    IsDoubleNullSolution 3 Λ (Dw ∩ {p | p.2 < 0}) Ωw rw φw ∧
    IsDoubleNullSolution 2 Λ Dw Ωw rw φw ∧
    ContDiffOn ℝ 3 φw (Dw) ∧
      ContDiffOn ℝ 3 Lw (Dw) ∧
      ContDiffOn ℝ 4 rw (Dw) ∧
      (∀ p ∈ Dw, |partialU Dw φw p| ≤ CG*|p.1|^(-1:ℝ)) ∧
      ∀ p ∈ Dw,
        CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
        partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
        (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
        |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
        |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|fi p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|fi p.2|^(m-2-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|fi p.2|^(m-2-m/(a0+2))+|fi p.2|^(2*m-3)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|fi p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|fi p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) := by
  obtain ⟨UP,hUP,hUP1,eP,heP,heP1,C,hC,pointwise⟩ :=
    Prio12.strip2G_coveredPointwise hn hΛ hc A hA CZ hCZ
  obtain ⟨UJ,hUJ,B,hB,jacobian⟩ := strip2G_actualJacobianComparisons n hn Λ hΛ
  let U := min (1/2 : ℝ) (min UP UJ)
  let factor := B ^ (2*(n : ℝ))
  let CG := C * factor
  have hBpos : 0 < B := one_pos.trans_le hB
  have hCpos : 0 < C := one_pos.trans_le hC
  have hfactor : 1 ≤ factor := Real.one_le_rpow hB (by positivity)
  have hCC : C ≤ CG := le_mul_of_one_le_right hCpos.le hfactor
  refine ⟨U,lt_min (by norm_num) (lt_min hUP hUJ),(min_le_left _ _).trans (by norm_num),eP,heP,heP1,CG,hC.trans hCC,?_⟩
  intro uIn huIn eps he heB he1 V0 hV0 D E S vE t G hD hCenter hR hCurve hF hO
    hcover hIncoming hBulk a0 m T γ w wE fi Dw Ωw rw φw Lw
  have smaller {L : ℝ} (hL : U ≤ L) : uIn ∈ Ico (-L) 0 :=
    ⟨(neg_le_neg hL).trans huIn.1,huIn.2⟩
  have hUP' := smaller ((min_le_right _ _).trans (min_le_left UP UJ))
  have hUJ' := smaller ((min_le_right _ _).trans (min_le_right UP UJ))
  have hLo : -(1/2:ℝ) ≤ uIn := (neg_le_neg (min_le_left (1/2:ℝ) (min UP UJ))).trans huIn.1
  have hu : uIn < t := ((bn01_between_iff huIn.2 (by linarith only [hLo]) he).mpr he1).1
  have he1' : eps < 1 := heB.trans_lt (heP1.trans_lt (by norm_num))
  have hV : vE < 0 := (rrP_actualVSeamUnit D E he).1
  have hSol := (strip2G_actualChartSolution (a := a0) E hu hV hV0 hcover).1
  have hChart := strip2G_actualChartC4 (a := a0) E hV hV0
  have hwE : wE < 0 := by
    have h := hChart.strictMonoOn (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV
    change w vE < w 0 at h
    have hw0 : w 0 = 0 := intervalIntegral.integral_same
    exact hw0 ▸ h
  have hOpen : UniqueDiffOn ℝ (Dw ∩ {p | p.2 < 0}) := by
    have hEq : Dw ∩ {p | p.2 < 0} = Icc uIn t ×ˢ Ico wE 0 := by
      ext p
      exact ⟨fun hp => ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩,
        fun hp => ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.le⟩,hp.2.2⟩⟩
    rw [hEq]
    exact (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Ico wE 0)
  have hClosed : IsDoubleNullSolution 2 Λ Dw Ωw rw φw :=
    ⟨by norm_num,hSol.2.1,hSol.2.2.1.of_le (by norm_num),
      hSol.2.2.2.1.of_le (by norm_num),hSol.2.2.2.2.1.of_le (by norm_num),
      hSol.2.2.2.2.2.1,hSol.2.2.2.2.2.2⟩
  obtain ⟨hφ,hLog,hr,rows⟩ :=
    pointwise uIn hUP' eps he heB he1 V0 hV0 D E hD hCenter hR hCurve hF hO hcover
      hIncoming hBulk
  have up {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ C*y) : x ≤ CG*y :=
    h.trans (mul_le_mul_of_nonneg_right hCC hy)
  have down {x y : ℝ} (hy : 0 ≤ y) (h : C⁻¹*y ≤ x) : CG⁻¹*y ≤ x :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hCpos hCC) hy).trans h
  refine ⟨Model2.isDoubleNullSolution_mono hSol inter_subset_left hOpen,hClosed,
    hφ,hLog,hr,fun p hp => up (by positivity) (rows p hp).2.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
  intro p hp
  have hpw : p.2 ∈ Icc wE 0 := hp.2.2
  have hpv := hChart.mapsTo_inv hpw
  have hXY : |p.2| ≤ B*|fi p.2| := by
    have h := (jacobian c eps uIn V0 hc he he1' hUJ' hu.le hV0 D E
      hD hCenter hR hO (fi p.2) hpv).2.2.2
    change |w (fi p.2)| ≤ B*|fi p.2| at h
    have hInv : w (fi p.2) = p.2 := hChart.rightInvOn hpw
    rwa [hInv] at h
  have hm : 4 ≤ m := by
    change (4 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have ha : (3 : ℝ)/4 ≤ a0 := by
    have h := (rrP_sourceParameterBounds hn hc).1
    dsimp [a0]
    linarith
  have hdiv : 0 ≤ m/(a0+2) := div_nonneg (by linarith) (by linarith)
  have hdivUpper : m/(a0+2) ≤ m/2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have pow {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2*m) :
      |p.2|^q ≤ factor*|fi p.2|^q := by
    have h := Real.rpow_le_rpow (abs_nonneg _) hXY hq
    rw [Real.mul_rpow hBpos.le (abs_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hB hq') (by positivity))
  have widen {x y z : ℝ} (h : x ≤ C*y) (hWeight : y ≤ factor*z) : x ≤ CG*z :=
    h.trans (by simpa only [CG, mul_assoc] using mul_le_mul_of_nonneg_left hWeight hCpos.le)
  obtain ⟨rLo,rHi,gLo,gHi,oLo,oHi,p1,l1,r2,p2,l2,r3,p3,_⟩ := rows p hp
  refine ⟨down (by positivity) rLo,up (by positivity) rHi,down (by positivity) gLo,
    up (by positivity) gHi,down (by positivity) oLo,up (by positivity) oHi,
    up (by positivity) p1,up (by positivity) l1,up (by positivity) r2,?_,?_,?_,?_⟩
  · apply widen p2
    rw [mul_add, ← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hfactor)
      (mul_le_mul_of_nonneg_right (pow (by linarith) (by linarith)) (by positivity))
  · apply widen l2
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hfactor)
      (pow (by linarith) (by linarith))
  · apply widen r3
    simp only [mul_add]
    rw [mul_left_comm factor (|p.1|^(a0+2))]
    exact add_le_add
      (add_le_add (le_mul_of_one_le_left (by positivity) hfactor)
        (mul_le_mul_of_nonneg_left (pow (by linarith) (by linarith)) (by positivity)))
      (pow (by linarith) (by linarith))
  · apply widen p3
    simp only [mul_add, ← mul_assoc]
    exact add_le_add
      (add_le_add (le_mul_of_one_le_left (by positivity) hfactor)
        (mul_le_mul_of_nonneg_right (pow (by linarith) (by linarith)) (by positivity)))
      (mul_le_mul_of_nonneg_right (pow (by linarith) (by linarith)) (by positivity))

end CriticalCollapse.Prio10
