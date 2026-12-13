module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

set_option autoImplicit false

/-- On each smooth corrected side, the actual group-(i) derivatives
are the continuous power-strip representatives at its preimage. -/
theorem rr64b2Seam_groupOneReadings
    {E B D : Set (ℝ × ℝ)} {I J K Wide : Set ℝ} {F Fi H : ℝ → ℝ}
    {Ω r φ ΩHat rHat φHat LHat : ℝ × ℝ → ℝ} {Λ : ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hB : UniqueDiffOn ℝ B)
    (hMap : MapsTo Prod.snd E Wide) (hH : ContDiffOn ℝ 1 H Wide)
    (hJac : ∀ v ∈ J, derivWithin F J v = Real.exp (H v))
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hrHat : ∀ q ∈ B, rHat (q.1,F q.2) = r q)
    (hφHat : ∀ q ∈ B, φHat (q.1,F q.2) = φ q)
    (hLHat : ∀ q ∈ B, LHat (q.1,F q.2) = Real.log (Ω q)-H q.2)
    (hDense : D ⊆ closure (interior D))
    (hD : IsDoubleNullSolution 3 Λ D ΩHat rHat φHat)
    (hLog : EqOn LHat (fun q => Real.log (ΩHat q)) D) :
    let L := fun q => Real.log (Ω q)
    let g := fun q : ℝ × ℝ => Real.exp (-H q.2)
    let j := fun q : ℝ × ℝ => derivWithin H Wide q.2
    let read₁ := fun f q => g q * partialV E f q
    let read₂ := fun f q => g q^2*(partialV E (partialV E f) q-j q*partialV E f q)
    ∀ q ∈ B,
      partialV D (partialV D rHat) (q.1,F q.2) = read₂ r q ∧
      Real.sqrt (rHat (q.1,F q.2))*partialV D (partialV D φHat) (q.1,F q.2) =
        Real.sqrt (r q)*read₂ φ q ∧
      partialU D (partialV D (partialV D φHat)) (q.1,F q.2) =
        read₂ (partialU E φ) q ∧
      partialU D (partialV D LHat) (q.1,F q.2) = read₁ (partialU E L) q ∧
      partialU D (partialU D (partialV D rHat)) (q.1,F q.2) =
        read₁ (partialU E (partialU E r)) q ∧
      partialU D (partialV D (partialV D rHat)) (q.1,F q.2) =
        read₂ (partialU E r) q ∧
      partialU D (partialV D (partialV D LHat)) (q.1,F q.2) =
        read₂ (partialU E L) q := by
  intro L g j read₁ read₂
  have hE := hSol.2.1
  have hG : ContDiffOn ℝ 1 g E := hH.neg.exp.comp contDiffOn_snd hMap
  have hL : ContDiffOn ℝ 3 L E := hSol.2.2.1.log
    (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hR : ContDiffOn ℝ 3 r E := hSol.2.2.2.1.of_le (by norm_num)
  have hP := hSol.2.2.2.2.1
  have hU {f fHat : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f E)
      (hData : ∀ q ∈ B, fHat (q.1,F q.2) = f q) (q : ℝ × ℝ) (hq : q ∈ B) :
      partialU D fHat (q.1,F q.2) = partialU E f q := by
    have R := (partials_r_of_reparam (k := 3) C (by norm_num) hB (hf.mono hSub) hData hq).1
    have hId := (hasDerivWithinAt_id q.1 I).derivWithin (C.hf.uniqueDiffOn _ (C.sub hq).1)
    simpa only [id_eq,hId,one_mul,Model2.partialU_subset hSub hB hq
      (hf.differentiableOn (by norm_num) _ (hSub hq))] using R
  have hV {f fHat : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f E)
      (hData : ∀ q ∈ B, fHat (q.1,F q.2) = f q) (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV D fHat (q.1,F q.2) = read₁ f q := by
    have R := (partials_r_of_reparam (k := 3) C (by norm_num) hB (hf.mono hSub) hData hq).2
    have hInv := C.hg.derivWithin_inv_mul (by norm_num) (C.sub hq).2
    rw [hJac _ (C.sub hq).2] at hInv
    have hFactor : derivWithin Fi K (F q.2) = g q := by
      change _ = Real.exp (-H q.2)
      rw [Real.exp_neg,← one_div]
      exact (eq_div_iff (Real.exp_ne_zero _)).2 hInv
    simpa only [id_eq,hFactor,Model2.partialV_subset hSub hB hq
      (hf.differentiableOn (by norm_num) _ (hSub hq)),read₁] using R
  have hGV (q : ℝ × ℝ) (hq : q ∈ E) : partialV E g q = -g q*j q := by
    have ha := ((hH.differentiableOn (by norm_num) _ (hMap hq)).hasDerivWithinAt.neg.exp)
    have hd := ha.hasFDerivWithinAt.comp q
      (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := E) (p := q)) hMap
    change HasFDerivWithinAt g _ E q at hd
    rw [partialV_eq_of_hasFDerivWithinAt hd (hE q hq)]
    simp [g,j,mul_neg,neg_mul]
  have hVV {f fHat : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f E)
      (hData : ∀ q ∈ B, fHat (q.1,F q.2) = f q) (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV D (partialV D fHat) (q.1,F q.2) = read₂ f q := by
    have hfv : ContDiffOn ℝ 1 (partialV E f) E := contDiffOn_partialV hf hE
    have hfirst := hV (hf.of_le (by norm_num)) hData
    rw [hV (hG.mul hfv) hfirst q hq]
    change g q*partialV E (fun z => g z*partialV E f z) q = _
    rw [partialV_mul (hE q (hSub hq)) (hG.differentiableOn (by norm_num) _ (hSub hq))
      (hfv.differentiableOn (by norm_num) _ (hSub hq)), hGV q (hSub hq)]
    dsimp only [read₂]
    ring
  have hRu : ContDiffOn ℝ 2 (partialU E r) E := contDiffOn_partialU hR hE
  have hRuu : ContDiffOn ℝ 1 (partialU E (partialU E r)) E := contDiffOn_partialU hRu hE
  have hPu : ContDiffOn ℝ 2 (partialU E φ) E := contDiffOn_partialU hP hE
  have hLu : ContDiffOn ℝ 2 (partialU E L) E := contDiffOn_partialU hL hE
  have fRu := hU (hR.of_le (by norm_num)) hrHat
  have fPu := hU (hP.of_le (by norm_num)) hφHat
  have fRuu := hU (hRu.of_le (by norm_num)) fRu
  have fLu (q : ℝ × ℝ) (hq : q ∈ B) :
      partialU D LHat (q.1,F q.2) = partialU E L q := by
    let A := fun z : ℝ × ℝ => H z.2
    have hA : ContDiffOn ℝ 1 A E := hH.comp contDiffOn_snd hMap
    have hZero : partialU E A q = 0 := by
      have hd := (hH.differentiableOn (by norm_num) _ (hMap (hSub hq))).hasDerivWithinAt.hasFDerivWithinAt.comp q
        (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := E) (p := q)) hMap
      change HasFDerivWithinAt A _ E q at hd
      rw [partialU_eq_of_hasFDerivWithinAt hd (hE q (hSub hq))]
      simp
    have h := hU ((hL.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).sub hA) hLHat q hq
    change _ = partialU E (fun z => L z-A z) q at h
    rw [partialU_sub (hE q (hSub hq)) (hL.differentiableOn (by norm_num) _ (hSub hq))
      (hA.differentiableOn (by norm_num) _ (hSub hq)), hZero,sub_zero] at h
    exact h
  have hRhat : ContDiffOn ℝ 3 rHat D := hD.2.2.2.1.of_le (by norm_num)
  have hPhat := hD.2.2.2.2.1
  have hLhat : ContDiffOn ℝ 3 LHat D :=
    (hD.2.2.1.log (fun q hq => (hD.2.2.2.2.2.1 q hq).ne')).congr hLog
  have comm₂ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :=
    Calc.iterate_partialV_partialU_comm hD.2.1 hDense 2 (by exact hf)
  have comm₁ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
      EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
    fun _ hp => Calc.partialV_partialU_comm hD.2.1 hDense (hf.of_le (by norm_num)) hp
  have commRuv := comm₁ hRhat
  have commRuuV : EqOn (partialV D (partialU D (partialU D rHat)))
      (partialU D (partialU D (partialV D rHat))) D := by
    intro p hp
    have hrU : ContDiffOn ℝ 2 (partialU D rHat) D := contDiffOn_partialU hRhat hD.2.1
    rw [Calc.partialV_partialU_comm hD.2.1 hDense hrU hp]
    exact DoubleNull.partialU_congr commRuv hp
  intro q hq
  have hx := (C.mem_image hq).1
  refine ⟨hVV (hR.of_le (by norm_num)) hrHat q hq, ?_,
    (comm₂ hPhat hx).symm.trans (hVV hPu fPu q hq),
    (comm₁ hLhat hx).symm.trans (hV (hLu.of_le (by norm_num)) fLu q hq),
    (commRuuV hx).symm.trans (hV hRuu fRuu q hq),
    (comm₂ hRhat hx).symm.trans (hVV hRu fRu q hq),
    (comm₂ hLhat hx).symm.trans (hVV hLu fLu q hq)⟩
  rw [hrHat q hq, hVV (hP.of_le (by norm_num)) hφHat q hq]

end CriticalCollapse.Cond
