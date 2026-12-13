module

public import CriticalCollapse.Proofs.NonColl.FirstStripHighJetTransfer
public import CriticalCollapse.Proofs.CondRR_64_B2.FirstStripSideJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function DoubleNull Cond.FirstStripFrozen NCData Elem EpsChainB Rrx294
  RrChainB RrChainC FrontierSIDES GammaCe

/-- Proposition 6.2, M2 (L.2399 and L.2565). Read the C23 high
outgoing rows on their two strict sides in the original power chart.
The renormalizing function may be supplied by the smooth background
formula wherever it agrees with the cone anomaly on the label interval. -/
theorem firstStripHighRows_onPowerChart
    {c Λ eps uIn z N C : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    {Ω r φ : ℝ × ℝ → ℝ} {H : ℝ → ℝ}
    (hC : 0 ≤ C) (hm : 3 ≤ firstStripIndex c eps) (hmN : firstStripIndex c eps ≤ N) :
    let t := uEps eps
    let S := firstStrip c Λ uIn eps
    let a := (cEps c eps)^2
    let b := 1-a
    let m := firstStripIndex c eps
    let Q := firstStripPowerV c eps
    let σ := Q t
    let Vend := Q (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let E := conePowerAnomaly source m
    let χ := renormalizedV E Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := P '' S
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let i := invFunOn χ J
    let wHat := fun q : ℝ × ℝ => (q.1,i q.2)
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    let R := r ∘ w
    let L := fun q => Real.log (O q)-H q.2
    let Rhat := R ∘ wHat
    let Lhat := fun q => Real.log (O (wHat q)*Real.exp (-E (i q.2)))
    let uc := fun v : ℝ => inverseEpsilonCurve c Λ eps (negativePowerChart b⁻¹ v)
    z < σ → ContDiffOn ℝ 1 E J → (∀ v ∈ J, |E v| ≤ Real.log 2) →
    EqOn E H J → MapsTo Prod.snd T J →
    (∀ q ∈ T, q.2 ≠ σ → ContDiffAt ℝ 3 H q.2) →
    IsDoubleNullSolution 3 Λ T O R (φ ∘ w) →
    (∀ right : Bool,
      let G := if right then Ioi t else Iio t
      let Tside := P '' (S ∩ Prod.snd ⁻¹' G)
      let D := F '' Tside
      ∀ p ∈ Tside,
      let U := |p.1|
      let W := |χ p.2|
      |((partialV D)^[3] Rhat) (F p)| ≤
        C*(U^(3*a+4)+U^(a+2)*W^(m-2)*|uc p.2|^(-(1/2):ℝ)+W^(2*m-3)) ∧
      |((partialV D)^[3] Lhat) (F p)| ≤
        C*(U^(3*a+3)+W^(m-2)*|uc p.2|^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) ∧
      |((partialV D)^[4] Rhat) (F p)| ≤
        C*(U^(4*a+5)+U^(a+2)*W^(m-2)*|uc p.2|^(-(1/2):ℝ)+W^(m-3))) →
    ∀ p ∈ T, p.2 ≠ σ →
      let U := |p.1|
      let V := |p.2|
      let K := C * (2:ℝ)^(2*N)
      |dVh3 T H R p| ≤ K*(U^(3*a+4)+U^(a+2)*V^(m-2)*|uc p.2|^(-(1/2):ℝ)+V^(2*m-3)) ∧
      |dVh3 T H L p| ≤ K*(U^(3*a+3)+V^(m-2)*|uc p.2|^(-(1/2):ℝ)+V^(m-3)*U^(-(1/2):ℝ)) ∧
      |dVh4 T H R p| ≤ K*(U^(4*a+5)+U^(a+2)*V^(m-2)*|uc p.2|^(-(1/2):ℝ)+V^(m-3)) := by
  intro t S a b m Q σ Vend J E χ P T F w i wHat O R L Rhat Lhat uc
    hz hE hSmall hEH hMap hH hSol hRows p hp hpne
  have ht : t < 0 := uEps_neg he
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hX : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hQa : StrictMonoOn Q (Iio 0) := negativePowerLabel_strictMono (by linarith only [hm])
  have hQt : σ < Vend := hQa ht hX source.hab
  have hVend : Vend < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hX.ne) _)
  have hP (x : ℝ × ℝ) (hx : x ∈ S) : P x = (x.1,Q x.2) := by
    have hneg := hx.2.trans_lt hX
    refine Prod.ext rfl ?_
    change -(-x.2)^b = -|x.2|^(1/(2*m))
    have hxExp : 1/(2*m) = b := firstStripPower_exponent ha₁
    rw [hxExp,abs_of_neg hneg]
  let right := decide (σ < p.2)
  let G : Set (ℝ × ℝ) := Prod.snd ⁻¹' (if right then Ioi σ else Iio σ)
  let B := P '' (S ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t))
  let D := F '' B
  have hG : IsOpen G := by
    cases h : right
    · simpa [G,h] using (isOpen_Iio (a := σ)).preimage (continuous_snd (X := ℝ) (Y := ℝ))
    · simpa [G,h] using (isOpen_Ioi (a := σ)).preimage (continuous_snd (X := ℝ) (Y := ℝ))
  have hGt : p ∈ G := by
    by_cases h : σ < p.2
    · simp [G,right,h]
    · simpa [G,right,h] using
        (lt_of_le_of_ne (le_of_not_gt h) hpne)
  have hImage : B = T ∩ G := by
    have hMaps : MapsTo Prod.snd S (Iio (0:ℝ)) := fun _ hx => hx.2.trans_lt hX
    obtain ⟨hL,hR⟩ := Cond.mainNoncollapsing_outgoingImageSides hQa ht hMaps
    have hSet (A : Set (ℝ × ℝ)) (hAS : A ⊆ S) :
        P '' A = (fun x : ℝ × ℝ => (x.1,Q x.2)) '' A :=
      image_congr (fun x hx => hP x (hAS hx))
    have hT : T = (fun x : ℝ × ℝ => (x.1,Q x.2)) '' S := hSet S Subset.rfl
    cases h : right
    · simp only [B,G,h,Bool.false_eq_true,ite_false]
      rw [hSet _ inter_subset_left,hT]
      exact hL
    · simp only [B,G,h,ite_true]
      rw [hSet _ inter_subset_left,hT]
      exact hR
  have hpB : p ∈ B := hImage.symm ▸ ⟨hp,hGt⟩
  obtain ⟨hLhat,hRhat,_,hD,_⟩ :=
    Cond.rr64B2_firstStripSideJets hΛ he hIn ha₀ ha₁ source Ω r φ hz hE hMap hSol right false
  have hχ : ∀ v ∈ J, HasDerivWithinAt χ (Real.exp (H v)) J v := by
    intro v hv
    rw [← hEH hv]
    exact rrF1ChDef_hasDerivWithinAt hE.continuousOn hv
  have hMono : StrictMonoOn χ J := (rrF1ChDef_diffeomorphism (hz.trans hQt) 1 hE).strictMonoOn
  have hι (q : ℝ × ℝ) (hq : q ∈ T) : i (χ q.2) = q.2 :=
    hMono.injOn.leftInvOn_invFunOn (hMap hq)
  have hInv : ∀ q ∈ T, wHat (F q) = q := fun q hq =>
    Prod.ext rfl (hι q hq)
  have hLoad : EqOn (fun q : ℝ × ℝ => Lhat (F q)) L (T ∩ G) := by
    intro q hq
    change Real.log (O (wHat (F q))*Real.exp (-E (i (χ q.2)))) = Real.log (O q)-H q.2
    rw [hInv q hq.1, hι q hq.1,
      Real.log_mul (hSol.2.2.2.2.2.1 q hq.1).ne' (Real.exp_ne_zero _),Real.log_exp,hEH (hMap hq.1)]
    ring
  have hPhi : EqOn (fun q : ℝ × ℝ => Rhat (F q)) R (T ∩ G) :=
    fun q hq => congrArg R (hInv q hq.1)
  have hHs : ∀ q ∈ T ∩ G, ContDiffAt ℝ 3 H q.2 := by
    intro q hq
    cases h : right
    · exact hH q hq.1 (ne_of_lt (by simpa [G,h] using hq.2))
    · exact hH q hq.1 (ne_of_gt (by simpa [G,h] using hq.2))
  have hLS : ContDiffOn ℝ 3 L (T ∩ G) := by
    apply (hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')).mono inter_subset_left |>.sub
    intro q hq
    exact ((hHs q hq).comp q contDiffAt_snd).contDiffWithinAt
  have hmap : MapsTo F (T ∩ G) D := fun q hq => mem_image_of_mem F (hImage.symm ▸ hq)
  obtain ⟨hl,hh⟩ := rrF1ChDef_comparability hVend.le (hMap hp) hE.continuousOn hSmall
  obtain ⟨hr₃,hl₃,hr₄⟩ := hRows right p hpB
  exact firstStripHighJets_toPowerCarrier hG hSol.2.1 hD ⟨hp,hGt⟩
    (hMap.mono inter_subset_left Subset.rfl) hχ hmap hHs hRhat hLhat
    ((hSol.2.2.2.1.of_le (by norm_num : (3:WithTop ℕ∞) ≤ 4)).mono inter_subset_left)
    hLS hPhi hLoad hm hmN hC hl hh hr₃ hl₃ hr₄

end CriticalCollapse.NonColl
