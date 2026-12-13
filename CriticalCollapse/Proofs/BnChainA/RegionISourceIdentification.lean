module

public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.MiscBGB.PhysicalSolution
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 Elem NCData MiscBGB Gcc258 CentreExt B0x287 Rrx294

/-- Graph node BNASM-B2. The paper-chart
background and the selected RR-63 background agree throughout the
negative triangle by their common normalized centre datum. -/
theorem bnasm_regionI_background_agreement {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ)
    (hCentre : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ) :
    ∀ p ∈ b0D uIn, Ω p = bgSourceLapse hn hΛ uIn p ∧
      r p = bgSourceRadius hn hΛ uIn p ∧ φ p = bgSourceScalar hn hΛ uIn p := by
  obtain ⟨hRef,hDatum,_,_,_⟩ := bgSource_solution hn hΛ uIn hu
  intro p hp
  have hTriangle : centreTriangle p.1 p.2 ⊆ b0D uIn := fun q hq =>
    ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.trans_lt hp.2.2⟩
  have hInterior {W R F : ℝ × ℝ → ℝ}
      (hd : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) W R F)
      (q : ℝ × ℝ) (hq : q ∈ b0D uIn) (hlt : q.1 < q.2) : 0 < R q :=
    lt_of_le_of_ne (hd.1 q hq).1 (fun he => hlt.ne ((hd.1 q hq).2.mp he.symm))
  have hDiagonal {W R F : ℝ × ℝ → ℝ}
      (hd : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) W R F)
      (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      R (t,t) = 0 ∧ partialV (b0D uIn) R (t,t) = 1/2 ∧
        W (t,t) = 1 ∧ F (t,t) = phiCenterLog (b0c n) t := by
    have hm := hTriangle (show (t,t) ∈ centreTriangle p.1 p.2 from ⟨ht.1,le_rfl,ht.2⟩)
    have he := hd.2 (t,t) hm rfl
    exact ⟨(hd.1 (t,t) hm).2.mpr rfl,he.1,he.2.2.2.2.1,he.2.1⟩
  exact gtContC_compareAt hΛ hSol (hRef 3 (by norm_num)) hp.2.1 hTriangle hTriangle
    (hInterior hCentre) (hInterior hDatum) (hDiagonal hCentre) (hDiagonal hDatum)

/-- Graph node BNASM-B2 and BNASM-C0
(L.69–71), Region-I input. The closed reference has the exact
Definition 6.1 outgoing radius and scalar of the given background.
Its positive radius slope and lapse estimate hold on the whole strip. -/
theorem bnasm_regionI_definition6_reference {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C U e : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧ 0 < e ∧ e ≤ 1/16 ∧
    ∀ uIn < 0, |uIn| ≤ U → ∀ ε ∈ Ioo 0 e, uIn < uEps ε →
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let a := uEps ε
    let vCut := vCurveEps (b0c n) Λ ε a
    let ce := cEps (b0c n) ε
    let G := regionIEps uIn a (b0c n) Λ ε
    a < vCut ∧ vCut < b0vC n Λ a ∧ b0vC n Λ a < 0 ∧
    uIn < vCurveEps (b0c n) Λ ε uIn ∧
    ∃ W R P : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G W R P ∧
      HasCenterData G (phiCenterLog ce) W R P ∧
      (∀ v ∈ Icc a vCut, R (a,v) = r (a,b0Vchart n v) ∧
        P (a,v) = (1-ε)*φ (a,b0Vchart n v)) ∧
      ∀ p ∈ G, (1/4 : ℝ) ≤ partialV G R p ∧
        W p ≤ C*(|p.1|/|p.2|)^(ce^2) := by
  obtain ⟨C,hC,UR,hUR,eR,heR,_,reference⟩ := RrChainA.r63b3_source hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,seam⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨_,_,K,hK,curveCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let UB := bgSourceCutoff hn hΛ
  let UC := 1/(2*K+1)
  have hUC : 0 < UC := by dsimp [UC]; positivity
  have hUC1 : UC ≤ 1 := by
    dsimp only [UC]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  refine ⟨C,min UB (min (min UR US) UC),min eR eS,hC,
    lt_min (bgSourceCutoff_pos hn hΛ) (lt_min (lt_min hUR hUS) hUC),
    ((min_le_right _ _).trans (min_le_right _ _)).trans hUC1,lt_min heR heS,
    (min_le_right _ _).trans heS16,?_⟩
  intro uIn huIn hu ε he hIn Ω r φ hSol hCentre a vCut ce G
  have hub : uIn ∈ Ico (-UB) 0 := by
    refine ⟨?_,huIn⟩
    have hb := hu.trans (min_le_left UB (min (min UR US) UC))
    rw [abs_of_neg huIn] at hb
    linarith
  have hu' := (hu.trans (min_le_right UB _)).trans (min_le_left (min UR US) UC)
  have huC := (hu.trans (min_le_right UB _)).trans (min_le_right (min UR US) UC)
  have hε16 := (he.2.le.trans (min_le_right eR eS)).trans heS16
  obtain ⟨hWidth,hCut,hNeg,_,_⟩ := seam uIn huIn (hu'.trans (min_le_right UR US))
    ε he.1 (he.2.le.trans (min_le_right eR eS)) hIn
  have hc := b0c_sq_eq n hn
  have hce : cEps (b0c n) ε ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (hε16.trans_lt (by norm_num)).ne') (b0Par_c_pos n hn).ne'
  have hPow : |uIn|^((cEps (b0c n) ε)^2+1) ≤ |uIn| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr huIn.ne) (huC.trans hUC1)
      (show (1:ℝ) ≤ (cEps (b0c n) ε)^2+1 by linarith only [sq_nonneg (cEps (b0c n) ε)])
  have hKCut : K*UC < 1 := by
    dsimp only [UC]
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have hSmall := (mul_le_mul ((curveCoeff (b0c n) ε hc he.1.le hε16).2)
    (hPow.trans huC) (Real.rpow_nonneg (abs_nonneg _) _) hK.le).trans_lt hKCut
  have hWidthIn := (RrChainA.r63b3_mixedData_le_regionIEps
    (le_refl uIn) huIn hΛ hce hSmall).1
  have hc0 : b0c n ≠ 0 :=
    (b0Par_c_pos n hn).ne'
  obtain ⟨W,R,P,hs,hd,hOut,hRows⟩ := reference (b0c n) hc uIn huIn
    (hu'.trans (min_le_left UR US)) ε he.1 (he.2.trans_le (min_le_left eR eS)) hIn
  have hEq := bnasm_regionI_background_agreement hn hΛ hub hSol hCentre
  refine ⟨hWidth,hCut,hNeg,hWidthIn,W,R,P,hs,hd,?_,?_⟩
  · intro v hv
    have hvG : (a,v) ∈ G := ⟨hIn.le,le_rfl,hv⟩
    have hvD : (a,v) ∈ b0D uIn := ⟨hIn.le,hv.1,hv.2.trans_lt (hCut.trans hNeg)⟩
    have hr := hEq (a,v) hvD
    have ht := hOut v hvG
    refine ⟨ht.1.trans hr.2.1.symm,?_⟩
    have hScalar : P (a,v) = (1-ε)*bgSourceScalar hn hΛ uIn (a,v) := by
      simpa only [div_self hc0,one_mul] using ht.2
    exact hScalar.trans (congrArg (fun x => (1-ε)*x) hr.2.2.symm)
  · intro p hp
    rcases hRows p hp with ⟨_,_,_,hv,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_,_⟩
    exact ⟨hv,hl⟩

end CriticalCollapse.BnChainA
