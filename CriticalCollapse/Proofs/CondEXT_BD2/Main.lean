module

public import CriticalCollapse.Proofs.Skel.EXT_C1
public import CriticalCollapse.Proofs.Skel.EXT_D2
public import CriticalCollapse.Proofs.Skel.EXT_BD2
import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.CondEXT_BD2.TerminalTrace
import CriticalCollapse.Proofs.CondEXT_BD2.SlopeTransport
import CriticalCollapse.Proofs.CondEXT_BD2.SizeRecovery
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.Remainder.B3PrescribedSource
import CriticalCollapse.Proofs.Remainder.Bd2Spacetime
import CriticalCollapse.Proofs.Remainder.BondiRestriction
import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData Remainder Rrx294 P66ExtA
open scoped Topology

set_option linter.unusedVariables false in
/-- EXTE-CLOSE §§5.2–5.3, at the two actual radial images of each shared label.
The target provides the pointwise C1 and D2 outputs among its geometric premises.
The terminal lapse trace gives the absolute outgoing slope needed to convert
the second scalar derivatives in the part of the rectangle where the loss
weight is small. -/
theorem EXT_BD2_of_skel (h_EXT_C1 : Skel.EXT_C1) (h_EXT_D2 : Skel.EXT_D2) :
    Skel.EXT_BD2 := by
  unfold Skel.EXT_BD2
  intro n hn Λ hΛ c q α β κ η hη CE hCE CS hCS CBoot hBoot C1 hC1 D2 hD2 CB hCB A κJ κ₁
  have hq : 0 ≤ q := sq_nonneg _
  have hα : α ≤ 2 := by linarith only [hη.1,hη.2]
  have hβ : 1 ≤ β := by dsimp only [β]; linarith
  have hηβ : η ≤ β := by
    have hh : 2 - α < 1 := (b0Par_two_sub_alpha n hn).2.2
    linarith only [hh,hβ,hη.2]
  let U := min (1/16 : ℝ) (1 / (2*CS^2))
  have hCSpos : 0 < CS := zero_lt_one.trans_le hCS
  have hU : 0 < U := lt_min (by norm_num) (by positivity)
  have hU1 : U ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let T := 1+CS+CB+CB*CS
  let M := T^2+|Λ| * T/2+4*D2
  let R2 := M*T+T^3
  let F2 := CB*T^2+CB*R2
  let S := T+R2+F2
  have hT : 0 < T := by dsimp [T]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR2 : 0 ≤ R2 := by dsimp [R2]; positivity
  have hF2 : 0 ≤ F2 := by dsimp [F2]; positivity
  have hTS : T ≤ S := by dsimp [S]; linarith
  have hS : 0 < S := hT.trans_le hTS
  have hCST : CS ≤ T := by dsimp [T]; nlinarith only [hCB,mul_pos hCB hCSpos]
  have hCBT : CB ≤ T := by dsimp [T]; nlinarith only [hCS,mul_pos hCB hCSpos]
  have hProdT : CB*CS ≤ T := by dsimp [T]; linarith only [hCS,hCB]
  obtain ⟨C,hC,H⟩ := extBd2_from_physical_estimates (S := S) (DC := C1) (DB := max C1 CBoot)
    (DD := D2) hS hC1.le (hBoot.le.trans (le_max_right _ _)) hD2.le hΛ.le hq hα hη.1.le
  let B := C+2*CB+2*C1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,hU,hU1,B,hB,?_⟩
  intro a₀ ha₀ V₀ hV₀ Ω r φ DB D hDB hD W Wflat r₀ rIn hrIn a ha hMatch ε hε b old γ χ VEnd V I K Q XL
    hab hb hW hSub hVz D₂ Ω₂ r₂ φ₂ hD₂ hI₂ XB dev hDev dV dU ω ωE hSize hC1Diff hD2Diff
    L R RE J JE Z ZE γB γE g gE Φ ΦE N NE hBondi loss hLoss u hu v hv
  let ΩE := dev.lapse
  let rE := dev.radius
  let φE := dev.scalar
  have ha1 : -1 ≤ a := (neg_le_neg hU1).trans (ha₀.1.trans ha.1)
  have hbU : |b| < U := by rw [abs_of_neg hb]; linarith only [ha₀.1,ha.1,hab]
  have hε₄ : ε ≤ 1/4 := by
    by_contra! hBad
    have hpow : (2 : ℝ)^(-4 : ℝ) ≤ |b| := by
      change _ ≤ |uEps ε|
      rw [abs_uEps]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4) hBad.le
      norm_num at hd
      simpa only [one_div] using neg_le_neg hd
    have hex : (2 : ℝ)^(-4 : ℝ) = 1/16 := by rw [Real.rpow_neg (by norm_num),Real.rpow_ofNat]; norm_num
    rw [hex] at hpow
    exact (not_le.mpr (hbU.trans_le (min_le_left _ _))) hpow
  have hsmall : 2 * CS^2 * |b| ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 2*CS^2 by positivity)).1
      ((le_of_lt hbU).trans (min_le_right _ _))
    linarith only [hh]
  have hQD : Q ⊆ D := fun _ hp => (hSub hp).1
  have hQK : Q ⊆ K := fun _ hp => (hSub hp).2
  have hDDB : D ⊆ DB := by
    intro z hz
    exact ⟨hz.1.1, hz.1.2,
      (b0Vchart_neg (n := n) hz.1.2).le.trans hz.2.1, hz.2.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have hSQ := Model2.isDoubleNullSolution_mono hD hQD hQ
  have hEQ := Model2.isDoubleNullSolution_mono hDev hQK hQ
  have eV {S₁ : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hQS : Q ⊆ S₁)
      (hf : ContDiffOn ℝ 1 f S₁) : EqOn (partialV Q f) (partialV S₁ f) Q :=
    fun p hp => Model2.partialV_subset hQS hQ hp (hf.differentiableOn one_ne_zero _ (hQS hp))
  have eU {S₁ : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hQS : Q ⊆ S₁)
      (hf : ContDiffOn ℝ 1 f S₁) : EqOn (partialU Q f) (partialU S₁ f) Q :=
    fun p hp => Model2.partialU_subset hQS hQ hp (hf.differentiableOn one_ne_zero _ (hQS hp))
  have erV := eV hQD (hD.2.2.2.1.of_le (by norm_num))
  have erVE := eV hQK (hDev.2.2.2.1.of_le (by norm_num))
  have eω := eV hQD ((hD.2.2.1.of_le (by norm_num)).log (fun p hp => (hD.2.2.2.2.2.1 p hp).ne'))
  have eωE := eV hQK ((hDev.2.2.1.of_le (by norm_num)).log
    (fun p hp => (hDev.2.2.2.2.2.1 p hp).ne'))
  have hxQ (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have rvExp : q+2 = β+1 := by dsimp only [β]; ring
  have oExp : q = β-1 := by dsimp only [β]; ring
  have sizeBg (p : ℝ × ℝ) (hp : p ∈ Q) :
      |p.1|/CS ≤ r p ∧ r p ≤ CS*|p.1| ∧ |p.1|^q/CS ≤ Ω p ∧ Ω p ≤ CS*|p.1|^q ∧
      |p.1|^(β+1)/CS ≤ partialV Q r p ∧ partialV Q r p ≤ CS*|p.1|^(β+1) := by
    simpa only [erV hp, ← rvExp] using (hSize p hp).1
  have sizePert (p : ℝ × ℝ) (hp : p ∈ Q) :
      |p.1|/CS ≤ rE p ∧ rE p ≤ CS*|p.1| ∧ |p.1|^q/CS ≤ ΩE p ∧ ΩE p ≤ CS*|p.1|^q ∧
      |p.1|^(β+1)/CS ≤ partialV Q rE p ∧ partialV Q rE p ≤ CS*|p.1|^(β+1) := by
    rw [erVE hp, ← rvExp]
    exact (hSize p hp).2.1
  have positive {R : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ Q)
      (hr : |p.1|/CS ≤ R p) (hv : |p.1|^(β+1)/CS ≤ partialV Q R p) :
      0 < R p ∧ 0 < partialV Q R p :=
    ⟨(div_pos (hxQ p hp) hCSpos).trans_le hr,
      (div_pos (Real.rpow_pos_of_pos (hxQ p hp) _) hCSpos).trans_le hv⟩
  have posBg (p : ℝ × ℝ) (hp : p ∈ Q) := positive hp (sizeBg p hp).1 (sizeBg p hp).2.2.2.2.1
  have posPert (p : ℝ × ℝ) (hp : p ∈ Q) := positive hp (sizePert p hp).1 (sizePert p hp).2.2.2.2.1
  let shift := -ε*q*(2-ε)*Real.log |b|
  have hWV₀ : W < V₀ := by
    have hκ₁ : κ₁ ≤ 1 := by
      dsimp only [κ₁]
      have hp := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) (-(q+2))
      have hple := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 4)
        (show -(q+2) ≤ 0 by linarith)
      exact (mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) _) hp).trans (by simpa using hple)
    have hh : κ₁*V₀ ≤ V₀ := by simpa using mul_le_mul_of_nonneg_right hκ₁ hV₀.1.le
    change min (κ₁*V₀/2) V₀ < V₀
    exact (min_le_left _ _).trans_lt (by linarith only [hh,hV₀.1])
  have hlo : b0Vchart n (vCurveEps c Λ ε b) < 0 := by
    apply b0Vchart_neg
    apply vCurveEps_neg c Λ ε b hΛ _ hb
    apply mul_ne_zero (by linarith : (1-ε) ≠ 0)
    have hc : (7:ℝ)/8 ≤ q := (b0Par_c_sq_mem n hn).1.1
    exact fun h => by change c = 0 at h; dsimp only [q] at hc; rw [h] at hc; norm_num at hc
  have hOldNhds (w : ℝ) (hw : w ∈ L) :
      old ∈ 𝓝 w ∧ BondiConv2.fixedUSlice DB b ∈ 𝓝 w := by
    have hlb := b0Vchart_neg (n := n) hb
    have hwV := hw.2.trans_lt hWV₀
    refine ⟨Filter.mem_of_superset (Ioo_mem_nhds (hlo.trans_le hw.1) hwV) Ioo_subset_Icc_self, ?_⟩
    exact Filter.mem_of_superset (Ioo_mem_nhds (hlb.trans_le hw.1) hwV)
      (fun t ht => ⟨ha.1.trans hab.le,hb,ht.1.le,ht.2.le⟩)
  have hTrace (w : ℝ) (hw : w ∈ L) :
      ΩE (b,w) = Real.exp (shift + Real.log (Ω (b,V w))) := by
    have hp : (b,w) ∈ Q := ⟨⟨hab.le,le_rfl⟩,hw⟩
    have hdata : (b,w) ∈ dataR a b 0 VEnd := Or.inl ⟨rfl,(hQK hp).2⟩
    simpa [rectangleDatum, XL, ΩE, shift] using dev.data.1 hdata
  have hδωQ (p : ℝ × ℝ) (hp : p ∈ Q) :
      |partialV Q ωE p - partialV Q ω p| ≤ D2*ε*|p.1|^(β-η) := by
    have h := (hD2Diff p hp).1
    change |partialV K ωE p - partialV D ω p| ≤ _ at h
    rw [eω hp,eωE hp]
    rw [show β-η = -η+β by ring, Real.rpow_add (hxQ p hp)]
    exact h.trans_eq (by ring)
  -- Recover the terminal background slope from the prescribed trace and the D2 difference.
  have hterm := exterior_terminal_logSlope (a := a) (W := W) (q := q) (S := CS)
    (E := D2*ε*|b|^(β-η)) (shift := shift) hab hW.1 hε.1 hε₄ hq hCSpos hsmall
    (mul_nonneg (mul_nonneg hD2.le hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _))
    (hQD.trans hDDB) hDB hSQ hEQ hOldNhds
    (fun w hw => ⟨(sizeBg (b,w) ⟨⟨hab.le,le_rfl⟩,hw⟩).2.2.1,
      (posBg (b,w) ⟨⟨hab.le,le_rfl⟩,hw⟩).2,
      by simpa only [rvExp] using (sizeBg (b,w) ⟨⟨hab.le,le_rfl⟩,hw⟩).2.2.2.2.2⟩)
    hTrace (fun w hw => hδωQ (b,w) ⟨⟨hab.le,le_rfl⟩,hw⟩)
  have hBrBg := exterior_bondi_domain_restriction hab hW.1 hQD Ω r φ hD
    (fun p hp => (posBg p hp).2)
  have hBrPert := exterior_bondi_domain_restriction hab hW.1 hQK ΩE rE φE hDev
    (fun p hp => (posPert p hp).2)
  have firstBg := exterior_firstSize_from_bondi (β := β) hΛ.le hab hb hW.1 hCSpos hCB.le hSQ
    (fun p hp => ⟨(posBg p hp).1,(posBg p hp).2,(sizeBg p hp).2.2.2.2.2⟩) (by
      intro z hz R' J' Z' Φ' N' g' y hy
      obtain ⟨_,_,_,_,hB⟩ := (hBondi z hz).1
      have h := hB y hy
      have he := hBrBg z hz y hy
      refine ⟨?_,?_,?_⟩
      · have hd := h.2.2.2.2.2.1 1 (by norm_num)
        simpa only [iteratedDerivWithin_one,pow_one] using hd
      · exact (congrArg abs he.2.2.2.1).trans_le h.2.2.2.2.2.2.1
      · exact (congrArg abs he.2.1).trans_le h.2.2.2.1)
  have firstPert := exterior_firstSize_from_bondi (β := β) hΛ.le hab hb hW.1 hCSpos hCB.le hEQ
    (fun p hp => ⟨(posPert p hp).1,(posPert p hp).2,(sizePert p hp).2.2.2.2.2⟩) (by
      intro z hz R' J' Z' Φ' N' g' y hy
      obtain ⟨_,_,_,_,hB⟩ := (hBondi z hz).2
      have h := hB y hy
      have he := hBrPert z hz y hy
      refine ⟨?_,?_,?_⟩
      · have hd := h.2.2.2.2.2.1 1 (by norm_num)
        simpa only [iteratedDerivWithin_one,pow_one] using hd
      · exact (congrArg abs he.2.2.2.1).trans_le h.2.2.2.2.2.2.1
      · exact (congrArg abs he.2.1).trans_le h.2.2.2.1)
  have boundFirst {Ω' f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
      (h : |partialV Q f p| ≤ (CB*CS)*|p.1|^β ∧ |partialU Q f p| ≤ CB/|p.1| ∧
        |Ω' p| ≤ CS*|p.1|^q) :
      |partialU Q f p| ≤ T/|p.1| ∧ |partialV Q f p| ≤ T*|p.1|^β ∧
        |Ω' p| ≤ T*|p.1|^(β-1) := by
    refine ⟨h.2.1.trans (div_le_div_of_nonneg_right hCBT (abs_nonneg _)),
      h.1.trans (mul_le_mul_of_nonneg_right hProdT (Real.rpow_nonneg (abs_nonneg _) _)),?_⟩
    rw [← oExp]
    exact h.2.2.trans (mul_le_mul_of_nonneg_right hCST (Real.rpow_nonneg (abs_nonneg _) _))
  have slopeBg : ∀ p ∈ Q, |partialV Q ω p| ≤
      (T^2 + |Λ| * T/2 + D2*ε*|p.1|^(-η))*|p.1|^β :=
    exterior_logSlope_transport hb hβ hηβ hε.1.le hT.le hD2.le hSQ
      (fun p hp => boundFirst ⟨(firstBg p hp).1,(firstBg p hp).2.1,
        by rw [abs_of_pos (hSQ.2.2.2.2.2.1 p hp)]; exact (sizeBg p hp).2.2.2.1⟩)
      hterm
  have slopeBoth (p : ℝ × ℝ) (hp : p ∈ Q) (hw : ε*|p.1|^(-η) ≤ 2) :
      |partialV Q ω p| ≤ M*|p.1|^β ∧ |partialV Q ωE p| ≤ M*|p.1|^β := by
    have hpow := Real.rpow_nonneg (abs_nonneg p.1) β
    have he : D2*ε*|p.1|^(β-η) = D2*(ε*|p.1|^(-η))*|p.1|^β := by
      rw [show β-η = -η+β by ring,Real.rpow_add (hxQ p hp)]
      ring
    have hbg := slopeBg p hp
    have hpert := calc
      |partialV Q ωE p| ≤ |partialV Q ωE p - partialV Q ω p| + |partialV Q ω p| := by
        simpa only [sub_add_cancel] using abs_add_le (partialV Q ωE p - partialV Q ω p) (partialV Q ω p)
      _ ≤ D2*ε*|p.1|^(β-η) + _ := add_le_add (hδωQ p hp) hbg
      _ = (T^2+|Λ| * T/2+2*D2*(ε*|p.1|^(-η)))*|p.1|^β := by rw [he]; ring
    exact ⟨hbg.trans (mul_le_mul_of_nonneg_right (by
      dsimp [M]; nlinarith only [mul_le_mul_of_nonneg_left hw hD2.le,hD2]) hpow),
      hpert.trans (mul_le_mul_of_nonneg_right (by
        dsimp [M]; nlinarith only [mul_le_mul_of_nonneg_left hw hD2.le]) hpow)⟩
  have sizeR2 {O A F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
      (hSol : IsDoubleNullSolution 3 Λ Q O A F) (hp : p ∈ Q)
      (hPos : 0 < A p ∧ 0 < partialV Q A p)
      (hR : A p ≤ CS*|p.1|) (hV : partialV Q A p ≤ CS*|p.1|^(β+1))
      (hF : |partialV Q F p| ≤ (CB*CS)*|p.1|^β)
      (hω : |partialV Q (fun z => Real.log (O z)) p| ≤ M*|p.1|^β) :
      |partialV Q (partialV Q A) p| ≤ R2*|p.1|^(2*β+1) := by
    apply exterior_radiusVV_size hSol hp (hxQ p hp) hT.le hM hω
    · rw [abs_of_pos hPos.2]
      exact hV.trans (mul_le_mul_of_nonneg_right hCST (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [abs_of_pos hPos.1]
      exact hR.trans (mul_le_mul_of_nonneg_right hCST (abs_nonneg _))
    · exact hF.trans (mul_le_mul_of_nonneg_right hProdT (Real.rpow_nonneg (abs_nonneg _) _))
  have secondBg (p : ℝ × ℝ) (hp : p ∈ Q) (hw : ε*|p.1|^(-η) ≤ 2) :
      |partialV Q (partialV Q r) p| ≤ R2*|p.1|^(2*β+1) ∧
      |partialV Q (partialV Q φ) p| ≤ F2*|p.1|^(2*β) := by
    have hRR := sizeR2 hSQ hp (posBg p hp) (sizeBg p hp).2.1 (sizeBg p hp).2.2.2.2.2
      (firstBg p hp).1 (slopeBoth p hp hw).1
    refine ⟨hRR,?_⟩
    obtain ⟨i,j⟩ := p
    have hs := (hBondi i hp.1).1.2.2.2.2 j hp.2
    refine exterior_scalarVV_size (β := β) hΛ.le hab hb hW.1 hT.le hCB.le hR2 hSQ
      posBg i hp.1 j hp.2 ?_ hRR ?_ (hs.2.2.2.2.2.1 2 (by norm_num))
    · rw [abs_of_pos (posBg _ hp).2]
      exact (sizeBg _ hp).2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_right hCST (Real.rpow_nonneg (abs_nonneg _) _))
    · simpa only [iteratedDerivWithin_one,pow_one] using hs.2.2.2.2.2.1 1 (by norm_num)
  have secondPert (p : ℝ × ℝ) (hp : p ∈ Q) (hw : ε*|p.1|^(-η) ≤ 2) :
      |partialV Q (partialV Q rE) p| ≤ R2*|p.1|^(2*β+1) ∧
      |partialV Q (partialV Q φE) p| ≤ F2*|p.1|^(2*β) := by
    have hRR := sizeR2 hEQ hp (posPert p hp) (sizePert p hp).2.1 (sizePert p hp).2.2.2.2.2
      (firstPert p hp).1 (slopeBoth p hp hw).2
    refine ⟨hRR,?_⟩
    obtain ⟨i,j⟩ := p
    have hs := (hBondi i hp.1).2.2.2.2.2 j hp.2
    refine exterior_scalarVV_size (β := β) hΛ.le hab hb hW.1 hT.le hCB.le hR2 hEQ
      posPert i hp.1 j hp.2 ?_ hRR ?_ (hs.2.2.2.2.2.1 2 (by norm_num))
    · rw [abs_of_pos (posPert _ hp).2]
      exact (sizePert _ hp).2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_right hCST (Real.rpow_nonneg (abs_nonneg _) _))
    · simpa only [iteratedDerivWithin_one,pow_one] using hs.2.2.2.2.2.1 1 (by norm_num)
  have hu0 := hu.2.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [ha1,hu.1]
  have hηloss : η ≤ loss := by rcases hLoss with rfl | rfl <;> linarith only [hη.1]
  have hBC : C ≤ B := by dsimp [B]; linarith only [hCB,hC1]
  have wider (e : ℝ) : C*ε*|u|^e ≤ B*ε*|u|^e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε.1.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  -- For small weights the physical-jet estimate applies on a closed subrectangle.
  by_cases hw : ε*|u|^(-η) ≤ 1
  · obtain ⟨d,hd,hud,hwAll⟩ := exterior_clip_loss_weight hab hb hu hε.1.le hη.1.le hw
    let P := exteriorRectangle a d W
    have hPsub : P ⊆ Q := prod_mono (Icc_subset_Icc le_rfl hd.2) Subset.rfl
    have hP : UniqueDiffOn ℝ P := (uniqueDiffOn_Icc hd.1).prod (uniqueDiffOn_Icc hW.1)
    have hPS := Model2.isDoubleNullSolution_mono hSQ hPsub hP
    have hPE := Model2.isDoubleNullSolution_mono hEQ hPsub hP
    have eqU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Q) :
        EqOn (partialU P f) (partialU Q f) P :=
      fun p hp => Model2.partialU_subset hPsub hP hp (hf.differentiableOn one_ne_zero _ (hPsub hp))
    have eqV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Q) :
        EqOn (partialV P f) (partialV Q f) P :=
      fun p hp => Model2.partialV_subset hPsub hP hp (hf.differentiableOn one_ne_zero _ (hPsub hp))
    have eqVV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f Q) :
        EqOn (partialV P (partialV P f)) (partialV Q (partialV Q f)) P :=
      exterior_iterate_partialV_subset hPsub hP hQ hf 2 le_rfl
    have eRP := eqV (hSQ.2.2.2.1.of_le (by norm_num))
    have eREP := eqV (hEQ.2.2.2.1.of_le (by norm_num))
    have eFP := eqV (hSQ.2.2.2.2.1.of_le (by norm_num))
    have eFEP := eqV (hEQ.2.2.2.2.1.of_le (by norm_num))
    have eURP := eqU (hSQ.2.2.2.1.of_le (by norm_num))
    have eUREP := eqU (hEQ.2.2.2.1.of_le (by norm_num))
    have eUFP := eqU (hSQ.2.2.2.2.1.of_le (by norm_num))
    have eUFEP := eqU (hEQ.2.2.2.2.1.of_le (by norm_num))
    have eRRP := eqVV (hSQ.2.2.2.1.of_le (by norm_num))
    have eRREP := eqVV (hEQ.2.2.2.1.of_le (by norm_num))
    have eFFP := eqVV (hSQ.2.2.2.2.1.of_le (by norm_num))
    have eFFEP := eqVV (hEQ.2.2.2.2.1.of_le (by norm_num))
    have eOP := eqV ((hSQ.2.2.1.of_le (by norm_num)).log (fun p hp => (hSQ.2.2.2.2.2.1 p hp).ne'))
    have eOEP := eqV ((hEQ.2.2.1.of_le (by norm_num)).log (fun p hp => (hEQ.2.2.2.2.2.1 p hp).ne'))
    have absolute {O A F : ℝ × ℝ → ℝ}
        (sol : IsDoubleNullSolution 3 Λ Q O A F)
        (size : ∀ p ∈ Q, |p.1|/CS ≤ A p ∧ A p ≤ CS*|p.1| ∧ |p.1|^q/CS ≤ O p ∧
          O p ≤ CS*|p.1|^q ∧ |p.1|^(β+1)/CS ≤ partialV Q A p ∧
          partialV Q A p ≤ CS*|p.1|^(β+1))
        (first : ∀ p ∈ Q, |partialV Q F p| ≤ (CB*CS)*|p.1|^β ∧
          |partialU Q F p| ≤ CB/|p.1| ∧ |partialU Q A p| ≤ CB/2)
        (second : ∀ p ∈ Q, ε*|p.1|^(-η) ≤ 2 →
          |partialV Q (partialV Q A) p| ≤ R2*|p.1|^(2*β+1) ∧
          |partialV Q (partialV Q F) p| ≤ F2*|p.1|^(2*β)) :
        ∀ p ∈ P,
          |p.1|/S ≤ A p ∧ |A p| ≤ S*|p.1| ∧
          |p.1|^(q+2)/S ≤ partialV P A p ∧ |partialV P A p| ≤ S*|p.1|^(q+2) ∧
          |partialV P (partialV P A) p| ≤ S*|p.1|^(2*(q+1)+1) ∧
          |O p| ≤ S*|p.1|^q ∧ |partialV P F p| ≤ S*|p.1|^(q+1) ∧
          |partialV P (partialV P F) p| ≤ S*|p.1|^(2*(q+1)) ∧
          |partialU P F p| ≤ S/|p.1| ∧ |partialU P A p| ≤ S := by
      intro p hp
      have hpQ := hPsub hp
      obtain ⟨hRlo,hRhi,_,hOhi,hVlo,hVhi⟩ := size p hpQ
      obtain ⟨hFv,hFu,hRu⟩ := first p hpQ
      obtain ⟨hR2bound,hF2bound⟩ := second p hpQ (hwAll _ hp.1)
      rw [eqV (sol.2.2.2.1.of_le (by norm_num)) hp,eqV (sol.2.2.2.2.1.of_le (by norm_num)) hp,
        eqU (sol.2.2.2.1.of_le (by norm_num)) hp,eqU (sol.2.2.2.2.1.of_le (by norm_num)) hp,
        eqVV (sol.2.2.2.1.of_le (by norm_num)) hp,eqVV (sol.2.2.2.2.1.of_le (by norm_num)) hp,
        abs_of_pos (positive hpQ hRlo hVlo).2,
        abs_of_pos (sol.2.2.2.2.2.1 p hpQ),abs_of_nonneg ((div_nonneg (abs_nonneg _) hCSpos.le).trans hRlo),rvExp]
      have hCSS := hCST.trans hTS
      have hCBS := hCBT.trans hTS
      have hRS : R2 ≤ S := by dsimp [S]; linarith only [hT,hF2]
      have hFS : F2 ≤ S := by dsimp [S]; linarith only [hT,hR2]
      have widen' {y k e : ℝ} (h : y ≤ k*|p.1|^e) (hk : k ≤ S) : y ≤ S*|p.1|^e :=
        h.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (abs_nonneg _) _))
      refine ⟨(div_le_div_of_nonneg_left (abs_nonneg _) hCSpos hCSS).trans hRlo,
        hRhi.trans (mul_le_mul_of_nonneg_right hCSS (abs_nonneg _)),
        (div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _) hCSpos hCSS).trans hVlo,
        widen' hVhi hCSS,widen' hR2bound hRS,widen' hOhi hCSS,widen' hFv (hProdT.trans hTS),
        widen' hF2bound hFS,hFu.trans (div_le_div_of_nonneg_right hCBS (abs_nonneg _)),
        hRu.trans (by linarith only [hCB,hCBS])⟩
    have hFirstP (p : ℝ × ℝ) (hp : p ∈ P) :
        |rE p-r p| ≤ C1*ε*|p.1|^(q+2-η) ∧
        |partialU P rE p-partialU P r p| ≤ C1*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
        |partialU P φE p-(1-ε)*partialU P φ p| ≤ C1*ε*|p.1|^(1-α-η) ∧
        |partialV P φE p-(1-ε)*partialV P φ p| ≤ C1*ε*|p.1|^(q+1-η) := by
      have hpQ := hPsub hp
      rw [eURP hp,eUREP hp,eUFP hp,eUFEP hp,eFP hp,eFEP hp,
        eU hQD (hD.2.2.2.1.of_le (by norm_num)) hpQ,
        eU hQK (hDev.2.2.2.1.of_le (by norm_num)) hpQ,
        eU hQD (hD.2.2.2.2.1.of_le (by norm_num)) hpQ,
        eU hQK (hDev.2.2.2.2.1.of_le (by norm_num)) hpQ,
        eV hQD (hD.2.2.2.2.1.of_le (by norm_num)) hpQ,
        eV hQK (hDev.2.2.2.2.1.of_le (by norm_num)) hpQ]
      exact hC1Diff p hpQ
    have hBootP (p : ℝ × ℝ) (hp : p ∈ P) :
        |partialV P φE p-(1-ε)*partialV P φ p| ≤ max C1 CBoot*ε*|p.1|^(q+1-η) ∧
        |partialU P φE p-(1-ε)*partialU P φ p| ≤ max C1 CBoot*ε*|p.1|^(1-α-η) ∧
        |ωE p-ω p| ≤ max C1 CBoot*ε*|p.1|^(-η) ∧
        |partialV P rE p-partialV P r p| ≤ max C1 CBoot*ε*|p.1|^(q+2-η) := by
      have hpQ := hPsub hp
      have grow {y k e : ℝ} (h : y ≤ k*ε*|p.1|^e) (hk : k ≤ max C1 CBoot) :
          y ≤ max C1 CBoot*ε*|p.1|^e :=
        h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hε.1.le)
          (Real.rpow_nonneg (abs_nonneg _) _))
      obtain ⟨_,_,hω,hR⟩ := hSize p hpQ
      rw [eRP hp,eREP hp,erV hpQ,erVE hpQ]
      exact ⟨grow (hFirstP p hp).2.2.2 (le_max_left _ _),grow (hFirstP p hp).2.2.1 (le_max_left _ _),
        grow hω (le_max_right _ _),grow hR (le_max_right _ _)⟩
    have hSecondP (p : ℝ × ℝ) (hp : p ∈ P) :
        |partialV P ωE p-partialV P ω p| ≤ D2*ε*|p.1|^(β-η) ∧
        |partialV P (partialV P rE) p-partialV P (partialV P r) p| ≤ D2*ε*|p.1|^(2*β+1-η) ∧
        |partialV P (partialV P φE) p-(1-ε)*partialV P (partialV P φ) p| ≤ D2*ε*|p.1|^(2*β-η) := by
      have hpQ := hPsub hp
      have rel {T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hQT : Q ⊆ T) (hT : UniqueDiffOn ℝ T)
          (hf : ContDiffOn ℝ 2 f T) :
          partialV Q (partialV Q f) p = partialV T (partialV T f) p :=
        exterior_iterate_partialV_subset hQT hQ hT hf 2 le_rfl hpQ
      rw [eOP hp,eOEP hp,eRRP hp,eRREP hp,eFFP hp,eFFEP hp,
        rel hQD hD.2.1 (hD.2.2.2.1.of_le (by norm_num)),
        rel hQK hDev.2.1 (hDev.2.2.2.1.of_le (by norm_num)),
        rel hQD hD.2.1 (hD.2.2.2.2.1.of_le (by norm_num)),
        rel hQK hDev.2.1 (hDev.2.2.2.2.1.of_le (by norm_num))]
      have repl (e : ℝ) : D2*(ε*|p.1|^(-η))*|p.1|^e = D2*ε*|p.1|^(e-η) := by
        rw [show e-η = -η+e by ring,Real.rpow_add (hxQ p hpQ)]
        ring
      exact ⟨hδωQ p hpQ,(hD2Diff p hpQ).2.1.trans_eq (repl _),(hD2Diff p hpQ).2.2.trans_eq (repl _)⟩
    have hAll := H a d W ε hd.1 (hd.2.trans_lt hb) ha1 hW hε.1.le Ω r φ
      ΩE rE φE hPS hPE (by
        intro O A F heq
        rcases heq with heq | heq <;> simp only [Prod.mk.injEq] at heq
        · obtain ⟨rfl,rfl,rfl⟩ := heq
          exact absolute hSQ sizeBg firstBg secondBg
        · obtain ⟨rfl,rfl,rfl⟩ := heq
          exact absolute hEQ sizePert firstPert secondPert)
      hFirstP hBootP hSecondP u ⟨hu.1,hud⟩ loss hLoss v hv
    have hRL := exterior_bondi_domain_restriction hd.1 hW.1 (hPsub.trans hQD) Ω r φ hD
      (fun p hp => by rw [eRP hp]; exact (posBg p (hPsub hp)).2) u ⟨hu.1,hud⟩ v hv
    have hREl := exterior_bondi_domain_restriction hd.1 hW.1 (hPsub.trans hQK) ΩE rE φE hDev
      (fun p hp => by rw [eREP hp]; exact (posPert p (hPsub hp)).2) u ⟨hu.1,hud⟩ v hv
    obtain ⟨hγd,hgd,hgdd,hφd,hNd,hNdd⟩ := hAll
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      have hh := hγd i hi
      rw [hRL.1 i,hREl.1 i,show -((i:ℝ)+2) = -2-(i:ℝ) by ring] at hh
      exact hh.trans (wider _)
    · rw [hRL.2.1,hREl.2.1] at hgd
      exact hgd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε.1.le)
        (add_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg hv.1 (Real.rpow_nonneg hx.le _))))
    · intro j hj
      have hh := hgdd j hj
      rw [hRL.2.2.1 j,hREl.2.2.1 j] at hh
      exact hh.trans (wider _)
    · intro j hj
      exact (hφd j hj).trans (wider _)
    · rw [hRL.2.2.2.1,hREl.2.2.2.1] at hNd
      exact hNd.trans (wider _)
    · rw [hRL.2.2.2.2,hREl.2.2.2.2] at hNdd
      exact hNdd.trans (wider _)
  -- For large weights the absolute Bondi bounds absorb the required loss.
  · have hw' : 1 ≤ ε*|u|^(-loss) :=
      (le_of_lt (lt_of_not_ge hw)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hηloss])) hε.1.le)
    have hε1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
    have Blarge : 2*CB ≤ B := by dsimp [B]; linarith only [hC,hC1]
    have hC1B : 2*C1 ≤ B := by dsimp [B]; linarith only [hC,hCB]
    have large {j : ℕ} {a₁ a₂ k : ℝ}
        (h₁ : |a₁| ≤ CB/|u|^j) (h₂ : |a₂| ≤ CB/|u|^j) (hk : |k| ≤ 1) :
        |a₂-k*a₁| ≤ B*ε*|u|^(-(j:ℝ)-loss) := by
      have hm : |k*a₁| ≤ CB/|u|^j := by
        rw [abs_mul]
        calc
          _ ≤ 1*|a₁| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
          _ ≤ _ := by simpa
      calc
        _ ≤ |a₂|+|k*a₁| := abs_sub _ _
        _ ≤ CB/|u|^j+CB/|u|^j := add_le_add h₂ hm
        _ ≤ B*(ε*|u|^(-loss))/|u|^j := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc
            CB+CB = 2*CB := by ring
            _ ≤ B := Blarge
            _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hw' hB.le
        _ = _ := by
          rw [show -(j:ℝ)-loss = -loss + -(j:ℝ) by ring, Real.rpow_add hx,
            Real.rpow_neg hx.le,Real.rpow_neg hx.le,Real.rpow_natCast]
          ring
    have hA := (hBondi u hu).1.2.2.2.2 v hv
    have hE := (hBondi u hu).2.2.2.2.2 v hv
    have hk : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith only [hε.1]
    obtain ⟨_,_,_,_,_,_,_,hbg,_⟩ := exterior_bondi_chart hΛ.le a b W hab hW.1 Ω r φ hSQ
      (fun p hp => (posBg p hp).1) (fun p hp => (posBg p hp).2) u hu
    obtain ⟨_,_,_,_,_,_,_,hep,_⟩ := exterior_bondi_chart hΛ.le a b W hab hW.1 ΩE rE φE hEQ
      (fun p hp => (posPert p hp).1) (fun p hp => (posPert p hp).2) u hu
    have hpt : (u,v) ∈ Q := ⟨hu,hv⟩
    have hgL : g u (R u v) = -2*partialU D r (u,v) := ((hBrBg u hu v hv).2.1.symm.trans (hbg v hv).2.1).trans
      (by rw [eU hQD (hD.2.2.2.1.of_le (by norm_num)) hpt])
    have hgR : gE u (RE u v) = -2*partialU K rE (u,v) := ((hBrPert u hu v hv).2.1.symm.trans (hep v hv).2.1).trans
      (by rw [eU hQK (hDev.2.2.2.1.of_le (by norm_num)) hpt])
    have hNL : N u (R u v) = partialU D φ (u,v) := ((hBrBg u hu v hv).2.2.2.1.symm.trans (hbg v hv).2.2.1).trans
      (eU hQD (hD.2.2.2.2.1.of_le (by norm_num)) hpt)
    have hNR : NE u (RE u v) = partialU K φE (u,v) := ((hBrPert u hu v hv).2.2.2.1.symm.trans (hep v hv).2.2.1).trans
      (eU hQK (hDev.2.2.2.2.1.of_le (by norm_num)) hpt)
    have weak (e : ℝ) : |u|^(e-η) ≤ |u|^(e-loss) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hηloss])
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        have hA0 : |γB u (R u v)| ≤ CB/|u|^2 :=
          by rw [abs_of_pos ((div_pos (inv_pos.mpr hCB) (sq_pos_of_pos hx)).trans_le hA.1)]; exact hA.2.1
        have hE0 : |γE u (RE u v)| ≤ CB/|u|^2 :=
          by rw [abs_of_pos ((div_pos (inv_pos.mpr hCB) (sq_pos_of_pos hx)).trans_le hE.1)]; exact hE.2.1
        simpa [iteratedDerivWithin_zero] using large hA0 hE0 (k := 1) (by norm_num)
      | succ i =>
        have hi' : i+1 ∈ Icc (1:ℕ) 3 := ⟨Nat.succ_le_succ (Nat.zero_le _), by omega⟩
        have hh := large (hA.2.2.1 (i+1) hi') (hE.2.2.1 (i+1) hi') (k := 1) (by norm_num)
        rw [show -(↑(i+1+2):ℝ) = -2-(↑(i+1):ℝ) by push_cast; ring] at hh
        simpa only [one_mul] using hh
    · rw [hgL,hgR,show -2*partialU K rE (u,v) - -2*partialU D r (u,v) =
          (-2)*(partialU K rE (u,v)-partialU D r (u,v)) by ring,abs_mul,
        show |(-2:ℝ)| = 2 by norm_num]
      calc
        _ ≤ 2*(C1*ε*(|u|^(2-η)+v*|u|^(β-η))) :=
          mul_le_mul_of_nonneg_left (hC1Diff (u,v) hpt).2.1 (by norm_num)
        _ ≤ _ := by
          rw [show 2*(C1*ε*(|u|^(2-η)+v*|u|^(β-η))) =
            (2*C1*ε)*(|u|^(2-η)+v*|u|^(β-η)) by ring]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC1B hε.1.le)
            (add_le_add (weak 2) (mul_le_mul_of_nonneg_left (weak β) hv.1))
            (add_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg hv.1 (Real.rpow_nonneg hx.le _)))
            (mul_nonneg hB.le hε.1.le)
    · intro j hj
      simpa only [one_mul] using large (hA.2.2.2.2.1 j ⟨hj.1,hj.2.trans (by decide)⟩)
        (hE.2.2.2.2.1 j ⟨hj.1,hj.2.trans (by decide)⟩) (k := 1) (by norm_num)
    · intro j hj
      exact large (hA.2.2.2.2.2.1 j ⟨hj.1,hj.2.trans (by decide)⟩)
        (hE.2.2.2.2.2.1 j ⟨hj.1,hj.2.trans (by decide)⟩) hk
    · rw [hNL,hNR]
      exact (hC1Diff (u,v) hpt).2.2.1.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only [hC,hCB,hC1]) hε.1.le)
        (weak _) (Real.rpow_nonneg hx.le _) (mul_nonneg hB.le hε.1.le))
    · have hA2 := hA.2.2.2.2.2.2.2.1 1 (by norm_num)
      have hE2 := hE.2.2.2.2.2.2.2.1 1 (by norm_num)
      exact large (j := 2) (by simpa only [iteratedDerivWithin_one] using hA2)
        (by simpa only [iteratedDerivWithin_one] using hE2) hk
end CriticalCollapse.Cond
