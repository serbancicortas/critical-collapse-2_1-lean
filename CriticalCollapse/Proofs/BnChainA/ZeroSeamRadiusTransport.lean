module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderPastTransport
public import CriticalCollapse.Proofs.RrChainD.Transport
public import CriticalCollapse.Proofs.P66ExtB.Boundary
public import CriticalCollapse.Proofs.P66ExtB.UniformSmallness

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set P66ExtB RrChainC RrChainD Rrx294

/-- The incoming radius data on the second strip, transported with the
radius wave equation, give the two absolute radius estimates and the four
P66 B3 comparisons at the zero seam (P66-BOOTSTRAP §2).
The cone threshold is uniform in the strip width and in the fields. -/
theorem bnasm_zero_seam_radius_from_strip {Λ q m A B : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hm : 0 ≤ m)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ {a b l : ℝ}, a < b → b < 0 → |a| ≤ U → l < 0 → |l| ≤ 1 →
    let D := Icc a b ×ˢ Icc l 0
    ∀ {Ω r φ : ℝ × ℝ → ℝ}, IsDoubleNullSolution 3 Λ D Ω r φ →
    |l|^(m+1) ≤ B*|b|^(q+2) →
    (∀ u ∈ Icc a b,
      |r (u,l)-|u|/2| ≤ A*|u|^(q+2) ∧
      |partialU D r (u,l)+1/2| ≤ A*|u|^2) →
    (∀ p ∈ D, 0 ≤ partialV D r p ∧
      partialV D r p ≤ A*(|p.1|^(q+2)+|p.2|^m) ∧ Ω p ≤ A*|p.1|^q) →
    ∀ u ∈ Icc a b,
      |r (u,0)+u/2| ≤ C*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ C*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4 := by
  let CR := A*(2+B)
  let CM := 1/2+CR
  let CU := A+|Λ|/2*A*CM
  let C := 1+CR+CU
  have hCR : 0 ≤ CR := by dsimp [CR]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hCU : 0 ≤ CU := by dsimp [CU]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  have hCRC : CR ≤ C := by dsimp [C]; linarith
  have hCUC : CU ≤ C := by dsimp [C]; linarith
  obtain ⟨U,hU,hsmall⟩ := finite_power_threshold (fun _ : Unit => C)
    (fun _ => q+1) (fun _ => (1/4 : ℝ)) (fun _ => by linarith) (fun _ => by norm_num)
  refine ⟨C,hC,U,hU,?_⟩
  intro a b l hab hb ha hl hl1 D Ω r φ hs hwidth hdata hrows u hu
  have hu0 := hu.2.trans_lt hb
  have hpos : 0 < |u| := abs_pos.mpr hu0.ne
  have hAbs : |b| ≤ |u| ∧ |u| ≤ |a| := by
    rw [abs_of_neg hb,abs_of_neg hu0,abs_of_neg (hab.trans hb)]
    exact ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
  have hu1 := (hAbs.2.trans ha).trans hU.2
  have hSeg (x : ℝ) (hx : x ∈ Icc l 0) : (u,x) ∈ D :=
    ⟨hu,hx⟩
  have hWP : |l|^(m+1) ≤ B*|u|^(q+2) := hwidth.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg b) hAbs.1 (by linarith)) hB)
  have hR (v : ℝ) (hv : v ∈ Icc l 0) : |r (u,v)-|u|/2| ≤ CR*|u|^(q+2) :=
    strip2Z0_pastRadiusFromIncoming hpos hA hm hv hl1 hWP
      (fun x hx => hSeg x ⟨hx.1,hx.2.trans hv.2⟩)
      (hs.2.2.2.1.differentiableOn (by norm_num))
      (fun x hx => by
        obtain ⟨hx0,hx1,_⟩ := hrows (u,x) (hSeg x ⟨hx.1,hx.2.trans hv.2⟩)
        rwa [abs_of_nonneg hx0])
      (hdata u hu).1
  have hRabs (x : ℝ) (hx : x ∈ Icc l 0) : |r (u,x)| ≤ CM*|u| := by
    have hp : |u|^(q+2) ≤ |u| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hu1
        (by linarith : (1 : ℝ) ≤ q+2)
    calc
      |r (u,x)| = |(r (u,x)-|u|/2)+|u|/2| := by congr 1; ring
      _ ≤ |r (u,x)-|u|/2|+|(|u|/2)| := abs_add_le _ _
      _ ≤ CR*|u|^(q+2)+|u|/2 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ |u|/2)]
        exact add_le_add (hR x hx) le_rfl
      _ ≤ CR*|u|+|u|/2 := by gcongr
      _ = _ := by dsimp [CM]; ring
  have hDatumU : |partialU D r (u,l)+1/2| ≤ A*|u|^(q+1) := by
    apply (hdata u hu).2.trans
    rw [← Real.rpow_two]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hpos hu1 (by linarith)) hA
  have hZero : (0 : ℝ) ∈ Icc l 0 := ⟨hl.le,le_rfl⟩
  have hUzero : |partialU D r (u,0)+1/2| ≤ CU*|u|^(q+1) :=
    strip2Z0_pastIncomingDerivative (A := A) (B := A) (C := CM)
      ⟨by norm_num, hs.2.1, hs.2.2.1.of_le (by norm_num),
        hs.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.2⟩
      hpos hA hCM hZero hl1 hSeg
      (fun x hx => by
        change (u,x) ∈ closure (interior (Icc a b ×ˢ Icc l 0))
        rw [← strip2_eq_prod a b l, strip2_closureInterior hab hl, strip2_eq_prod]
        exact hSeg x hx)
      hRabs
      (fun x hx => by
        rw [abs_of_pos (hs.2.2.2.2.2.1 _ (hSeg x hx))]
        exact (hrows _ (hSeg x hx)).2.2)
      hDatumU
  have hRzero : |r (u,0)+u/2| ≤ C*|u|^(q+2) := by
    simpa [abs_of_neg hu0, neg_div, sub_neg_eq_add] using
      (hR 0 hZero).trans (mul_le_mul_of_nonneg_right hCRC (by positivity))
  have hUzero' := hUzero.trans (mul_le_mul_of_nonneg_right hCUC
    (Real.rpow_nonneg (abs_nonneg u) (q+1)))
  have hSmall := hsmall |u| ⟨abs_nonneg _,hAbs.2.trans ha⟩ ()
  exact ⟨hRzero,hUzero',p66B_comparability hu0 hSmall
    (by simpa [show q+1+1 = q+2 by ring] using hRzero) hUzero'⟩

end CriticalCollapse.BnChainA
