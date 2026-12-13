module

public import CriticalCollapse.Proofs.Prio7.CommutedBound
public import CriticalCollapse.Proofs.RrChainB.SecondTraceIntegration
public import CriticalCollapse.Proofs.RrChainB.SecondRecovery

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2, D2v (RR-63D-C2, sections 3.4--3.6):
commute, integrate to the centre or the zero-data cone, and recover the
actual second scalar jet. The commuted third-jet bound is proved inside
this theorem. All constants precede the null-segment points. The explicit
analytic majorants still require actual-source instantiation; they are
not presented as abbreviated named predecessor hypotheses. -/
theorem rr63Dc2_secondJetOnSegment {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {L eps s theta E B C CR a b v : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hab : a ≤ b) (hbv : b ≤ v) (hv : v < 0)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) (hs0 : 0 ≤ s-1/2+theta)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hC : 0 ≤ C) (hCR : 0 ≤ CR)
    (hr0 : 0 < r (a,v)) (hlength : b-a ≤ 4*r (a,v))
    (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D)
    (hpi : ∀ t ∈ Ioo a b, (t,v) ∈ closure (interior D)) :
    let f := scalarDifference phi phiE eps
    let F := scalarDifferenceForcing D r rE phi eps
    let P := fun q => (L/4)*OE q-
      partialU D rE q*partialV D rE q/(4*(rE q)^2)
    let Z := fun t : ℝ => |v|⁻¹ * |t/v|^(s-1/2+theta)
    let Y := fun t : ℝ => |v|⁻¹ * |t/v|^(s+theta)
    let Q := fun t : ℝ => |t/v|^theta
    (∀ t ∈ Icc a b,
      0 ≤ r (t,v) ∧ r (t,v) ≤ r (a,v) ∧
      r (t,v)/3 ≤ rE (t,v) ∧ rE (t,v) ≤ 3*r (t,v) ∧
      |partialV D rE (t,v)| ≤ 1 ∧
      |partialV D (partialV D rE) (t,v)| ≤ CR/|v| * Q t) →
    (∀ t ∈ Ioo a b, 0 < r (t,v)) →
    (∀ t ∈ Icc a b,
      |f (t,v)| ≤ C*E*(r (t,v))^3*Z t ∧
      |f (t,v)| ≤ C*E*(r (t,v))^2*Z t*|v| ∧
      |partialV D f (t,v)| ≤ C*E*(r (t,v))^2*Z t) →
    (∀ t ∈ Ioo a b,
      |F (t,v)| ≤ C*E*(r (t,v))^2*Z t ∧
      |partialV D F (t,v)| ≤ C*E*r (t,v)*Y t ∧
      |P (t,v)| ≤ B/(r (t,v))^2 ∧
      |partialV D P (t,v)| ≤ B/((r (t,v))^2*|v|)*Q t+B/(r (t,v))^3) →
    (rE (b,v) = 0 ∨
      (f (b,v) = 0 ∧ partialV D f (b,v) = 0 ∧
        partialV D (partialV D f) (b,v) = 0)) →
    |partialV D (partialV D f) (a,v)| ≤
      (8*((3+7*B)*C)+6*C+2*C*CR)*E*r (a,v)*Y a := by
  intro f F P Z Y Q hgeom hpos hscalar hforcing hend
  let w := fun q => Real.sqrt (rE q)*f q
  have hf : ContDiffOn ℝ 3 f D := he.2.2.2.2.1.sub
    (contDiffOn_const.mul hs.2.2.2.2.1)
  have hr3 : ContDiffOn ℝ 3 rE D := he.2.2.2.1.of_le (by norm_num)
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hx (t : ℝ) (ht : t ∈ Icc a b) : 1 ≤ |t/v| ∧ |t/v| ≤ |a/v| := by
    have htneg : t < 0 := (ht.2.trans hbv).trans_lt hv
    have haneg : a < 0 := (hab.trans hbv).trans_lt hv
    rw [abs_div,abs_of_neg htneg,abs_of_neg hv,
      abs_div,abs_of_neg haneg,abs_of_neg hv]
    constructor
    · apply (le_div_iff₀ (neg_pos.mpr hv)).2
      linarith only [ht.2,hbv]
    · exact div_le_div_of_nonneg_right (by linarith only [ht.1]) (neg_pos.mpr hv).le
  have hz0 (t : ℝ) : 0 ≤ Z t := by dsimp [Z]; positivity
  have hy0 (t : ℝ) : 0 ≤ Y t := by dsimp [Y]; positivity
  have hq0 (t : ℝ) : 0 ≤ Q t := by dsimp [Q]; positivity
  have hz (t : ℝ) (ht : t ∈ Icc a b) : Z t ≤ Z a := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hx t ht).2 hs0) (by positivity)
  have hy (t : ℝ) (ht : t ∈ Icc a b) : Y t ≤ Y a := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hx t ht).2 (by linarith only [hs0]))
      (by positivity)
  have hq (t : ℝ) (ht : t ∈ Icc a b) : Q t ≤ Q a :=
    Real.rpow_le_rpow (abs_nonneg _) (hx t ht).2 ht0
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hg0 := hgeom a ha
  have hR0 : 0 < rE (a,v) := by linarith only [hr0,hg0.2.2.1]
  let CK := (3+7*B)*C
  have hCK : 0 ≤ CK := by dsimp [CK]; positivity
  have hthird (t : ℝ) (ht : t ∈ Ioo a b) :
      |partialU D (partialV D (partialV D w)) (t,v)| ≤
        CK*E*Real.sqrt (r (a,v))*Y a := by
    have htcc : t ∈ Icc a b := ⟨ht.1.le,ht.2.le⟩
    obtain ⟨hrt,hrle,hlo,hhi,hrv,_hrvv⟩ := hgeom t htcc
    obtain ⟨hf3,hf2,hfv⟩ := hscalar t htcc
    obtain ⟨hF,hFv,hP,hPv⟩ := hforcing t ht
    have H := rr63Dc2_weightedCommutedBound hs he (eps := eps)
      (hseg t htcc) (hpi t ht) (hpos t ht) hlo hhi (hx t htcc).1 ht1 hv.ne
      hE hB hC hrv hF hFv hf3 hf2 hfv hP hPv
    change |partialU D (partialV D (partialV D w)) (t,v)| ≤
      CK*E*Real.sqrt (r (t,v))*Y t at H
    exact H.trans (by gcongr; exact hy t htcc)
  have hendpointGeom (t : ℝ) (ht : t ∈ Icc a b) :
      0 ≤ rE (t,v) ∧
      |f (t,v)| ≤ (9*C*E*r (a,v)*Z a)*(rE (t,v))^2 ∧
      |partialV D f (t,v)| ≤ (3*C*E*r (a,v)*Z a)*rE (t,v) ∧
      |partialV D rE (t,v)| ≤ 1 ∧
      |partialV D (partialV D rE) (t,v)| ≤ CR/|v| * Q a := by
    obtain ⟨hrt,hrle,hlo,_hhi,hrv,hrvv⟩ := hgeom t ht
    have hrtE : 0 ≤ rE (t,v) := by linarith only [hrt,hlo]
    have hcomp : r (t,v) ≤ 3*rE (t,v) := by linarith only [hlo]
    refine ⟨hrtE,?_,?_,hrv,hrvv.trans (by gcongr; exact hq t ht)⟩
    · calc
        _ ≤ C*E*(r (t,v))^3*Z t := (hscalar t ht).1
        _ = C*E*r (t,v)*(r (t,v))^2*Z t := by ring
        _ ≤ C*E*r (a,v)*(3*rE (t,v))^2*Z a := by gcongr; exact hz t ht
        _ = _ := by ring
    · calc
        _ ≤ C*E*(r (t,v))^2*Z t := (hscalar t ht).2.2
        _ = C*E*r (t,v)*r (t,v)*Z t := by ring
        _ ≤ C*E*r (a,v)*(3*rE (t,v))*Z a := by gcongr; exact hz t ht
        _ = _ := by ring
  have HW := RrChainB.rr63Dc2_weightedSecond_nullSegment hs.2.1 hr3 hf
    hab hseg hR0
    (show 0 ≤ 9*C*E*r (a,v)*Z a by positivity)
    (show 0 ≤ 3*C*E*r (a,v)*Z a by positivity)
    (show (0 : ℝ) ≤ 1 by norm_num)
    (show 0 ≤ CR/|v| * Q a by positivity)
    hendpointGeom
    (fun t ht => by
      have hlo := (hgeom t ⟨ht.1.le,ht.2.le⟩).2.2.1
      linarith only [hpos t ht,hlo]) hend hthird
  have HW' : |partialV D (partialV D w) (a,v)| ≤
      (4*CK)*E*r (a,v)*Real.sqrt (r (a,v))*Y a := by
    calc
      _ ≤ (CK*E*Real.sqrt (r (a,v))*Y a)*(b-a) := HW
      _ ≤ (CK*E*Real.sqrt (r (a,v))*Y a)*(4*r (a,v)) := by gcongr
      _ = _ := by ring
  have hZY : Z a ≤ Y a := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (hx a ha).1 (by linarith)
  have hZQ : Z a*Q a ≤ Y a := by
    change (|v|⁻¹ * |a/v|^(s-1/2+theta))*|a/v|^theta ≤ _
    rw [mul_assoc,← Real.rpow_add (lt_of_lt_of_le (by norm_num) (hx a ha).1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (hx a ha).1 (by linarith only [ht1])
  obtain ⟨hf3,hf2,hfv⟩ := hscalar a ha
  have H := RrChainB.rr63Dc2_secondJetFromWeighted hr0 hg0.2.2.1 hV
    hE (hz0 a) (hy0 a) (hq0 a) hC hC (show 0 ≤ 4*CK by positivity) hCR
    hZY hZQ hg0.2.2.2.2.1 hg0.2.2.2.2.2 hf3 hf2 hfv
    (RrChainB.rr63Dc2_weightedSecondIdentity hs.2.1 (hr3.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hseg a ha) hR0) HW'
  convert H using 1 <;> dsimp [CK] <;> ring

end CriticalCollapse.Prio7
