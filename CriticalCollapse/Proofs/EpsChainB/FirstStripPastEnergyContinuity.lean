module

public import CriticalCollapse.Proofs.Prio12.FirstStripFubini
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.RiiOwnerA.CurvilinearContinuity

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData DoubleNull Elem

/-- RR-64-B1 (RII-MAIN-GAPS §6.2), continuity of the normalized energies on a backward-past subset of the
real power image. The gradient representatives need only be continuous
on that subset, as required when the mixed development is still open. -/
theorem firstStrip_pastEnergyContinuity {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (ha : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    {T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (δ₁ δ₂ : ℝ) :
    let t := uEps eps
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' S
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let Q := fun p : ℝ × ℝ =>
      {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
    T ⊆ E → (∀ p ∈ T, Q p ⊆ T) →
    ContinuousOn f T → ContinuousOn g T →
    ContinuousOn (fun p =>
      ((∫ W in VC p.1..p.2, (g (p.1,W))^2) +
        (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)))/|p.1|^δ₁) T ∧
    ContinuousOn (fun p =>
      (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2)/|p.1|^δ₂) T := by
  intro t d a b β K S E VC uC Q hTE hPast hU hV
  have hdn := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have ht := uEps_neg he
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha₁).2.1
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha₁
  let F := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
  have hEF : E = F := firstStripPower_eq_realFirstStrip hΛ hdn ha₁ ht
  have hF {q : ℝ × ℝ} (hq : q ∈ T) : q ∈ F := hEF ▸ hTE hq
  have hTime {q : ℝ × ℝ} (hq : q ∈ T) : q.1 < 0 := (hF hq).2.1.trans_lt ht
  have hEndpoints (p : ℝ × ℝ) (hp : p ∈ T) :
      uC p.2 ∈ Icc p.1 t ∧ VC (uC p.2) = p.2 := by
    obtain ⟨x,⟨hx,hxV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ (hF hp)
    have h := Prio12.strip2B_realFirstStripMatchingTime hK hβ (hx.2.trans_lt ht) hxV
    change uC p.2 = x at h
    rw [h]
    exact ⟨hx,hxV⟩
  have hMono : StrictMonoOn VC (Iio (0:ℝ)) := by
    intro x hx y hy hxy
    have h : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
    exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg y) h hβ) hK)
  have hγ : Continuous VC :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hβ.le))).neg
  have hχ : Continuous uC :=
    ((continuous_abs.div_const K).rpow_const (fun _ => Or.inr (one_div_pos.mpr hβ).le)).neg
  have hOrder (p : ℝ × ℝ) (hp : p ∈ T) : p.1 ≤ uC p.2 := (hEndpoints p hp).1.1
  have hRow (p : ℝ × ℝ) (hp : p ∈ T) (x : ℝ) (hx : x ∈ Icc p.1 (uC p.2)) :
      VC x ≤ p.2 := by
    have huC := (hEndpoints p hp).1.2.trans_lt ht
    exact ((hMono.monotoneOn (hx.2.trans_lt huC) huC hx.2)).trans_eq (hEndpoints p hp).2
  have hpast (p : ℝ × ℝ) (hp : p ∈ T) (x : ℝ) (hx : x ∈ Icc p.1 (uC p.2))
      (W : ℝ) (hW : W ∈ Icc (VC x) p.2) : (x,W) ∈ T :=
    hPast p hp ⟨hx,hW.1,hW.2⟩
  have hPower (s : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^s) T :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr (hTime hp).ne))
  have hInv : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) T :=
    continuousOn_fst.abs.inv₀ (fun p hp => abs_ne_zero.mpr (hTime hp).ne)
  have hDamp := hInv.mul (hV.pow 2)
  have hFlux := (RiiOwnerA.curvilinear_integrals_continuous hγ hχ hOrder hRow hpast (hV.pow 2)).1
  have hIn := (RiiOwnerA.curvilinear_integrals_continuous hγ hχ hOrder hRow hpast
    ((hPower a).mul (hU.pow 2))).2.1
  have hBulk := (RiiOwnerA.curvilinear_integrals_continuous hγ hχ hOrder hRow hpast hDamp).2.2
  have hSetBulk : ContinuousOn (fun p => ∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) T := by
    apply hBulk.congr
    intro p hp
    exact ((Prio12.strip2B_realFirstStripFubini ht hK hβ (hF hp)
      (hDamp.mono (hPast p hp))).2.2.2.1.trans (by rw [Measure.volume_eq_prod]; rfl)).symm
  exact ⟨(hFlux.add hSetBulk).div (hPower δ₁)
    (fun p hp => (Real.rpow_pos_of_pos (abs_pos.mpr (hTime hp).ne) _).ne'),
    hIn.div (hPower δ₂) (fun p hp => (Real.rpow_pos_of_pos (abs_pos.mpr (hTime hp).ne) _).ne')⟩

end CriticalCollapse.EpsChainB
