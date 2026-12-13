module

public import CriticalCollapse.Proofs.RrChainE.RayU

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, E1): integration of the
incoming transport gives the outgoing flux plus its good-sign bulk term.
Only the matching-curve endpoint appears in the boundary value. This
one-dimensional analytic lemma is applied on each horizontal source slice. -/
theorem rr64c1_incomingEnergy {a b : ℝ} {P P1 Q aE bE G : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0)
    (hP : ∀ x ∈ Icc a b, HasDerivWithinAt P (P1 x) (Icc a b) x)
    (hQ : ContinuousOn Q (Icc a b)) (haE : ContinuousOn aE (Icc a b))
    (hbE : ContinuousOn bE (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hTP : ∀ x ∈ Icc a b, 2*P1 x+aE x*P x = -bE x*Q x+G x) :
    (P a)^2+(∫ x in a..b, (P x)^2/|x|) ≤ (P b)^2+
      ∫ x in a..b, |-aE x-1/(|x|)| *(P x)^2+
        |bE x| *|P x| *|Q x|+|G x| *|P x| := by
  let J : ℝ → ℝ := fun x => -aE x*(P x)^2-bE x*P x*Q x+G x*P x
  let M : ℝ → ℝ := fun x => |-aE x-1/(|x|)| *(P x)^2+
    |bE x| *|P x| *|Q x|+|G x| *|P x|
  have hPc : ContinuousOn P (Icc a b) := fun x hx => (hP x hx).continuousWithinAt
  have hrec : ContinuousOn (fun x : ℝ => 1/|x|) (Icc a b) :=
    continuousOn_const.div continuous_abs.continuousOn
      (fun x hx => (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have hJ : ContinuousOn J (Icc a b) := by dsimp [J]; fun_prop
  have hM : ContinuousOn M (Icc a b) := by dsimp [M]; fun_prop
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun y => (P y)^2) (J x) (Icc a b) x := by
    intro x hx
    have H := hTP x hx
    convert (hP x hx).pow 2 using 1
    dsimp only [J]
    norm_num
    linear_combination -P x*H
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hPc.pow 2) (fun x hx => (hd x ⟨hx.1.le,hx.2.le⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)) (hJ.intervalIntegrable_of_Icc hab)
  have hweight : ContinuousOn (fun x => (P x)^2/|x|) (Icc a b) :=
    (hPc.pow 2).div continuous_abs.continuousOn
      (fun x hx => (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have hpoint : ∀ x ∈ Icc a b, (P x)^2/|x| ≤ J x+M x := by
    intro x _hx
    let rho := -aE x-1/|x|
    have h1 := mul_le_mul_of_nonneg_right (neg_le_abs rho) (sq_nonneg (P x))
    have h2 := le_abs_self (bE x*P x*Q x)
    have h3 := neg_le_abs (G x*P x)
    simp only [abs_mul] at h2 h3
    calc
      _ = J x+(-rho*(P x)^2+bE x*P x*Q x-G x*P x) := by dsimp [J,rho]; ring
      _ ≤ J x+M x := by dsimp only [M]; linarith only [h1,h2,h3]
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hab
    (hweight.intervalIntegrable_of_Icc hab) ((hJ.add hM).intervalIntegrable_of_Icc hab) hpoint
  simp only [Pi.add_apply] at hInt
  simp only [Pi.pow_apply] at hFTC
  rw [intervalIntegral.integral_add (hJ.intervalIntegrable_of_Icc hab)
    (hM.intervalIntegrable_of_Icc hab),hFTC] at hInt
  dsimp only [M] at hInt
  linarith only [hInt]

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, E2): integration of the
outgoing transport preserves the nonnegative damping term and yields the
weighted incoming flux bound. The source weight is constant along this
outgoing slice. All derivatives and endpoint values are within the closed
interval. -/
theorem rr64c1_outgoingEnergy {a b w : ℝ} {Q Q1 bE H : ℝ → ℝ}
    (hab : a ≤ b) (hw : 0 ≤ w)
    (hQ : ∀ x ∈ Icc a b, HasDerivWithinAt Q (Q1 x) (Icc a b) x)
    (hbE : ContinuousOn bE (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (hbpos : ∀ x ∈ Icc a b, 0 ≤ bE x)
    (hTQ : ∀ x ∈ Icc a b, 2*Q1 x+bE x*Q x = H x) :
    w*(Q b)^2 ≤ w*(Q a)^2+∫ x in a..b, w*|Q x| *|H x| := by
  let J : ℝ → ℝ := fun x => -bE x*w*(Q x)^2+w*Q x*H x
  have hQc : ContinuousOn Q (Icc a b) := fun x hx => (hQ x hx).continuousWithinAt
  have hJ : ContinuousOn J (Icc a b) := by dsimp [J]; fun_prop
  have hM : ContinuousOn (fun x => w*|Q x| *|H x|) (Icc a b) := by fun_prop
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun y => w*(Q y)^2) (J x) (Icc a b) x := by
    intro x hx
    have H' := hTQ x hx
    convert ((hQ x hx).pow 2).const_mul w using 1
    dsimp only [J]
    norm_num
    linear_combination -w*Q x*H'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_const.mul (hQc.pow 2))
    (fun x hx => (hd x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hJ.intervalIntegrable_of_Icc hab)
  have hpoint : ∀ x ∈ Icc a b, J x ≤ w*|Q x| *|H x| := by
    intro x hx
    have hn := mul_nonneg (mul_nonneg (hbpos x hx) hw) (sq_nonneg (Q x))
    have ha := mul_le_mul_of_nonneg_left (le_abs_self (Q x*H x)) hw
    rw [abs_mul] at ha
    dsimp only [J]
    nlinarith only [hn,ha]
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hab
    (hJ.intervalIntegrable_of_Icc hab) (hM.intervalIntegrable_of_Icc hab) hpoint
  rw [hFTC] at hInt
  simp only [Pi.mul_apply,Pi.pow_apply] at hInt
  linarith only [hInt]

end CriticalCollapse.RrChainE
