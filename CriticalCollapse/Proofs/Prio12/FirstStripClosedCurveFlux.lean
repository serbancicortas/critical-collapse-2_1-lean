module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.Prio12.FirstStripBoundaryEnergy

@[expose] public section

namespace CriticalCollapse.Prio12
open Set EpsChainB RiiEps

/-- RR-64-A (B3), RR-64A-CLOSE §2.2. Convert the absolute physical
outgoing scalar error to the real-index power-chart boundary datum.
The coefficient uses only a fixed upper bound on the chart coefficient and index. -/
theorem rr64A_closedCurveFluxWeight {m N K H U W f M : ℝ}
    (hm : 3 ≤ m) (hmN : m ≤ N) (hK : 0 < K) (hKH : K ≤ H) (hH : 1 ≤ H)
    (hU : 0 < U) (hM : 0 ≤ M)
    (hW : W = K*U^(2-alphaParameter m))
    (hf : |f| ≤ M*U^(3/2-alphaParameter m)*(W^(2*m))^(-1/2 : ℝ)) :
    |2*m*W^(2*m-1)*f| ≤ (2*N*M*H^N)*W^(m*(4*m-1)/(6*m-1)) := by
  let β := 2-alphaParameter m
  let b := 1/(2*β)-1
  let e := m*(4*m-1)/(6*m-1)
  have hm0 : 0 < m := by linarith
  have hβid : β = (6*m-1)/(4*m^2) := by
    dsimp [β,alphaParameter,squareParameter]
    field_simp
    ring
  have hβ : 0 < β := by rw [hβid]; exact div_pos (by linarith) (by positivity)
  have hβ2 : β ≤ 1/2 := by
    rw [hβid]
    apply (div_le_iff₀ (by positivity : 0 < 4*m^2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hm0.le]
  have hW0 : 0 < W := hW ▸ by positivity
  have hb0 : 0 ≤ b := by
    dsimp [b]
    have h := (le_div_iff₀ (by positivity : 0 < 2*β)).mpr (show (1:ℝ)*(2*β) ≤ 1 by linarith)
    linarith
  have he0 : 0 ≤ e := div_nonneg (mul_nonneg hm0.le (by linarith)) (by linarith)
  have hexp : m-1-b = e := by
    dsimp [b,e]
    rw [hβid]
    have hd : 6*m-1 ≠ 0 := by linarith
    field_simp [hd,hm0.ne']
    ring_nf
    field_simp [(show -1+m*6 ≠ 0 by linarith)]
    ring
  have hbN : b ≤ N := by linarith only [hexp,he0,hmN]
  have hCoeff : K^b ≤ H^N :=
    (Real.rpow_le_rpow hK.le hKH hb0).trans (Real.rpow_le_rpow_of_exponent_le hH hbN)
  have hB : β*(-b) = 3/2-alphaParameter m := by
    rw [show 3/2-alphaParameter m = β-1/2 by dsimp [β]; ring]
    dsimp [b]
    field_simp [hβ.ne']
    ring
  have hScale : U^(3/2-alphaParameter m) = K^b*W^(-b) := by
    rw [hW,Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le,hB,
      ← mul_assoc,← Real.rpow_add hK,add_neg_cancel,Real.rpow_zero,one_mul]
  have hJ : 0 ≤ 2*m*W^(2*m-1) := by positivity
  rw [abs_mul,abs_of_nonneg hJ]
  calc
    _ ≤ 2*m*W^(2*m-1)*(M*U^(3/2-alphaParameter m)*(W^(2*m))^(-1/2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hf hJ
    _ = 2*m*M*K^b*(W^(2*m-1)*W^(-b)*W^(-m)) := by
      rw [← Real.rpow_mul hW0.le,show (2*m)*(-1/2 : ℝ) = -m by ring,hScale]
      ring
    _ = 2*m*M*K^b*W^e := by
      rw [← Real.rpow_add hW0,← Real.rpow_add hW0]
      congr 2
      linarith only [hexp]
    _ ≤ _ := by
      have hCM := mul_le_mul_of_nonneg_right (show 2*m ≤ 2*N by linarith) hM
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hCM hCoeff (Real.rpow_nonneg hK.le _)
          (mul_nonneg (by linarith : 0 ≤ 2*N) hM))
        (Real.rpow_nonneg hW0.le _)

/-- RR-64-A (B3), RR-64A-CLOSE §2.2. The two physical scalar
boundary weights on a closed curve segment give the outgoing flux
and the weighted incoming flux of the real-index first strip. -/
theorem rr64A_closedCurveEnergy {m N K H u t V M : ℝ}
    (hm : 3 ≤ m) (hmN : m ≤ N) (hK : 0 < K) (hKH : K ≤ H) (hH : 1 ≤ H)
    (hut : u ≤ t) (ht : t < 0) (hM : 0 ≤ M) {f g : ℝ → ℝ} :
    let a := squareParameter m
    let α := alphaParameter m
    let β := 2-α
    let VC := fun s : ℝ => -(K*|s|^β)
    let uC := fun z : ℝ => -(|z|/K)^(1/β)
    let F := fun z : ℝ => 2*m*|z|^(2*m-1)*f (uC z)
    VC u ≤ V → V ≤ VC t →
    (∀ s ∈ Icc u t,
      |f s| ≤ M*|s|^(3/2-α)*((|VC s|)^(2*m))^(-1/2 : ℝ) ∧
      |g s| ≤ M*|s|^(1-α)) →
    let B := 2*N*M*H^N+M
    (∫ z in VC u..V, F z^2) ≤ (B^2*H^(2*N+1))*|u|^(2+(4*m-1)/(4*m^2)) ∧
    (∫ s in u..t, |s|^a*g s^2) ≤ (B^2*N)*|u|^((5*m-1)/(2*m^2)) := by
  intro a α β VC uC F hL hV hfg B
  have hm0 : 0 < m := by linarith
  have hβ : 0 < β := by
    have h : β = (6*m-1)/(4*m^2) := by
      dsimp [β,α,alphaParameter,squareParameter]
      field_simp
      ring
    rw [h]
    exact div_pos (by linarith) (by positivity)
  have htV : VC t < 0 := neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hu0 := hut.trans_lt ht
  have hB₀ : 0 ≤ 2*N*M*H^N := by
    exact mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*N) hM)
      (Real.rpow_nonneg (zero_le_one.trans hH) _)
  have hB : 0 ≤ B := add_nonneg hB₀ hM
  have hFW : ∀ z ∈ Icc (VC u) V, |F z| ≤ B*|z|^(m*(4*m-1)/(6*m-1)) := by
    intro z hz
    obtain ⟨s,⟨hs,hzEq⟩,_⟩ := realFirstStrip_matchingPoint (uIn := u) (uE := t)
      ht hK hβ (p := (u,z)) ⟨le_rfl,hut,hz.1,hz.2.trans hV⟩
    change -(K*|s|^β) = z at hzEq
    have hs0 := hs.2.trans_lt ht
    have hS : |s| > 0 := abs_pos.mpr hs0.ne
    have hzW : |z| = K*|s|^β := by
      rw [← hzEq,abs_neg,abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hS.le _))]
    have hinv : uC z = s := by
      dsimp [uC]
      rw [hzW,mul_comm K, mul_div_cancel_right₀ _ hK.ne',← Real.rpow_mul hS.le,
        mul_one_div_cancel hβ.ne',Real.rpow_one,abs_of_neg hs0,neg_neg]
    have hf := (hfg s hs).1
    change |f s| ≤ M*|s|^(3/2-α)*((|-(K*|s|^β)|)^(2*m))^(-1/2 : ℝ) at hf
    rw [hzEq] at hf
    have Hf := rr64A_closedCurveFluxWeight hm hmN hK hKH hH hS hM hzW hf
    change |2*m*|z|^(2*m-1)*f (uC z)| ≤ _
    rw [hinv]
    exact Hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM)
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hFor := strip2B_realFirstStripBoundaryEnergy (N := N) (Kmax := H) (M := B)
    hH hB (m := m) (K := K) (u := u) (V := V) (t := t)
    (by linarith) hmN hK hKH hut ht (hV.trans htV.le) (F := F) (G := g)
  have hLdef : VC u = -(K*(-u)^β) := by dsimp [VC]; rw [abs_of_neg hu0]
  obtain ⟨ho,hi⟩ := hFor (hLdef ▸ hL) (by
      change ∀ z ∈ Icc (-(K*(-u)^β)) V, _
      rw [← hLdef]
      exact hFW) (fun s hs =>
    (hfg s hs).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀)
      (Real.rpow_nonneg (abs_nonneg _) _)))
  simpa only [hLdef,abs_of_neg hu0,a,squareParameter,β,α,alphaParameter] using And.intro ho hi

end CriticalCollapse.Prio12
