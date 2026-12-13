module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- RR-F1-FA ( R3): on the fixed initial
cone, the anomaly in the three jet identities is absorbed with the
permitted factor `1 + eps*|uIn|^(-c^2-1)`. This pointwise comparison
keeps the outgoing summands in the printed weights. -/
theorem rrF1FA_initialConeRatios {uIn s a V m W eps C k B h1 R L F gr gl gf rv lm sf : ℝ}
    (hu : uIn < 0) (hu1 : -1 ≤ uIn) (ha0 : 0 ≤ a) (ha : a ≤ s)
    (hV : 0 ≤ V) (hV1 : V ≤ 1) (hm : 2 ≤ m) (hW : 0 ≤ W)
    (he : 0 ≤ eps) (hC : 0 ≤ C) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    let U := |uIn|
    let wr := U^(2*a+3)+U^(a+2)*W+V^(2*m-2)
    let wm := U^(2*a+2)+W*U^(a+1)
    let wf := U^(2*a+5/2)+V^(m-2)
    let K := (C+k*B)*(1+eps*U^(-s-1))
    |h1| ≤ k*eps →
    |rv| ≤ B*(U^(a+2)+V^(2*m-1)) →
    |lm| ≤ B*U^(a+1) →
    |sf| ≤ B*(U^(a+3/2)+V^(m-1)) →
    R = gr+h1*rv → 2*L = gl+h1*lm → F = gf+h1*sf →
    |gr| ≤ C*wr → |gl| ≤ C*wm → |gf| ≤ C*wf →
    |R| ≤ K*wr ∧ |L| ≤ K*wm ∧ |F| ≤ K*wf := by
  intro U wr wm wf K hh hrv hlm hsf hR hL hF hgr hgl hgf
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hU1 : U ≤ 1 := by dsimp [U]; rw [abs_of_neg hu]; linarith
  let X := U^(-s-1)
  have hX : 0 < X := Real.rpow_pos_of_pos hU _
  have hX1 : 1 ≤ X := by
    dsimp [X]
    calc
      1 = U^(0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ U^(-s-1) := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hExp (p : ℝ) : U^p ≤ X*U^(p+(a+1)) := by
    dsimp [X]
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hVrad : V^(2*m-1) ≤ X*V^(2*m-2) := by
    calc
      _ ≤ V^(2*m-2) := Real.rpow_le_rpow_of_exponent_ge' hV hV1 (by linarith) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hV _) hX1
  have hVphi : V^(m-1) ≤ X*V^(m-2) := by
    calc
      _ ≤ V^(m-2) := Real.rpow_le_rpow_of_exponent_ge' hV hV1 (by linarith) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hV _) hX1
  have hwr : 0 ≤ wr := by dsimp [wr]; positivity
  have hwm : 0 ≤ wm := by dsimp [wm]; positivity
  have hwf : 0 ≤ wf := by dsimp [wf]; positivity
  have upper {jet good first w : ℝ} (hw : 0 ≤ w) (hj : jet = good+h1*first)
      (hg : |good| ≤ C*w) (hf : |first| ≤ B*(X*w)) : |jet| ≤ K*w := by
    have hterm : |h1*first| ≤ (k*eps)*(B*(X*w)) := by
      rw [abs_mul]
      exact mul_le_mul hh hf (abs_nonneg _) (mul_nonneg hk he)
    rw [hj]
    calc
      |good+h1*first| ≤ |good|+|h1*first| := abs_add_le ..
      _ ≤ C*w+(k*eps)*(B*(X*w)) := add_le_add hg hterm
      _ ≤ K*w := by
        change _ ≤ (C+k*B)*(1+eps*X)*w
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hC he) hX.le) hw,
          mul_nonneg (mul_nonneg hk hB) hw]
  have HB (p q : ℝ) (h : p+(a+1) = q) : U^p ≤ X*U^q := by
    simpa only [h] using hExp p
  have hRup : U^(a+2)+V^(2*m-1) ≤ X*wr := by
    have hh := HB (a+2) (2*a+3) (by ring)
    dsimp only [wr]
    nlinarith only [hh,hVrad,mul_nonneg (mul_nonneg hX.le (Real.rpow_nonneg hU.le (a+2))) hW]
  have hMup : U^(a+1) ≤ X*wm := by
    have hh := HB (a+1) (2*a+2) (by ring)
    dsimp only [wm]
    nlinarith only [hh,mul_nonneg (mul_nonneg hX.le hW) (Real.rpow_nonneg hU.le (a+1))]
  have hFup : U^(a+3/2)+V^(m-1) ≤ X*wf := by
    have hh := HB (a+3/2) (2*a+5/2) (by ring)
    dsimp only [wf]
    linarith only [hh,hVphi]
  refine ⟨upper hwr hR hgr (hrv.trans (mul_le_mul_of_nonneg_left hRup hB)),?_,
    upper hwf hF hgf (hsf.trans (mul_le_mul_of_nonneg_left hFup hB))⟩
  have h := upper hwm hL hgl (hlm.trans (mul_le_mul_of_nonneg_left hMup hB))
  rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h,abs_nonneg L]

end CriticalCollapse.RrChainE
