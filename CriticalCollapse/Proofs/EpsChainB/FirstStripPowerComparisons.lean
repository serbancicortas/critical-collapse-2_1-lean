module

public import CriticalCollapse.Proofs.RrChainC.FirstStripUniformCoefficients
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem

/-- RR-64-B1, source L.1548–1559 and L.1680–1685. The preliminary
two-sided physical comparisons give the C0 lapse and outgoing radius
comparisons on the actual power image, using the exact real-index
Jacobian. The lapse function displayed here is the source power-chart
metric coefficient. -/
theorem firstStrip_powerComparisons (n : ℕ) (c Λ : ℝ) (hn : 4 ≤ n)
    (hc : c^2 = 1-1/(2*(n:ℝ))) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E₀ > 0, ∃ Cₗ > 0, ∃ Cᵤ > 0,
    ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
      let γ := Model2.renormLapse S Ω r
      IsDoubleNullSolution 3 Λ S Ω r φ →
      (∀ p ∈ S,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV S r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
      ∀ q ∈ E,
        let W := |q.1|^(a+2)+|q.2|^(2*m-1)
        Cₗ*W ≤ partialV E (r ∘ w) q ∧ partialV E (r ∘ w) q ≤ Cᵤ*W ∧
        Cₗ*|q.1|^a ≤ O q ∧ O q ≤ Cᵤ*|q.1|^a := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc' : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by rw [hc]; field_simp [show (n:ℝ) ≠ 0 by positivity]
  obtain ⟨U,hU,gl,hgl,gh,hgh,dl,hdl,dh,hdh,HC⟩ := RrChainC.rr64b1_uniformWeakCoefficients hn hΛ
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  let Cₗ := min dl (gl*dl)
  let Cᵤ := 2*(n:ℝ)*max dh (gh*dh)
  refine ⟨U,hU,min EW (1/16),lt_min hEW (by norm_num),Cₗ,lt_min hdl (mul_pos hgl hdl),
    Cᵤ,by dsimp [Cᵤ]; positivity,?_⟩
  intro eps he uIn hu Ω r φ t d a b m β S E w O γ hSol hWeak q hq W
  obtain ⟨ha,ha₁,_,hmN,_⟩ := HW c hc eps
    ⟨he.1.le,he.2.le.trans (min_le_left _ _)⟩
  have hb : 0 < b := sub_pos.mpr ha₁
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hdn := sq_pos_iff.mp ha₀
  obtain ⟨p,hp,rfl⟩ := hq
  have hpV := firstStrip_negativeOutgoing hΛ he.1 hdn p hp
  have hR := Eps290.regionIIEps_mem_regionII (uEps_neg he.1) hp.1 hpV
  have H := HC hc' ⟨he.1.le,he.2.le.trans (min_le_right _ _)⟩ hu p hR
    (Ω p) (partialV S r p) (hWeak p hp).1 (hWeak p hp).2
  have hdV := (firstStripPower_partials (f := r) hΛ he.1 hdn ha₁ hSol p hp
    (hSol.2.2.2.1.differentiableOn (by norm_num) p hp)).2
  have hη : w (p.1,negativePowerChart b p.2) = p := by
    dsimp only [w]
    rw [negativePowerChart_inverse hb.ne' hpV]
  have hY := abs_pos.mpr hpV.ne
  have hJ : (b*(-p.2)^(b-1))⁻¹ = 2*m*|p.2|^a := by
    have HJ := firstStripPower_reciprocalJacobian (v := p.2) ha₁
    change 2*m*|p.2|^a = ((1/(2*m))*|p.2|^(1/(2*m)-1))⁻¹ at HJ
    rw [firstStripPower_exponent ha₁,abs_of_neg hpV] at HJ
    simpa only [abs_of_neg hpV] using HJ.symm
  have hWp : W = |p.1|^(a+2)+|p.2|^a := by
    have hExp : b*(2*m-1) = a := by
      dsimp only [m]
      field_simp [hb.ne']
      dsimp only [b]
      ring
    dsimp only [W,Prod.fst,Prod.snd,negativePowerChart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hpV.le) _),
      ← Real.rpow_mul (neg_nonneg.mpr hpV.le),hExp,abs_of_neg hpV]
  have hmL : 1 ≤ 2*m := by
    change 1 ≤ 2*(1/(2*b))
    rw [mul_one_div,le_div_iff₀ (by positivity : 0 < 2*b)]
    dsimp only [b]
    linarith
  have hmN' : 2*m ≤ 2*(n:ℝ) := mul_le_mul_of_nonneg_left hmN (by norm_num)
  have hInv : |p.2|^a*|p.2|^(-a) = 1 := by
    rw [← Real.rpow_add hY,add_neg_cancel,Real.rpow_zero]
  have hRadProd (l : ℝ) :
      (2*m*|p.2|^a)*(l*(1+|p.1|^(a+2)*|p.2|^(-a))) = 2*m*l*W := calc
    _ = 2*m*l*(|p.2|^a+|p.1|^(a+2)*(|p.2|^a*|p.2|^(-a))) := by ring
    _ = _ := by rw [hInv,hWp]; ring
  have hLapseProd (l : ℝ) :
      (l*(|p.1|^a*|p.2|^(-a)))*(2*m*|p.2|^a) = 2*m*l*|p.1|^a := calc
    _ = 2*m*l*|p.1|^a*(|p.2|^a*|p.2|^(-a)) := by ring
    _ = _ := by rw [hInv,mul_one]
  have hdVl := mul_le_mul_of_nonneg_left H.2.1.1 (show 0 ≤ 2*m*|p.2|^a by positivity)
  have hdVu := mul_le_mul_of_nonneg_left H.2.1.2 (show 0 ≤ 2*m*|p.2|^a by positivity)
  have hOl := mul_le_mul_of_nonneg_right H.2.2.1 (show 0 ≤ 2*m*|p.2|^a by positivity)
  have hOu := mul_le_mul_of_nonneg_right H.2.2.2 (show 0 ≤ 2*m*|p.2|^a by positivity)
  change (2*m*|p.2|^a)*(dl*(1+|p.1|^(a+2)*|p.2|^(-a))) ≤ _ at hdVl
  change _ ≤ (2*m*|p.2|^a)*(dh*(1+|p.1|^(a+2)*|p.2|^(-a))) at hdVu
  rw [hRadProd] at hdVl hdVu
  change ((gl*dl)*(|p.1|^a*|p.2|^(-a)))*(2*m*|p.2|^a) ≤ _ at hOl
  change _ ≤ ((gh*dh)*(|p.1|^a*|p.2|^(-a)))*(2*m*|p.2|^a) at hOu
  rw [hLapseProd] at hOl hOu
  have hO : O (p.1,negativePowerChart b p.2) = Ω p*(2*m*|p.2|^a) := by
    change Ω (w (p.1,negativePowerChart b p.2)) /
      (b*(-(w (p.1,negativePowerChart b p.2)).2)^(b-1)) = _
    rw [hη,div_eq_mul_inv,hJ]
  have hl (l : ℝ) (hl₀ : 0 ≤ l) (hl : Cₗ ≤ l) : Cₗ ≤ 2*m*l :=
    hl.trans (le_mul_of_one_le_left hl₀ hmL)
  have hu' (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ max dh (gh*dh)) : 2*m*x ≤ Cᵤ :=
    mul_le_mul hmN' hx hx₀ (by positivity)
  rw [hdV,hO]
  exact ⟨(mul_le_mul_of_nonneg_right (hl dl hdl.le (min_le_left _ _)) (by rw [hWp]; positivity)).trans hdVl,
    hdVu.trans (mul_le_mul_of_nonneg_right (hu' dh hdh.le (le_max_left _ _)) (by rw [hWp]; positivity)),
    (mul_le_mul_of_nonneg_right (hl (gl*dl) (mul_pos hgl hdl).le (min_le_right _ _)) (by positivity)).trans hOl,
    hOu.trans (mul_le_mul_of_nonneg_right (hu' (gh*dh) (mul_pos hgh hdh).le (le_max_right _ _)) (by positivity))⟩

end CriticalCollapse.EpsChainB
