module

public import CriticalCollapse.Proofs.Ria279.ClippedPowerCutoffEight
public import CriticalCollapse.Proofs.Ri211.EnergyConversion

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Ri211 Riabc272 Ria279

/-- Graph node R63B-3 (RR-63B-STEPS L156–160): the three clipped
bulk weights and the cone flux weight in the improved energy inequality
absorb into one half of the bootstrap weight. The cutoff is chosen
before the admissible parameter, epsilon, cone and point. -/
theorem r63b3_clippedA1Absorption {n : ℕ} {Λ Q F : ℝ} (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hQ : 0 < Q) (hF : 0 ≤ F) :
    ∃ U > 0, U ≤ 1 ∧ ∀ d K x y r : ℝ, (d,K) ∈ campaignParameters n Λ →
      0 < y → y ≤ x → x ≤ U → 0 ≤ r → r ≤ x → K*x^(d+2) ≤ y →
      let δ := (1-d)*(3+2*d)/2
      F*(r*x^(2*δ)) + Q*(r*x^(δ+2-d*(d+1)) +
        r^2*x^(δ/2)*(x/y)^(d-1/2) + r*x^(1+δ/2)*Real.sqrt (Real.log (x/y))) ≤
        (1/2)*r*x^δ := by
  let S := campaignParameters n Λ
  let δ := fun d : ℝ => (1-d)*(3+2*d)/2
  let β := fun d : ℝ => 1-δ d/2-7/16
  let A := fun p : ℝ × ℝ => 2*(F+Q*(1+p.2^(1/2-p.1)+energyLogConstant p.2))
  let m := fun p : ℝ × ℝ => min (δ p.1/2) (min (2-p.1*(p.1+1)) (β p.1))
  obtain ⟨hS,hparams⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  have hAc : ContinuousOn A S := by
    intro p hp
    have hk := (hparams hp).2.2
    have hpow : ContinuousWithinAt (fun p : ℝ × ℝ => p.2^(1/2-p.1)) S p :=
      continuousWithinAt_snd.rpow (continuousWithinAt_const.sub continuousWithinAt_fst) (Or.inl hk.ne')
    have hlog : ContinuousWithinAt (fun p : ℝ × ℝ => Real.log (1/p.2)) S p :=
      (continuousWithinAt_const.div continuousWithinAt_snd hk.ne').log
        (one_div_ne_zero hk.ne')
    have hLogWeight : ContinuousWithinAt (fun p : ℝ × ℝ => energyLogConstant p.2) S p :=
      ((continuousWithinAt_const.max hlog).sqrt).add continuousWithinAt_const
    exact continuousWithinAt_const.mul (continuousWithinAt_const.add
      (continuousWithinAt_const.mul ((continuousWithinAt_const.add hpow).add hLogWeight)))
  have hmc : ContinuousOn m S := by dsimp only [m,δ,β]; fun_prop
  have hAp (p : ℝ × ℝ) (hp : p ∈ S) : 0 < A p := by
    have hk := (hparams hp).2.2
    dsimp only [A,energyLogConstant]
    positivity
  have hmPos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < m p := by
    obtain ⟨hd,hd1,_⟩ := hparams hp
    have he := riaEs_exponent_margins hd hd1
    have hδmax : (7/16 : ℝ) ≤ 1-δ p.1 := he.2.1
    have hα : 0 < 2-p.1*(p.1+1) := by
      nlinarith only [mul_pos (sub_pos.mpr hd1) (show 0 < p.1+2 by linarith only [hd])]
    exact lt_min (half_pos he.1) (lt_min hα (by dsimp only [β]; linarith only [hδmax]))
  obtain ⟨U,hU,hU1,H⟩ := r63b3srcClipped_powerCutoff8 hS hAc hmc hAp hmPos
  refine ⟨U,hU,hU1,?_⟩
  intro d K x y r hp hy hyx hxU hr hrx hcurve δd
  have hx := hy.trans_le hyx
  have hx1 := hxU.trans hU1
  obtain ⟨hd,hd1,hK⟩ := hparams hp
  have hδ : 0 < δd := (riaEs_exponent_margins hd hd1).1
  have hmAbs : A (d,K)*x^(m (d,K)) ≤ 1 := H (d,K) hp x hx.le hxU
  have hpow {e : ℝ} (he : m (d,K) ≤ e) : x^e ≤ x^(m (d,K)) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 he
  have hδm : m (d,K) ≤ δd/2 := min_le_left _ _
  have h1m : m (d,K) ≤ 2-d*(d+1) := (min_le_right _ _).trans (min_le_left _ _)
  have h3m : m (d,K) ≤ β d := (min_le_right _ _).trans (min_le_right _ _)
  have hFlux : x^δd ≤ x^(m (d,K)) := hpow (hδm.trans (by linarith only [hδ]))
  have hP1 := hpow h1m
  have hP2 := hpow hδm
  have hP3 := hpow h3m
  have hX : r*(x/y)^(d-1/2) ≤ K^(1/2-d)*x^δd := by
    have hw := riaEs_weight_conversion hx hy hK hx.le le_rfl
      (by linarith only [hd] : 1/2 ≤ d) hcurve
    have he : Real.sqrt x*x^d*y^(1/2-d) = x*(x/y)^(d-1/2) := by
      calc
        _ = x^((1:ℝ)/2+d)*y^(1/2-d) := by rw [Real.sqrt_eq_rpow,Real.rpow_add hx]
        _ = (x*x^(d-1/2))*y^(1/2-d) := by
          rw [show (1:ℝ)/2+d = 1+(d-1/2) by ring,Real.rpow_add hx,Real.rpow_one]
        _ = _ := by
          rw [Real.div_rpow hx.le hy.le,div_eq_mul_inv (x^(d-1/2)) (y^(d-1/2)),← Real.rpow_neg hy.le,
            show -(d-1/2) = 1/2-d by ring]
          ring
    rw [he] at hw
    exact (mul_le_mul_of_nonneg_right hrx (by positivity)).trans hw
  have hL : x^(7/16:ℝ)*Real.sqrt (Real.log (x/y)) ≤ energyLogConstant K :=
    riaEs_log_weight hK hx hy hyx hx1 hd1.le le_rfl hcurve
  have hxδ : 0 ≤ r*x^δd := by positivity
  have hpowK : 0 ≤ K^(1/2-d) := by positivity
  have hlogK : 0 ≤ energyLogConstant K := by unfold energyLogConstant; positivity
  have hFlux' := mul_le_mul_of_nonneg_left hFlux (mul_nonneg hF hxδ)
  have hT1 := mul_le_mul_of_nonneg_left hP1 hxδ
  have hsplit : x^(1+δd/2) = x^δd*x^(β d)*x^(7/16:ℝ) := by
    rw [← Real.rpow_add hx,← Real.rpow_add hx]
    congr 1
    change 1+δ d/2 = δ d + (1-δ d/2-7/16) + 7/16
    ring
  have hT3 : r*x^(1+δd/2)*Real.sqrt (Real.log (x/y)) ≤
      (r*x^δd)*energyLogConstant K*x^(m (d,K)) := by
    rw [hsplit]
    calc
      _ = (r*x^δd*x^(β d))*(x^(7/16:ℝ)*Real.sqrt (Real.log (x/y))) := by ring
      _ ≤ (r*x^δd*x^(β d))*energyLogConstant K :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (r*x^δd)*energyLogConstant K*x^(β d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP3 (mul_nonneg hxδ hlogK)
  have hT1' : r*x^(δd+2-d*(d+1)) ≤ (r*x^δd)*x^(m (d,K)) := by
    rw [show δd+2-d*(d+1) = δd+(2-d*(d+1)) by ring,Real.rpow_add hx]
    simpa only [mul_assoc] using hT1
  have hFlux'' : F*(r*x^(2*δd)) ≤ F*(r*x^δd)*x^(m (d,K)) := by
    rw [show 2*δd = δd+δd by ring,Real.rpow_add hx]
    simpa only [mul_assoc] using hFlux'
  have hT2' : r^2*x^(δd/2)*(x/y)^(d-1/2) ≤
      (r*x^δd)*K^(1/2-d)*x^(m (d,K)) := by
    calc
      _ = (r*x^(δd/2))*(r*(x/y)^(d-1/2)) := by ring
      _ ≤ (r*x^(δd/2))*(K^(1/2-d)*x^δd) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (r*x^δd)*K^(1/2-d)*x^(δd/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP2 (mul_nonneg hxδ hpowK)
  have hBulk := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1' hT2') hT3) hQ.le
  have hFinal := mul_le_mul_of_nonneg_right hmAbs hxδ
  dsimp only [A,Prod.fst,Prod.snd] at hFinal
  nlinarith only [hBulk,hFlux'',hFinal]

end CriticalCollapse.RrChainA
