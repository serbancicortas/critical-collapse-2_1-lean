module

public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryAlgebra
public import CriticalCollapse.Proofs.ExtOwnerD.RestrictedEquations

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-TOP: the fourth radius
jet follows algebraically by twice differentiating the actual outgoing
Raychaudhuri equation, using scalar/log-lapse jets only through order three. -/
theorem fourth_radius_of_third_bounds {Λ β C K : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (_hI : I.OrdConnected) (hJ : J.OrdConnected)
    (_hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution 3 Λ (I ×ˢ J) Ω2 r φ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hu : p.1 ≠ 0)
    (hr : ∀ j ≤ 3, |((partialV (I ×ˢ J))^[j] r) p| ≤ C*|p.1|^((j:ℝ)*β+1))
    (hφ : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((partialV (I ×ˢ J))^[j] φ) p| ≤ K*|p.1|^((j:ℝ)*β))
    (hω : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((partialV (I ×ˢ J))^[j] (fun q => Real.log (Ω2 q))) p| ≤ K*|p.1|^((j:ℝ)*β)) :
    |((partialV (I ×ˢ J))^[4] r) p| ≤ (4*K*C+16*C*K^2)*|p.1|^(4*β+1) := by
  let D := I ×ˢ J
  let ω := fun q => Real.log (Ω2 q)
  let x := |p.1|
  let t := x^β
  have hx : 0 < x := abs_pos.mpr hu
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have hpow (j : ℕ) : t^j = x^((j:ℝ)*β) := by
    dsimp [t]; rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  have hscale (j : ℕ) : x*t^j = x^((j:ℝ)*β+1) := by
    rw [hpow,Real.rpow_add hx,Real.rpow_one]; ring
  let jet := fun f j => ((partialV D)^[j] f) p
  have hωc : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hωv : ContDiffOn ℝ 2 (partialV D ω) D := Calc.contDiffOn_partialV hs.2.1 hωc
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hs.2.1
    (hs.2.2.2.1.of_le (by norm_num))
  have hφv : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.2.1
  have hrc : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hid : EqOn (partialV D (partialV D r))
      (fun q => partialV D ω q*partialV D r q+
        (-1)*(r q*(partialV D φ q*partialV D φ q))) D := by
    intro q hq
    have hh := Bnc04b.auxiliaryRadius_constraint hs hq
    dsimp only [ω]
    linear_combination hh
  have hnormal := Calc.iterate_partialV_congr 2 hid hp
  rw [Bnc04b.auxiliaryNormal_add hs.2.1 2 (hωv.mul hrv)
      (contDiffOn_const.mul (hrc.mul (hφv.mul hφv))) p hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hs.2.1 hωv hrv hp,
    Bnc04b.auxiliaryNormal_const_mul hs.2.1 2 (-1) (hrc.mul (hφv.mul hφv)) p hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hs.2.1 hrc (hφv.mul hφv) hp] at hnormal
  have heq : jet r 4 =
      Bnc04b.auxiliaryJetProduct 2 (fun j => jet ω (j+1)) (fun j => jet r (j+1)) -
        Bnc04b.auxiliaryJetProduct 2 (jet r)
          (fun j => Bnc04b.auxiliaryJetProduct j (fun i => jet φ (i+1)) (fun i => jet φ (i+1))) := by
    change jet r 4 = _ at hnormal
    simp only [sub_eq_add_neg]
    rw [hnormal]
    simp only [neg_one_mul]
    congr 2
    apply Bnc04b.auxiliaryJetProduct_congr (fun j hj => rfl)
    intro j hj
    have hc : ContDiffOn ℝ j (partialV D φ) D := hφv.of_le (by exact_mod_cast hj)
    rw [Bnc04b.auxiliaryNormal_product hJ hJn hs.2.1 hc hc hp]
    apply Bnc04b.auxiliaryJetProduct_congr <;> intro i hi <;>
      simp only [jet,Function.iterate_succ_apply,D]
  have hrj : ∀ j ≤ 3, |jet r j| ≤ C*x*t^j := by
    intro j hj; rw [mul_assoc,hscale]; exact hr j hj
  have hfj : ∀ j ≤ 2, |jet φ (j+1)| ≤ K*t*t^j := by
    intro j hj
    rw [show K*t*t^j = K*t^(j+1) by rw [pow_succ]; ring,hpow]
    exact hφ (j+1) (by omega) (by omega)
  have hwj : ∀ j ≤ 2, |jet ω (j+1)| ≤ K*t*t^j := by
    intro j hj
    rw [show K*t*t^j = K*t^(j+1) by rw [pow_succ]; ring,hpow]
    exact hω (j+1) (by omega) (by omega)
  have hrj' : ∀ j ≤ 2, |jet r (j+1)| ≤ (C*x*t)*t^j := by
    intro j hj
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hrj (j+1) (by omega)
  have hfirst := boundary_convolution_bound (n := 2) (by positivity : 0 ≤ K*t)
    (by positivity : 0 ≤ C*x*t) ht.le _ _ hwj hrj'
  have hsquare : ∀ j ≤ 2,
      |Bnc04b.auxiliaryJetProduct j (fun i => jet φ (i+1)) (fun i => jet φ (i+1))| ≤
        (4*K^2*t^2)*t^j := by
    intro j hj
    have hh := boundary_convolution_bound (n := j) (by positivity : 0 ≤ K*t)
      (by positivity : 0 ≤ K*t) ht.le _ _ (fun i hi => hfj i (hi.trans hj))
      (fun i hi => hfj i (hi.trans hj))
    have hp2 : (2:ℝ)^j ≤ 4 := by
      have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
      norm_num at hh'
      exact hh'
    apply hh.trans
    calc
      _ ≤ 4*(K*t)*(K*t)*t^j := by gcongr
      _ = _ := by ring
  have hsecond := boundary_convolution_bound (n := 2) (by positivity : 0 ≤ C*x)
    (by positivity : 0 ≤ 4*K^2*t^2) ht.le _ _ (fun j hj => hrj j (by omega)) hsquare
  change |jet r 4| ≤ _
  rw [heq]
  have hh := (abs_sub _ _).trans (add_le_add hfirst hsecond)
  apply hh.trans_eq
  norm_num
  rw [show 4*(K*t)*(C*x*t)*t^2+4*(C*x)*(4*K^2*t^2)*t^2 =
    (4*K*C+16*C*K^2)*(x*t^4) by ring,hscale]
  norm_num [x]

end CriticalCollapse.ExtOwnerD
