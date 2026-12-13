module

public import CriticalCollapse.Proofs.EpsChainB.RealResidualIntegral
public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory RiiEps

/-- RR64B-CLOSE §3.3 row 9, for the first-strip existence node:
the incoming Cauchy–Schwarz factor for the physical residual on a single
negative slice. The two monomials integrate from opposite endpoints. -/
theorem realFirstStrip_incomingResidualSlice
    {m u s W C : ℝ} {F e : ℝ → ℝ} (hm : (199/50 : ℝ) ≤ m)
    (hus : u ≤ s) (hs : s < 0) (hW : W < 0) (hC : 0 ≤ C)
    (hF : ContinuousOn F (Icc u s)) (he : ContinuousOn e (Icc u s))
    (hbound : ∀ t ∈ Icc u s,
      (-t)*(-W)^(4*m-2)*F t^2 ≤
        C*((-t)^(2-2*alphaParameter m)*(-W)^(2*m-2)+
          (-t)^(2*squareParameter m+1))) :
    let a := squareParameter m
    let α := alphaParameter m
    (-W)^(2*m-1)*(∫ t in u..s, (-t)^a*|F t*e t|) ≤
      Real.sqrt (∫ t in u..s, (-t)^a*e t^2) *
        (Real.sqrt (8*C)*(-W)^(m-1)*(-s)^((a+2-2*α)/2) +
          Real.sqrt C*(-u)^((3*a+1)/2)) := by
  intro a α
  obtain ⟨ha0,ha1,hα0,hα1,hrest⟩ := real_bulk_ranges hm
  have hsing : (1/8 : ℝ) ≤ -(a+1-2*α)-1 := by
    dsimp [a,α]
    linarith
  have hreg : 1 ≤ 3*a+1 := by dsimp [a]; linarith
  have ht0 (t : ℝ) (ht : t ∈ Icc u s) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hs)
  have hpow (p : ℝ) : ContinuousOn (fun t : ℝ => (-t)^p) (Icc u s) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (ht0 t ht).ne')
  let f := fun t : ℝ => (-t)^(a/2)*((-W)^(2*m-1)*|F t|)
  let g := fun t : ℝ => (-t)^(a/2)*|e t|
  have hf : ContinuousOn f (Icc u s) := (hpow _).mul (continuousOn_const.mul hF.abs)
  have hg : ContinuousOn g (Icc u s) := (hpow _).mul he.abs
  let X := (-W)^(2*m-2)*(-s)^(a+2-2*α)
  let Y := (-u)^(3*a+1)
  have hX : 0 ≤ X := mul_nonneg
    (Real.rpow_nonneg (neg_pos.mpr hW).le _) (Real.rpow_nonneg (neg_pos.mpr hs).le _)
  have hY : 0 ≤ Y := by dsimp [Y]; exact Real.rpow_nonneg (neg_pos.mpr (hus.trans_lt hs)).le _
  have hrr (x : ℝ) (hx : 0 < x) (p : ℝ) : (x^p)^2 = x^(2*p) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    norm_num
    ring
  have hFpoint (t : ℝ) (ht : t ∈ Icc u s) :
      f t^2 ≤ C*((-W)^(2*m-2)*(-t)^(a+1-2*α)+(-t)^(3*a)) := by
    have hfirst : (-t)^(a-1)*(-t) = (-t)^a := by
      rw [← Real.rpow_add_one (ht0 t ht).ne']
      congr 1
      ring
    dsimp [f]
    rw [mul_pow,mul_pow,sq_abs,hrr _ (ht0 t ht),hrr _ (neg_pos.mpr hW),
      show 2*(a/2) = a by ring, show 2*(2*m-1) = 4*m-2 by ring]
    calc
      _ = (-t)^(a-1)*((-t)*(-W)^(4*m-2)*F t^2) := by rw [← hfirst]; ring
      _ ≤ (-t)^(a-1)*(C*((-t)^(2-2*α)*(-W)^(2*m-2)+(-t)^(2*a+1))) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.rpow_nonneg (ht0 t ht).le _)
      _ = C*((-W)^(2*m-2)*((-t)^(a-1)*(-t)^(2-2*α))+
            (-t)^(a-1)*(-t)^(2*a+1)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (ht0 t ht), ← Real.rpow_add (ht0 t ht),
          show a-1+(2-2*α) = a+1-2*α by ring,show a-1+(2*a+1) = 3*a by ring]
  have hmajor : ContinuousOn (fun t => C*((-W)^(2*m-2)*(-t)^(a+1-2*α)+(-t)^(3*a)))
      (Icc u s) := continuousOn_const.mul
        ((continuousOn_const.mul (hpow _)).add (hpow _))
  have hFint := intervalIntegral.integral_mono_on (μ := volume) hus
    ((hf.pow 2).intervalIntegrable_of_Icc hus) (hmajor.intervalIntegrable_of_Icc hus) hFpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hpow (a+1-2*α)).intervalIntegrable_of_Icc hus |>.const_mul _)
      ((hpow (3*a)).intervalIntegrable_of_Icc hus), intervalIntegral.integral_const_mul] at hFint
  have hI₁ := negative_power_integral_lower_endpoint hus hs
    (show a+1-2*α < -1 by linarith)
  have hI₁' : (∫ t in u..s, (-t)^(a+1-2*α)) ≤ 8*(-s)^(a+2-2*α) := by
    apply hI₁.trans
    rw [show a+1-2*α+1 = a+2-2*α by ring, div_le_iff₀ (by linarith : 0 < -(a+1-2*α)-1)]
    have hp := Real.rpow_nonneg (neg_pos.mpr hs).le (a+2-2*α)
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hsing)]
  have hI₂ := negative_power_integral_upper (a := u) (b := s) (p := 3*a)
    (by linarith) hs.le
  have hI₂' : (∫ t in u..s, (-t)^(3*a)) ≤ Y :=
    hI₂.trans (div_le_self hY hreg)
  have hFint' : (∫ t in u..s, f t^2) ≤ 8*C*X+C*Y := by
    refine hFint.trans ?_
    dsimp [X]
    calc
      _ ≤ C*((-W)^(2*m-2)*(8*(-s)^(a+2-2*α))+Y) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hI₁'
          (Real.rpow_nonneg (neg_pos.mpr hW).le _)) hI₂') hC
      _ = _ := by ring
  have hG : (∫ t in u..s, g t^2) = ∫ t in u..s, (-t)^a*e t^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hus] at ht
    dsimp [g]
    rw [mul_pow,sq_abs,hrr _ (ht0 t ht),show 2*(a/2) = a by ring]
  have hFG : (∫ t in u..s, f t*g t) = (-W)^(2*m-1)*(∫ t in u..s, (-t)^a*|F t*e t|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hus] at ht
    dsimp [f,g]
    have hh : (-t)^(a/2)*(-t)^(a/2) = (-t)^a := by
      rw [← Real.rpow_add (ht0 t ht)]
      congr 1
      ring
    rw [abs_mul, ← hh]
    ring
  have hg0 : 0 ≤ ∫ t in u..s, g t^2 :=
    intervalIntegral.integral_nonneg hus (fun _ _ => sq_nonneg _)
  have hS := (le_abs_self _).trans (Ri211.interval_abs_schwarz hus hf hg)
  rw [hFG] at hS
  have hSX : Real.sqrt X = (-W)^(m-1)*(-s)^((a+2-2*α)/2) := by
    dsimp [X]
    rw [Real.sqrt_mul (Real.rpow_nonneg (neg_pos.mpr hW).le _),
      Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (neg_pos.mpr hW).le, ← Real.rpow_mul (neg_pos.mpr hs).le]
    congr 2 <;> ring
  have hSY : Real.sqrt Y = (-u)^((3*a+1)/2) := by
    dsimp [Y]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (neg_pos.mpr (hus.trans_lt hs)).le]
    congr 1
    ring
  refine hS.trans ?_
  rw [Real.sqrt_mul' _ hg0, mul_comm, hG]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt (8*C*X+C*Y) := Real.sqrt_le_sqrt hFint'
    _ ≤ Real.sqrt (8*C*X)+Real.sqrt (C*Y) := by
      have h₁ : 0 ≤ 8*C*X := by positivity
      have h₂ : 0 ≤ C*Y := mul_nonneg hC hY
      refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt h₁, Real.sq_sqrt h₂,
        mul_nonneg (Real.sqrt_nonneg (8*C*X)) (Real.sqrt_nonneg (C*Y))]
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 8*C),Real.sqrt_mul hC,hSX,hSY,mul_assoc]

/-- RR64B-CLOSE §3.3 row 9, for the first-strip existence node:
integrate the residual paired with the incoming derivative on the
actual real-power curve. The coefficient is uniform for m in the
perturbed-index window and independent of the slice energy exponent. -/
theorem realFirstStrip_incomingResidualIntegral
    {n m u V K Kmax C δ : ℝ} {s : ℝ → ℝ} {F e : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hml : n-0.02 ≤ m) (hmn : m ≤ n)
    (hu : u < 0) (hu1 : -1 ≤ u) (hV : V < 0)
    (hK : 0 < K) (hKmax : K ≤ Kmax) (hC : 0 ≤ C) :
    let a := squareParameter m
    let α := alphaParameter m
    let β := 2-α
    let W₀ := -(K*(-u)^β)
    W₀ ≤ V →
    (∀ W ∈ Icc W₀ V, u ≤ s W ∧ s W < 0 ∧ -(K*(-s W)^β) = W) →
    (∀ W ∈ Icc W₀ V, ContinuousOn (fun t => F (t,W)) (Icc u (s W))) →
    (∀ W ∈ Icc W₀ V, ContinuousOn (fun t => e (t,W)) (Icc u (s W))) →
    (∀ W ∈ Icc W₀ V, ∀ t ∈ Icc u (s W),
      (-t)*(-W)^(4*m-2)*F (t,W)^2 ≤
        C*((-t)^(2-2*α)*(-W)^(2*m-2)+(-t)^(2*a+1))) →
    (∀ W ∈ Icc W₀ V, (∫ t in u..s W, (-t)^a*e (t,W)^2) ≤ (-u)^δ) →
    (∫ W in W₀..V, (-W)^(2*m-1)*(∫ t in u..s W, (-t)^a*|F (t,W)*e (t,W)|)) ≤
      (Real.sqrt (8*C)*(max 1 Kmax)^(2*n)+Real.sqrt C*(max 1 Kmax)^(2*n)) *
        (-u)^(δ/2+a+2-α) := by
  intro a α β W₀ hW₀ hs hF he hbound henergy
  have hm := real_parameter_lower hn hml
  have hm0 : 0 < m := by linarith
  obtain ⟨ha0,ha1,hα0,hα1,_⟩ := real_bulk_ranges hm
  have hβid : 2*m*β = a+2 := (real_parameter_identities hm0).2.1
  have ha0' : 0 < a := by dsimp [a]; linarith
  have hβ : 0 < β := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m by positivity) h
    linarith
  let z := (a+2-2*α)/2
  let q := 1+a/β
  let H := (max 1 Kmax)^n
  have hH : 1 ≤ H := Real.one_le_rpow (le_max_left _ _) (by linarith)
  have hz : z ≤ 0 := by dsimp [z,a,α]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; exact le_add_of_nonneg_right (div_nonneg ha0'.le hβ.le)
  have hqβ : β*q = a+β := by dsimp [q]; field_simp; ring
  have hzβ : z/β = q-m := by
    apply (div_eq_iff hβ.ne').2
    dsimp [z,β] at hqβ hβid ⊢
    linarith only [hqβ,hβid]
  have hqn : q ≤ n := by
    linarith only [hzβ,div_nonpos_of_nonpos_of_nonneg hz hβ.le,hmn]
  have hKpow {b : ℝ} (hb : 0 ≤ b) (hbn : b ≤ n) : K^b ≤ H :=
    (Real.rpow_le_rpow hK.le (hKmax.trans (le_max_right _ _)) hb).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hbn)
  have hx : 0 < -u := neg_pos.mpr hu
  have hx1 : -u ≤ 1 := by linarith
  have hpower (W : ℝ) (hW : W ∈ Icc W₀ V) :
      (-W)^(m-1)*(-s W)^z = K^(-z/β)*(-W)^(q-1) := by
    have hw : 0 < -W := neg_pos.mpr (hW.2.trans_lt hV)
    have hsp : 0 < -s W := neg_pos.mpr (hs W hW).2.1
    have hsβ : (-s W)^β = (-W)/K := by
      apply (eq_div_iff hK.ne').2
      linarith only [(hs W hW).2.2]
    have hsz : (-s W)^z = ((-s W)^β)^(z/β) := by
      rw [← Real.rpow_mul hsp.le]
      congr 1
      field_simp
    rw [hsz,hsβ,Real.div_rpow hw.le hK.le,div_eq_mul_inv,
      ← Real.rpow_neg hK.le, ← neg_div]
    calc
      _ = K^(-z/β)*((-W)^(m-1)*(-W)^(z/β)) := by ring
      _ = _ := by rw [← Real.rpow_add hw,hzβ,show m-1+(q-m) = q-1 by ring]
  let M := Real.sqrt (8*C)*H
  let N := Real.sqrt C*(-u)^((3*a+1)/2)
  let G := fun W : ℝ => (-u)^(δ/2)*(M*(-W)^(q-1)+N)
  have hG : ContinuousOn G (Icc W₀ V) := continuousOn_const.mul
    ((continuousOn_const.mul (continuousOn_id.neg.rpow_const
      (fun W hW => Or.inl (neg_pos.mpr (hW.2.trans_lt hV)).ne'))).add continuousOn_const)
  have hMg : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hNg : 0 ≤ N := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx.le _)
  have hmajor (W : ℝ) (hW : W ∈ Icc W₀ V) :
      (-W)^(2*m-1)*(∫ t in u..s W, (-t)^a*|F (t,W)*e (t,W)|) ≤ G W := by
    obtain ⟨hus,hs0,_⟩ := hs W hW
    have hv : 0 < -W := neg_pos.mpr (hW.2.trans_lt hV)
    have hS := realFirstStrip_incomingResidualSlice hm hus hs0 (hW.2.trans_lt hV) hC
      (hF W hW) (he W hW) (hbound W hW)
    dsimp only at hS
    rw [mul_assoc (Real.sqrt (8*C))] at hS
    change _ ≤ Real.sqrt (∫ t in u..s W, (-t)^a*e (t,W)^2) *
      (Real.sqrt (8*C)*((-W)^(m-1)*(-s W)^z)+N) at hS
    -- Put the real-power product next to its curve identity.
    have hS' :
        (-W)^(2*m-1)*(∫ t in u..s W, (-t)^a*|F (t,W)*e (t,W)|) ≤
          Real.sqrt (∫ t in u..s W, (-t)^a*e (t,W)^2) *
            (Real.sqrt (8*C)*(K^(-z/β)*(-W)^(q-1))+N) := by
      simpa only [hpower W hW] using hS
    refine hS'.trans ?_
    have hp := hKpow (b := -z/β) (div_nonneg (neg_nonneg.mpr hz) hβ.le)
      (by rw [neg_div,hzβ]; linarith)
    have hh : Real.sqrt ((-u)^δ) = (-u)^(δ/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
      congr 1
      ring
    apply mul_le_mul
    · rw [← hh]
      exact Real.sqrt_le_sqrt (henergy W hW)
    · dsimp [M]
      rw [mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hv.le _))
        (Real.sqrt_nonneg _)) _
    · positivity
    · positivity
  have hdom := nonnegative_intervalIntegral_le hW₀
    (fun W hW => mul_nonneg (Real.rpow_nonneg (neg_pos.mpr (hW.2.trans_lt hV)).le _)
      (intervalIntegral.integral_nonneg (hs W hW).1 (fun t ht =>
        mul_nonneg (Real.rpow_nonneg (neg_pos.mpr (ht.2.trans_lt (hs W hW).2.1)).le _)
          (abs_nonneg _)))) hG hmajor
  have houter (b : ℝ) (hb : 1 ≤ b) (hbn : b ≤ n) :
      (∫ W in W₀..V, (-W)^(b-1)) ≤ H*(-u)^(β*b) := by
    have hI := negative_power_integral_upper (a := W₀) (b := V) (p := b-1)
      (by linarith) hV.le
    rw [sub_add_cancel] at hI
    apply hI.trans
    rw [neg_neg,Real.mul_rpow hK.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    exact (div_le_self (by positivity) hb).trans
      (mul_le_mul_of_nonneg_right (hKpow (by linarith) hbn) (Real.rpow_nonneg hx.le _))
  have hI₁ := houter q hq1 hqn
  rw [hqβ] at hI₁
  have hI₂ := houter 1 le_rfl (by linarith)
  simp only [sub_self,Real.rpow_zero,mul_one] at hI₂
  have hpow : ContinuousOn (fun W : ℝ => (-W)^(q-1)) (Icc W₀ V) :=
    continuousOn_id.neg.rpow_const (fun W hW => Or.inl (neg_pos.mpr (hW.2.trans_lt hV)).ne')
  refine hdom.trans ?_
  dsimp [G]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hpow.intervalIntegrable_of_Icc hW₀).const_mul M)
      intervalIntegrable_const, intervalIntegral.integral_const_mul]
  have hlen : (∫ _W in W₀..V, N) = N*(∫ _W in W₀..V, (1:ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [mul_one]
  rw [hlen]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hI₁ hMg) (mul_le_mul_of_nonneg_left hI₂ hNg))
    (Real.rpow_nonneg hx.le _)).trans ?_
  have hweak : a+β ≤ (3*a+1)/2+β := by linarith
  have hHH : H*H = (max 1 Kmax)^(2*n) := by
    dsimp [H]
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),show n+n = 2*n by ring]
  have hh₁ : M*(H*(-u)^(a+β)) = Real.sqrt (8*C)*(H*H)*(-u)^(a+β) := by
    dsimp [M]
    ring
  have hh₂ : N*(H*(-u)^β) =
      Real.sqrt C*H*(-u)^((3*a+1)/2+β) := by
    dsimp [N]
    rw [Real.rpow_add hx]
    ring
  rw [hh₁,hh₂,← hHH]
  calc
    _ ≤ (-u)^(δ/2)*
        (Real.sqrt (8*C)*(H*H)*(-u)^(a+β)+Real.sqrt C*(H*H)*(-u)^(a+β)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
      apply add_le_add_right
      have hp := Real.rpow_le_rpow_of_exponent_ge hx hx1 hweak
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hH)
            (Real.sqrt_nonneg _)) (Real.rpow_nonneg hx.le _))
    _ = _ := by
      rw [show δ/2+a+2-α = δ/2+(a+β) by dsimp [β]; ring, Real.rpow_add hx (δ/2) (a+β)]
      ring

end CriticalCollapse.EpsChainB
