module

public import CriticalCollapse.Proofs.ExtOwnerB.IntegralBounds
public import CriticalCollapse.Proofs.ExtOwnerB.RectangleBounds

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set MeasureTheory

/-- Graph node P5IMP-DA2, first scalar cross term
(P51-P52-IMPROVE section 4.3): a pointwise mixed weight times the
outgoing L1 difference weight gives the precise V^(3/2) source term.
The small positive exponent is retained at index zero. -/
theorem mixed_pure_cross_integral {u b V A H α β q : ℝ}
    {f g : ℝ × ℝ → ℝ} (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hq : 0 < q) (hαβ : α+β=q-1)
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc u b ×ˢ Icc 0 V))
    (hpoint : ∀ s ∈ Icc u b, ∀ t ∈ Icc 0 V, |f (s,t)| ≤ A*|s|^α)
    (hpure : ∀ s ∈ Icc u b, (∫ t in 0..V, |g (s,t)|) ≤ H*V^(3/2:ℝ)*|s|^β) :
    |∫ s in u..b, ∫ t in 0..V, f (s,t)*g (s,t)| ≤
      (A*H/q)*V^(3/2:ℝ)*|u|^q := by
  have hspos (s : ℝ) (hs : s ∈ Icc u b) : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hb).ne
  let K := A*H*V^(3/2:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hen : ContinuousOn (fun s : ℝ => K*|s|^(q-1)) (Icc u b) :=
    continuousOn_const.mul (continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (ne_of_gt (hspos s hs))))
  have hinner : ∀ s ∈ Icc u b,
      (∫ t in 0..V, |f (s,t)*g (s,t)|) ≤ K*|s|^(q-1) := by
    intro s hs
    have hgc : ContinuousOn (fun t => g (s,t)) (Icc 0 V) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs,ht⟩)
    have hfc : ContinuousOn (fun t => f (s,t)) (Icc 0 V) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs,ht⟩)
    have hh := intervalIntegral.integral_mono_on (μ := volume) hV
      ((hfc.mul hgc).abs.intervalIntegrable_of_Icc hV)
      ((continuousOn_const.mul hgc.abs).intervalIntegrable_of_Icc hV)
      (fun t ht => show |f (s,t)*g (s,t)| ≤ A*|s|^α*|g (s,t)| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hpoint s hs t ht) (abs_nonneg _))
    dsimp only [Pi.mul_apply] at hh
    rw [intervalIntegral.integral_const_mul] at hh
    apply (hh.trans (mul_le_mul_of_nonneg_left (hpure s hs) (by positivity))).trans_eq
    dsimp only [K]
    rw [show A*|s|^α*(H*V^(3/2:ℝ)*|s|^β) = A*H*V^(3/2:ℝ)*(|s|^α*|s|^β) by ring,
      ← Real.rpow_add (hspos s hs),hαβ]
  have hh := rectangle_integral_bound hub hV (hf.mul hg) hen hinner
  rw [intervalIntegral.integral_const_mul] at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left (negative_power_integral hub hb hq) hK)).trans_eq
  dsimp [K]
  ring

/-- Graph node P5IMP-DA2, second scalar cross term
(P51-P52-IMPROVE section 4.3): incoming difference energy and a
pointwise pure scalar weight give the quadratic V term. -/
theorem incoming_pure_cross_integral {u b V P H q z : ℝ}
    {f g : ℝ × ℝ → ℝ} (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V)
    (hP : 0 ≤ P) (hH : 0 ≤ H) (hq : (1/2:ℝ) ≤ q)
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc u b ×ˢ Icc 0 V))
    (hpoint : ∀ s ∈ Icc u b, ∀ t ∈ Icc 0 V, |f (s,t)| ≤ P*|s|^q)
    (hflux : ∀ t ∈ Icc 0 V,
      (∫ s in u..b, |s| *(g (s,t))^2) ≤ (H*t*|u|^z)^2) :
    |∫ s in u..b, ∫ t in 0..V, f (s,t)*g (s,t)| ≤
      P*H*V^2*|u|^(q+z) := by
  have hx : 0 < |u| := abs_pos.mpr (hub.trans_lt hb).ne
  change |∫ s in u..b, ∫ t in 0..V, (f*g) (s,t)| ≤ _
  rw [rectangle_integral_swap hub hV (hf.mul hg)]
  have hswapf : ContinuousOn (fun p : ℝ × ℝ => f (p.2,p.1)) (Icc 0 V ×ˢ Icc u b) :=
    hf.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp => ⟨hp.2,hp.1⟩)
  have hswapg : ContinuousOn (fun p : ℝ × ℝ => g (p.2,p.1)) (Icc 0 V ×ˢ Icc u b) :=
    hg.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp => ⟨hp.2,hp.1⟩)
  let K := P*H*|u|^(q+z)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hinner : ∀ t ∈ Icc 0 V,
      (∫ s in u..b, |f (s,t)*g (s,t)|) ≤ K*t := by
    intro t ht
    have hfc : ContinuousOn (fun s => f (s,t)) (Icc u b) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,ht⟩)
    have hgc : ContinuousOn (fun s => g (s,t)) (Icc u b) :=
      hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,ht⟩)
    have hp : ContinuousOn (fun s : ℝ => |s|^q) (Icc u b) :=
      continuous_abs.continuousOn.rpow_const
        (fun s hs => Or.inl (ne_of_gt (abs_pos.mpr (hs.2.trans_lt hb).ne)))
    have hh := intervalIntegral.integral_mono_on (μ := volume) hub
      ((hfc.mul hgc).abs.intervalIntegrable_of_Icc hub)
      ((continuousOn_const.mul (hp.mul hgc.abs)).intervalIntegrable_of_Icc hub)
      (fun s hs => show |f (s,t)*g (s,t)| ≤ P*(|s|^q*|g (s,t)|) by
        rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_right (hpoint s hs t ht) (abs_nonneg (g (s,t)))])
    dsimp only [Pi.mul_apply] at hh
    rw [intervalIntegral.integral_const_mul] at hh
    have hc := weighted_energy_l1 hub hb hq
      (mul_nonneg (mul_nonneg hH ht.1) (Real.rpow_nonneg hx.le z)) hgc (hflux t ht)
    apply (hh.trans (mul_le_mul_of_nonneg_left hc hP)).trans_eq
    dsimp only [K]
    rw [show P*(|u|^q*(H*t*|u|^z)) = P*H*t*(|u|^q*|u|^z) by ring,← Real.rpow_add hx]
    ring
  have hh := rectangle_integral_bound hV hub (hswapf.mul hswapg)
    (continuousOn_const.mul continuousOn_id) hinner
  have hi : (∫ t in 0..V, K*t) = K*(V^2/2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp
  change |∫ t in 0..V, ∫ s in u..b, f (s,t)*g (s,t)| ≤ ∫ t in 0..V, K*t at hh
  rw [hi] at hh
  apply hh.trans
  dsimp only [K]
  nlinarith [mul_nonneg hK (sq_nonneg V)]

/-- Graph node P5IMP-DA2, lapse-source term
(P51-P52-IMPROVE section 4.3): the D2 pointwise lapse difference gives
its quadratic V contribution without loss at the negative endpoint. -/
theorem potential_cross_integral {u b V A q : ℝ} {f : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hA : 0 ≤ A) (hq : 1 ≤ q)
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hpoint : ∀ s ∈ Icc u b, ∀ t ∈ Icc 0 V, |f (s,t)| ≤ A*t*|s|^(q-1)) :
    |∫ s in u..b, ∫ t in 0..V, f (s,t)| ≤ A*V^2*|u|^q := by
  have hspos (s : ℝ) (hs : s ∈ Icc u b) : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hb).ne
  have hen : ContinuousOn (fun s : ℝ => A*V^2*|s|^(q-1)) (Icc u b) :=
    continuousOn_const.mul (continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (ne_of_gt (hspos s hs))))
  have hinner : ∀ s ∈ Icc u b, (∫ t in 0..V, |f (s,t)|) ≤ A*V^2*|s|^(q-1) := by
    intro s hs
    have hfc : ContinuousOn (fun t => f (s,t)) (Icc 0 V) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs,ht⟩)
    have hg : ContinuousOn (fun t => A*t*|s|^(q-1)) (Icc 0 V) :=
      (continuousOn_const.mul continuousOn_id).mul continuousOn_const
    have hh := intervalIntegral.integral_mono_on (μ := volume) hV
      (hfc.abs.intervalIntegrable_of_Icc hV) (hg.intervalIntegrable_of_Icc hV) (hpoint s hs)
    change (∫ t in 0..V, |f (s,t)|) ≤ ∫ t in 0..V, A*t*|s|^(q-1) at hh
    have he : (∫ t in 0..V, A*t*|s|^(q-1)) = A*(V^2/2)*|s|^(q-1) := by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
      simp [integral_id]
    rw [he] at hh
    nlinarith [mul_nonneg hA (Real.rpow_nonneg (abs_nonneg s) (q-1)),sq_nonneg V]
  have hh := rectangle_integral_bound hub hV hf hen hinner
  rw [intervalIntegral.integral_const_mul] at hh
  have hp := negative_power_integral hub hb (by linarith : 0 < q)
  have hq' : |u|^q/q ≤ |u|^q := (div_le_self (Real.rpow_nonneg (abs_nonneg u) q) hq)
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (hp.trans hq') (mul_nonneg hA (sq_nonneg V))

end CriticalCollapse.ExtOwnerB
