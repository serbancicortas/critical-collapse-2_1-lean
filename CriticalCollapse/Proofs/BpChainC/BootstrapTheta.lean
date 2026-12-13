module

public import CriticalCollapse.Proofs.BpChainC.PerturbationAlgebra
public import CriticalCollapse.Proofs.BpChainB.InitialData
public import CriticalCollapse.Proofs.BpChainB.IncomingRepresentations
public import CriticalCollapse.Proofs.BpChainB.FieldGeometry
public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology MeasureTheory Model2

/-- BP-PERT#improve-A3,: the improved
blueshift bounds the actual initial-data main term by 3 exp(b) lambda v^p.
This coarser bound suffices for the source constant ten. -/
theorem bpPert_theta_main_upper {p : ℕ} {v b lam : ℝ} {bl : ℝ → ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hbl : ContinuousOn bl (Icc 0 v))
    (hbound : ∀ t ∈ Icc 0 v, bl t ≤ b+t^(1/4 : ℝ)) :
    (∫ t in (0 : ℝ)..v, (Real.exp (bl t)*(lam*t^p))^2) ≤
      9*Real.exp (2*b)*(lam^2*v^(2*p+1)/(2*p+1)) := by
  have hc : ContinuousOn (fun t => (Real.exp (bl t)*(lam*t^p))^2) (Icc 0 v) :=
    (hbl.rexp.mul (continuousOn_const.mul (continuousOn_id.pow p))).pow 2
  have hb : ContinuousOn (fun t : ℝ => 9*Real.exp (2*b)*(lam*t^p)^2) (Icc 0 v) := by fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume) hv.1
    (hc.intervalIntegrable_of_Icc hv.1) (hb.intervalIntegrable_of_Icc hv.1) (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul,BpChainB.bpPert_initialData_square] at hh
    exact hh
  · have hq : t^(1/4 : ℝ) ≤ 1 :=
      Real.rpow_le_one ht.1 (ht.2.trans hv.2) (by norm_num)
    have he := Real.abs_exp_sub_one_le (x := t^(1/4 : ℝ))
      (by simpa only [abs_of_nonneg (Real.rpow_nonneg ht.1 _)] using hq)
    have hep : Real.exp (t^(1/4 : ℝ)) ≤ 3 := by
      rw [abs_of_nonneg (Real.rpow_nonneg ht.1 _)] at he
      linarith [le_abs_self (Real.exp (t^(1/4 : ℝ))-1)]
    have hmain : Real.exp (bl t) ≤ 3*Real.exp b := by
      calc
        _ ≤ Real.exp (b+t^(1/4 : ℝ)) := Real.exp_le_exp.mpr (hbound t ht)
        _ = Real.exp b*Real.exp (t^(1/4 : ℝ)) := Real.exp_add _ _
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hep (Real.exp_pos b).le]
    have hs := pow_le_pow_left₀ (Real.exp_pos (bl t)).le hmain 2
    have hsq : (3*Real.exp b)^2 = 9*Real.exp (2*b) := by
      rw [mul_pow,← Real.exp_nat_mul]; norm_num
    rw [hsq] at hs
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hs (sq_nonneg (lam*t^p))

/-- BP-PERT#improve-A3, L.715-718: the actual theta difference energy
improves to ten from B4 before its final absorption and the cone trace.
The proof works for every p >= 2 and retains the source lambda-free S7. -/
theorem bpPert_theta_energy_improved {p : ℕ} (hp : 2 ≤ p)
    {v b lam C : ℝ} {f bl : ℝ → ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 v)) (hbl : ContinuousOn bl (Icc 0 v))
    (hbound : ∀ t ∈ Icc 0 v, bl t ≤ b+t^(1/4 : ℝ))
    (hrem : (∫ t in (0 : ℝ)..v, |f t-Real.exp (bl t)*(lam*t^p)|^2) ≤
      C*lam^2*v^(2*p+3/2 : ℝ)*Real.exp (2*b))
    (hS7 : C*v^(1/6 : ℝ) ≤ 1) :
    (∫ t in (0 : ℝ)..v, |f t|^2) ≤ 10*lam^2*v^(2*p+1)*Real.exp (2*b) := by
  have hv0 : 0 ≤ v := hv.1
  let M := fun t => Real.exp (bl t)*(lam*t^p)
  have hM : ContinuousOn M (Icc 0 v) :=
    hbl.rexp.mul (continuousOn_const.mul (continuousOn_id.pow p))
  have hR : ContinuousOn (fun t => |f t-M t|^2) (Icc 0 v) := ((hf.sub hM).abs).pow 2
  have htri := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => |f t|^2) (g := fun t => 2*|f t-M t|^2+2*(M t)^2) hv.1
    ((hf.abs.pow 2).intervalIntegrable_of_Icc hv.1)
    (((continuousOn_const.mul hR).add (continuousOn_const.mul (hM.pow 2))).intervalIntegrable_of_Icc hv.1)
    (fun t _ => by simp only [sq_abs]; nlinarith only [sq_nonneg (f t-2*M t)])
  rw [intervalIntegral.integral_add
    (f := fun t => 2*|f t-M t|^2) (g := fun t => 2*(M t)^2)
    ((continuousOn_const.mul hR).intervalIntegrable_of_Icc hv.1)
    ((continuousOn_const.mul (hM.pow 2)).intervalIntegrable_of_Icc hv.1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at htri
  have hmain := bpPert_theta_main_upper (p := p) (lam := lam) hv hbl hbound
  have hpow : v^(2*p+3/2 : ℝ) = v^(2*p+1)*v^(1/2 : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add' hv.1 (by positivity : ((2*p+1 : ℕ) : ℝ)+1/2 ≠ 0)]
    congr 1
    push_cast
    ring
  have hhalf := Real.rpow_le_rpow_of_exponent_ge' hv.1 hv.2
    (by norm_num : (0 : ℝ) ≤ 1/6) (by norm_num : (1/6 : ℝ) ≤ 1/2)
  have hsmall : C*v^(1/2 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hhalf hC).trans hS7
  have hrem' : (∫ t in (0 : ℝ)..v, |f t-M t|^2) ≤ lam^2*v^(2*p+1)*Real.exp (2*b) := by
    have hh := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ lam^2*v^(2*p+1)*Real.exp (2*b) by positivity)
    rw [hpow] at hrem
    dsimp only [M]
    nlinarith only [hrem,hh]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmain' : (∫ t in (0 : ℝ)..v, (M t)^2) ≤ 2*lam^2*v^(2*p+1)*Real.exp (2*b) := by
    apply hmain.trans
    have hfrac : (9 : ℝ)/(2*p+1) ≤ 2 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2*p+1)).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_right hfrac
      (show 0 ≤ lam^2*v^(2*p+1)*Real.exp (2*b) by positivity)
    convert hh using 1 <;> ring
  have hnonneg : 0 ≤ lam^2*v^(2*p+1)*Real.exp (2*b) := by positivity
  nlinarith only [htri,hrem',hmain',hnonneg]

/-- BP-PERT#improve-A3,: the
integrating-factor representation yields the squared B4 remainder with
exactly exp(2) Cb. Both weighted integrals are derived by comparison. -/
theorem bpPert_theta_remainder {a u v b lam Cb : ℝ} {p : ℕ}
    {f bl err : ℝ × ℝ → ℝ} {b0 : ℝ → ℝ}
    (hu : a ≤ u) (hv : v ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc a u ×ˢ Icc 0 v))
    (hbl : ContinuousOn bl (Icc a u ×ˢ Icc 0 v))
    (he : ContinuousOn err (Icc a u ×ˢ Icc 0 v))
    (hb0 : ContinuousOn b0 (Icc a u))
    (hlower : ∀ q ∈ Icc a u ×ˢ Icc 0 v, b0 q.1 ≤ bl q)
    (hupper : ∀ t ∈ Icc 0 v, bl (u,t) ≤ b+1)
    (hrep : ∀ t ∈ Icc 0 v, f (u,t) = Real.exp (bl (u,t))*
      (lam*t^p+∫ s in a..u, err (s,t)*Real.exp (-bl (s,t))))
    (hQ : (∫ t in (0 : ℝ)..v, (∫ s in a..u, |err (s,t)| *Real.exp (-b0 s))^2) ≤
      Cb*lam^2*v^(2*p+3/2 : ℝ)) :
    (∫ t in (0 : ℝ)..v, |f (u,t)-Real.exp (bl (u,t))*(lam*t^p)|^2) ≤
      (Real.exp 2*Cb)*lam^2*v^(2*p+3/2 : ℝ)*Real.exp (2*b) := by
  let J := fun t => ∫ s in a..u, |err (s,t)| *Real.exp (-b0 s)
  have hb0R : ContinuousOn (fun q : ℝ × ℝ => b0 q.1) (Icc a u ×ˢ Icc 0 v) :=
    hb0.comp continuous_fst.continuousOn (fun _ hq => hq.1)
  have hJ : ContinuousOn J (Icc 0 v) :=
    BpChainB.incoming_integral_continuous hu (he.abs.mul hb0R.neg.rexp)
  have hfU := hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => ⟨⟨hu,le_rfl⟩,ht⟩)
  have hblU := hbl.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => ⟨⟨hu,le_rfl⟩,ht⟩)
  have hR : ContinuousOn (fun t => |f (u,t)-Real.exp (bl (u,t))*(lam*t^p)|^2) (Icc 0 v) :=
    ((hfU.sub (hblU.rexp.mul (continuousOn_const.mul (continuousOn_id.pow p)))).abs).pow 2
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => |f (u,t)-Real.exp (bl (u,t))*(lam*t^p)|^2)
    (g := fun t => Real.exp (2*(b+1))*(J t)^2) hv.1
    (hR.intervalIntegrable_of_Icc hv.1)
    ((continuousOn_const.mul (hJ.pow 2)).intervalIntegrable_of_Icc hv.1) (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul] at hh
    have hmul := mul_le_mul_of_nonneg_left hQ (Real.exp_pos (2*(b+1))).le
    have hexp : Real.exp (2*(b+1)) = Real.exp 2*Real.exp (2*b) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ ≤ _ := hh
      _ ≤ _ := hmul
      _ = _ := by rw [hexp]; ring
  · have hJ0 : 0 ≤ J t := intervalIntegral.integral_nonneg hu (fun _ _ => by positivity)
    have hEc : ContinuousOn (fun s => err (s,t)*Real.exp (-bl (s,t))) (Icc a u) :=
      (he.mul hbl.neg.rexp).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,ht⟩)
    have hJEc : ContinuousOn (fun s => |err (s,t)| *Real.exp (-b0 s)) (Icc a u) :=
      (he.abs.mul hb0R.neg.rexp).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,ht⟩)
    have habs : |∫ s in a..u, err (s,t)*Real.exp (-bl (s,t))| ≤ J t := by
      apply (intervalIntegral.abs_integral_le_integral_abs hu).trans
      apply intervalIntegral.integral_mono_on (μ := volume) hu
        (hEc.abs.intervalIntegrable_of_Icc hu) (hJEc.intervalIntegrable_of_Icc hu)
      intro s hs
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (hlower (s,t) ⟨hs,ht⟩))) (abs_nonneg _)
    have hrep' : f (u,t)-Real.exp (bl (u,t))*(lam*t^p) =
        Real.exp (bl (u,t))*(∫ s in a..u, err (s,t)*Real.exp (-bl (s,t))) := by
      rw [hrep t ht]; ring
    rw [hrep',abs_mul,abs_of_pos (Real.exp_pos _),mul_pow]
    have h1 := pow_le_pow_left₀ (Real.exp_pos (bl (u,t))).le
      (Real.exp_le_exp.mpr (hupper t ht)) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [← Real.exp_nat_mul] at h1
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)

end CriticalCollapse.BpChainC
