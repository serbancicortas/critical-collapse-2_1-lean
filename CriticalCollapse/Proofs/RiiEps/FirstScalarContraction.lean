module

public import CriticalCollapse.Proofs.RiiEps.FirstScalarKernels

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the normalized
outgoing weighted scalar has a finite attained maximum on the whole
closed strip. The denominator is the source weight and is strictly
positive even on t=0. No quantitative scalar bound is assumed. -/
theorem first_scalar_normalized_maximum {T Umax W a n : ℝ}
    {X : ℝ × ℝ → ℝ} (hT : 0 < T) (hTU : T ≤ Umax) (hW : 0 ≤ W) (hn : 1 ≤ n)
    (hX : ContinuousOn X (Icc T Umax ×ˢ Icc 0 W)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ p ∈ Icc T Umax ×ˢ Icc 0 W,
        |X p| ≤ M*(p.1^(a+3/2)+p.2^(n-1))) ∧
      ∃ p ∈ Icc T Umax ×ˢ Icc 0 W,
        |X p| = M*(p.1^(a+3/2)+p.2^(n-1)) := by
  let D := Icc T Umax ×ˢ Icc 0 W
  let f := fun p : ℝ × ℝ => |X p|/(p.1^(a+3/2)+p.2^(n-1))
  have hweight (p : ℝ × ℝ) (hp : p ∈ D) :
      0 < p.1^(a+3/2)+p.2^(n-1) :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hT.trans_le hp.1.1) _)
      (Real.rpow_nonneg hp.2.1 _)
  have hcont : ContinuousOn f D := by
    apply hX.abs.div
    · apply ContinuousOn.add
      · exact continuousOn_fst.rpow_const (fun p hp => Or.inl (hT.trans_le hp.1.1).ne')
      · exact continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))
    · exact fun p hp => (hweight p hp).ne'
  obtain ⟨p,hp,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show D.Nonempty from ⟨(T,0),⟨⟨le_rfl,hTU⟩,⟨le_rfl,hW⟩⟩⟩) hcont
  refine ⟨f p,div_nonneg (abs_nonneg _) (hweight p hp).le,?_,p,hp,?_⟩
  · intro q hq
    exact (div_le_iff₀ (hweight q hq)).mp (hmax hq)
  · exact (div_eq_iff (hweight p hp).ne').mp rfl


/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2), analytic coupled
transport argument with the source two-term weight. The primitive
inequalities are explicit analytic inputs, not named graph predecessors.
Compactness supplies the finite normalized maximum internally; contraction
then proves both first-order scalar estimates without a scalar bootstrap. -/
theorem first_scalar_coupled_bound {T Umax W a n A B K : ℝ}
    {X Y : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hTU : T ≤ Umax) (hUmax : Umax ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (ha : 0 ≤ a) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hwidth : W^n ≤ K*T^((a+2)/2))
    (hX : ContinuousOn X (Icc T Umax ×ˢ Icc 0 W))
    (hY : ContinuousOn Y (Icc T Umax ×ˢ Icc 0 W))
    (hXrow : ∀ U ∈ Icc T Umax, ∀ t ∈ Icc 0 W,
      |X (U,t)| ≤ A*(T^(a+3/2)+t^(n-1))+
        B*(∫ s in T..U, (s^(a+2)+t^(2*n-1))*s^(-(1 : ℝ))*|Y (s,t)|))
    (hYrow : ∀ U ∈ Icc T Umax, ∀ t ∈ Icc 0 W,
      |Y (U,t)| ≤ A*U^(-(1/2) : ℝ)+
        B/U*(∫ v in t..W, |X (U,v)|))
    (hsmall : B^2*(1+K+3*K^2)*Umax^((a+1)/2) ≤ (1/2 : ℝ)) :
    ∀ U ∈ Icc T Umax, ∀ t ∈ Icc 0 W,
      |X (U,t)| ≤ (2*A*(1+B*(1+2*K)))*(U^(a+3/2)+t^(n-1)) ∧
      |Y (U,t)| ≤ (A+2*B*A*(1+B*(1+2*K))*(1+K))*U^(-(1/2) : ℝ) := by
  let D := Icc T Umax ×ˢ Icc 0 W
  let F := A*(1+B*(1+2*K))
  let H := (1+K+3*K^2)*Umax^((a+1)/2)
  have hM0 : 0 < Umax := hT.trans_le hTU
  obtain ⟨M,hM,hXM,p,hp,hpEq⟩ := first_scalar_normalized_maximum (a := a) hT hTU hW hn hX
  have hYbound (U : ℝ) (hU : U ∈ Icc T Umax) (t : ℝ) (ht : t ∈ Icc 0 W) :
      |Y (U,t)| ≤ A*U^(-(1/2) : ℝ)+
        (B*M)*W*U^(-(1 : ℝ))*(U^(a+3/2)+W^(n-1)) := by
    have hU0 : 0 < U := hT.trans_le hU.1
    have hc : ContinuousOn (fun v => |X (U,v)|) (Icc t W) :=
      hX.abs.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨hU,⟨ht.1.trans hv.1,hv.2⟩⟩)
    have hb : ∀ v ∈ Icc t W, |X (U,v)| ≤ M*(U^(a+3/2)+W^(n-1)) := by
      intro v hv
      apply (hXM (U,v) ⟨hU,⟨ht.1.trans hv.1,hv.2⟩⟩).trans
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (ht.1.trans hv.1) hv.2
          (show 0 ≤ n-1 by linarith))) hM
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht.2
      (hc.intervalIntegrable_of_Icc ht.2) intervalIntegrable_const hb
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    have hi' : (∫ v in t..W, |X (U,v)|) ≤
        M*W*(U^(a+3/2)+W^(n-1)) := by
      have hh := mul_le_mul_of_nonneg_right (show W-t ≤ W by linarith [ht.1])
        (mul_nonneg hM (show 0 ≤ U^(a+3/2)+W^(n-1) by positivity))
      exact hi.trans (by convert hh using 1 <;> ring)
    have hh := (hYrow U hU t ht).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' (div_nonneg hB hU0.le)))
    convert hh using 1 <;> rw [Real.rpow_neg_one] <;> ring
  have hXbound (U : ℝ) (hU : U ∈ Icc T Umax) (t : ℝ) (ht : t ∈ Icc 0 W) :
      |X (U,t)| ≤ (F+B^2*M*H)*(U^(a+3/2)+t^(n-1)) := by
    have hU0 : 0 < U := hT.trans_le hU.1
    have hsp (p : ℝ) : ContinuousOn (fun s : ℝ => s^p) (Icc T U) :=
      continuousOn_id.rpow_const (fun s hs => Or.inl (hT.trans_le hs.1).ne')
    let f := fun s : ℝ => (s^(a+2)+t^(2*n-1))*s^(-(1 : ℝ))*|Y (s,t)|
    let g := fun s : ℝ => A*((s^(a+2)+t^(2*n-1))*s^(-(3/2) : ℝ))+
      (B*M)*(W*(s^(a+2)+t^(2*n-1))*s^(-(2 : ℝ))*(s^(a+3/2)+W^(n-1)))
    have hfc : ContinuousOn f (Icc T U) :=
      (((hsp _).add continuousOn_const).mul (hsp _)).mul
        (hY.abs.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨hs.1,hs.2.trans hU.2⟩,ht⟩))
    have hgc : ContinuousOn g (Icc T U) :=
      (continuousOn_const.mul (((hsp _).add continuousOn_const).mul (hsp _))).add
        (continuousOn_const.mul (((continuousOn_const.mul
          ((hsp _).add continuousOn_const)).mul (hsp _)).mul
            ((hsp _).add continuousOn_const)))
    have hfg : ∀ s ∈ Icc T U, f s ≤ g s := by
      intro s hs
      have hs0 := hT.trans_le hs.1
      have hh := mul_le_mul_of_nonneg_left
        (hYbound s ⟨hs.1,hs.2.trans hU.2⟩ t ht)
        (show 0 ≤ (s^(a+2)+t^(2*n-1))*s^(-(1 : ℝ)) from
          mul_nonneg (add_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg ht.1 _))
            (Real.rpow_nonneg hs0.le _))
      apply hh.trans_eq
      have he1 : s^(-(1 : ℝ))*s^(-(1/2) : ℝ) = s^(-(3/2) : ℝ) := by
        rw [← Real.rpow_add hs0]; norm_num
      have he2 : s^(-(1 : ℝ))*s^(-(1 : ℝ)) = s^(-(2 : ℝ)) := by
        rw [← Real.rpow_add hs0]; norm_num
      dsimp [g]
      calc
        _ = A*((s^(a+2)+t^(2*n-1))*(s^(-(1 : ℝ))*s^(-(1/2) : ℝ)))+
          (B*M)*(W*(s^(a+2)+t^(2*n-1))*(s^(-(1 : ℝ))*s^(-(1 : ℝ)))*
            (s^(a+3/2)+W^(n-1))) := by ring
        _ = _ := by rw [he1,he2]
    have hi := intervalIntegral.integral_mono_on (μ := volume) hU.1
      (hfc.intervalIntegrable_of_Icc hU.1) (hgc.intervalIntegrable_of_Icc hU.1) hfg
    have hsfree : IntervalIntegrable
        (fun s : ℝ => (s^(a+2)+t^(2*n-1))*s^(-(3/2) : ℝ)) volume T U :=
      (((hsp _).add continuousOn_const).mul (hsp _)).intervalIntegrable_of_Icc hU.1
    have hsfeed : IntervalIntegrable
        (fun s : ℝ => W*(s^(a+2)+t^(2*n-1))*s^(-(2 : ℝ))*(s^(a+3/2)+W^(n-1))) volume T U :=
      (((continuousOn_const.mul ((hsp _).add continuousOn_const)).mul (hsp _)).mul
        ((hsp _).add continuousOn_const)).intervalIntegrable_of_Icc hU.1
    dsimp only [g] at hi
    rw [intervalIntegral.integral_add (hsfree.const_mul A) (hsfeed.const_mul (B*M)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
    have hf := first_scalar_free_kernel hT hU.1 (hU.2.trans hUmax) ht.1 ht.2 ha hn hK hwidth
    have hg := first_scalar_feedback_kernel hT hU.1 hU.2 hUmax ht.1 ht.2 hW1 ha hn hK hwidth
    have hisum := hi.trans (add_le_add (mul_le_mul_of_nonneg_left hf hA)
      (mul_le_mul_of_nonneg_left hg (mul_nonneg hB hM)))
    have hdata : A*(T^(a+3/2)+t^(n-1)) ≤ A*(U^(a+3/2)+t^(n-1)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (Real.rpow_le_rpow hT.le hU.1 (show 0 ≤ a+3/2 by linarith)) le_rfl) hA
    have hout := (hXrow U hU t ht).trans (add_le_add hdata
      (mul_le_mul_of_nonneg_left hisum hB))
    convert hout using 1 <;> dsimp [F,H] <;> ring
  have hMbound : M ≤ 2*F := by
    have hwgt : 0 < p.1^(a+3/2)+p.2^(n-1) :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hT.trans_le hp.1.1) _)
        (Real.rpow_nonneg hp.2.1 _)
    have hh := hXbound p.1 hp.1 p.2 hp.2
    rw [hpEq] at hh
    have hm : M ≤ F+B^2*M*H := (mul_le_mul_iff_left₀ hwgt).mp hh
    have hs : B^2*M*H ≤ M/2 := by
      have hs := mul_le_mul_of_nonneg_right hsmall hM
      dsimp only [H]
      nlinarith only [hs]
    linarith
  intro U hU t ht
  have hU0 := hT.trans_le hU.1
  have hU1 := hU.2.trans hUmax
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hx : |X (U,t)| ≤ 2*F*(U^(a+3/2)+t^(n-1)) :=
    (hXM _ ⟨hU,ht⟩).trans (mul_le_mul_of_nonneg_right hMbound
      (add_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg ht.1 _)))
  refine ⟨by convert hx using 1 <;> dsimp [F] <;> ring,?_⟩
  have hWy : W*U^(-(1 : ℝ))*(U^(a+3/2)+W^(n-1)) ≤
      (1+K)*U^(-(1/2) : ℝ) := by
    have hwidthU : W^n ≤ K*U^((a+2)/2) := hwidth.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hU.1 (by linarith)) (by linarith))
    have hfirst : W*U^(a+1/2) ≤ U^(-(1/2) : ℝ) :=
      (mul_le_of_le_one_left (by positivity) hW1).trans
        (Real.rpow_le_rpow_of_exponent_ge hU0 hU1 (by linarith))
    have hsecond : W^n*U^(-(1 : ℝ)) ≤ K*U^(-(1/2) : ℝ) := by
      calc
        _ ≤ (K*U^((a+2)/2))*U^(-(1 : ℝ)) := mul_le_mul_of_nonneg_right hwidthU (by positivity)
        _ = K*U^(a/2) := by rw [mul_assoc,← Real.rpow_add hU0]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hU0 hU1 (by linarith)) (by linarith)
    have heW : W*W^(n-1) = W^n := by
      nth_rw 1 [← Real.rpow_one W]
      rw [← Real.rpow_add' hW (by linarith : (1 : ℝ)+(n-1) ≠ 0)]
      congr 1; ring
    have heU : U^(-(1 : ℝ))*U^(a+3/2) = U^(a+1/2) := by
      rw [← Real.rpow_add hU0]; congr 1; ring
    calc
      _ = W*(U^(-(1 : ℝ))*U^(a+3/2))+(W*W^(n-1))*U^(-(1 : ℝ)) := by ring
      _ = W*U^(a+1/2)+W^n*U^(-(1 : ℝ)) := by rw [heW,heU]
      _ ≤ _ := by linarith only [hfirst,hsecond]
  have hh := hYbound U hU t ht
  have hm : (B*M)*(W*U^(-(1 : ℝ))*(U^(a+3/2)+W^(n-1))) ≤
      (2*B*F)*((1+K)*U^(-(1/2) : ℝ)) :=
    mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left hMbound hB]) hWy
      (by positivity) (by positivity)
  dsimp [F] at hh hm ⊢
  nlinarith only [hh,hm]

end CriticalCollapse.RiiEps
