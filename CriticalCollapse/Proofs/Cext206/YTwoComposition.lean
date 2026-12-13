module

public import CriticalCollapse.Proofs.Cext206.VertexChain
public import CriticalCollapse.Proofs.Cext206.SmallWeight

@[expose] public section
namespace CriticalCollapse.Cext206
open Set YClass

/-- Graph node CTX-GC(c), second-order weighted cone estimate
: C³ vertex composition preserves Y and its top
weighted seminorm. The third gauge jet occurs linearly, multiplied by
the exact small-width factor δ^(1−β), β=α−1/2. Constants use only
two-sided first-jet and second-jet bounds and a fixed chain count. -/
theorem ctxGc_yTwo_comp_weighted {α c L δ M B : ℝ} {N : ℕ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hc : 0 < c) (hN : 0 < N)
    (hNc : 2 ≤ c^2*(N:ℝ)) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hL : 0 < L) (hδ : 0 < δ)
    (hf : MemY α L f) (hg : ContDiffOn ℝ 3 g (Icc 0 δ)) (hg0 : g 0 = 0)
    (hm : MapsTo g (Icc 0 δ) (Icc 0 L))
    (hd : ∀ z ∈ Icc 0 δ, c ≤ derivWithin g (Icc 0 δ) z ∧ derivWithin g (Icc 0 δ) z ≤ c⁻¹)
    (hdd : ∀ z ∈ Icc 0 δ, |iteratedDerivWithin 2 g (Icc 0 δ) z| ≤ M)
    (hddd : ∀ z ∈ Icc 0 δ, |iteratedDerivWithin 3 g (Icc 0 δ) z| ≤ B) :
    MemY α δ (f ∘ g) ∧
      ySemi α δ (f ∘ g) ≤
        (c⁻¹)^2*((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ))*ySemi α L f+
        δ^(3/2-α)*(3*c⁻¹*M*supNorm L (iteratedDerivWithin 2 f (Icc 0 L))+
          B*supNorm L (iteratedDerivWithin 1 f (Icc 0 L))) := by
  let A := (N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ)
  let F1 := supNorm L (iteratedDerivWithin 1 f (Icc 0 L))
  let F2 := supNorm L (iteratedDerivWithin 2 f (Icc 0 L))
  let f1 := iteratedDerivWithin 1 f (Icc 0 L)
  let f2 := iteratedDerivWithin 2 f (Icc 0 L)
  let g1 := iteratedDerivWithin 1 g (Icc 0 δ)
  let g2 := iteratedDerivWithin 2 g (Icc 0 δ)
  let C := (c⁻¹)^2*A*ySemi α L f+δ^(3/2-α)*(3*c⁻¹*M*F2+B*F1)
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hF1 : 0 ≤ F1 := supNorm_nonneg
  have hF2 : 0 ≤ F2 := supNorm_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hA) wSemi_nonneg)
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (by positivity))
  have hg1c : ContDiffOn ℝ 1 g (Icc 0 δ) := hg.of_le (by norm_num)
  have hg2c : ContDiffOn ℝ 2 g (Icc 0 δ) := hg.of_le (by norm_num)
  have bf1 (z : ℝ) (hz : z ∈ Icc (0:ℝ) L) : |f1 z| ≤ F1 := abs_le_supNorm (j := 1) hf.1 (by norm_num) hz
  have bf2 (z : ℝ) (hz : z ∈ Icc (0:ℝ) L) : |f2 z| ≤ F2 := abs_le_supNorm (j := 2) hf.1 le_rfl hz
  have bg1 (z : ℝ) (hz : z ∈ Icc (0:ℝ) δ) : |g1 z| ≤ c⁻¹ := by
    dsimp [g1]
    rw [iteratedDerivWithin_one,abs_of_nonneg (hc.le.trans (hd z hz).1)]
    exact (hd z hz).2
  have prod_pair (a b d e : ℝ) : |a*b-d*e| ≤ |a-d| *|b| +|d| *|b-e| := by
    rw [show a*b-d*e=(a-d)*b+d*(b-e) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul])
  have hw := wSemi_le (m := 2) (α := α) (ℓ := δ) (f := f ∘ g) hC (by
    intro x y hx hxl hy hyl hxy hsmall
    have hxi : x ∈ Icc (0:ℝ) δ := ⟨hx.le,hxl⟩
    have hyi : y ∈ Icc (0:ℝ) δ := ⟨hy,hyl⟩
    have hchain := ctxGc_vertexWeighted_comp_bound hα.1 hc hN hNc
      (wSemi_nonneg (m := 2) (α := α) (ℓ := L) (f := f)) hg1c hg0 hm hd
      (fun z w hz hzL hw hwL hzw hnear => le_wSemi hf.2 hz hzL hw hwL hzw hnear)
      (q := f2) ⟨hx,hxl⟩ hyi hxy hsmall
    have dg1 : |g1 x-g1 y| ≤ M*|x-y| := abs_sub_iter_le hg2c hδ (j := 1) (by norm_num) hdd hxi hyi
    have dg2 : |g2 x-g2 y| ≤ B*|x-y| := abs_sub_iter_le hg hδ (j := 2) (by norm_num) hddd hxi hyi
    have dfi : |g x-g y| ≤ c⁻¹*|x-y| := by
      simpa only [iteratedDerivWithin_zero] using
        abs_sub_iter_le hg1c hδ (j := 0) (by norm_num)
          (fun z hz => bg1 z hz) hxi hyi
    have df1 : |f1 (g x)-f1 (g y)| ≤ (F2*c⁻¹)*|x-y| := by
      have hh := abs_sub_iter_le hf.1 hL (j := 1) (by norm_num) bf2 (hm hxi) (hm hyi)
      exact hh.trans ((mul_le_mul_of_nonneg_left dfi hF2).trans_eq (by ring))
    have dsq : |g1 x^2-g1 y^2| ≤ (2*c⁻¹*M)*|x-y| := by
      have hp := prod_pair (g1 x) (g1 x) (g1 y) (g1 y)
      rw [← sq,← sq] at hp
      apply hp.trans
      calc _ ≤ (M*|x-y|)*c⁻¹+c⁻¹*(M*|x-y|) :=
             add_le_add (mul_le_mul dg1 (bg1 x hxi) (abs_nonneg _) (by positivity))
               (mul_le_mul (bg1 y hyi) dg1 (abs_nonneg _) hci)
           _ = _ := by ring
    have hsmallSq := ctxGc_weighted_lipschitz_small hα.2 hδ (by positivity : 0 ≤ 2*c⁻¹*M)
      (f := fun t => g1 t^2) ⟨hx,hxl⟩ hyi dsq
    have dprod : |f1 (g x)*g2 x-f1 (g y)*g2 y| ≤ (F2*c⁻¹*M+F1*B)*|x-y| := by
      apply (prod_pair (f1 (g x)) (g2 x) (f1 (g y)) (g2 y)).trans
      calc _ ≤ ((F2*c⁻¹)*|x-y|)*M+F1*(B*|x-y|) :=
             add_le_add (mul_le_mul df1 (hdd x hxi) (abs_nonneg _) (by positivity))
               (mul_le_mul (bf1 (g y) (hm hyi)) dg2 (abs_nonneg _) hF1)
           _ = _ := by ring
    have hsmallProd := ctxGc_weighted_lipschitz_small hα.2 hδ (by positivity : 0 ≤ F2*c⁻¹*M+F1*B)
      (f := fun t => f1 (g t)*g2 t) ⟨hx,hxl⟩ hyi dprod
    have htop : x^(1/2:ℝ)*|f2 (g x)*g1 x^2-f2 (g y)*g1 y^2| ≤
        (c⁻¹)^2*(A*ySemi α L f*|x-y|^α)+F2*(δ^(3/2-α)*(2*c⁻¹*M)*|x-y|^α) := by
      have hp := mul_le_mul_of_nonneg_left (prod_pair (f2 (g x)) (g1 x^2) (f2 (g y)) (g1 y^2))
        (Real.rpow_nonneg hx.le (1/2:ℝ))
      calc _ ≤ x^(1/2:ℝ)*(_+_) := hp
           _ = |g1 x^2| *(x^(1/2:ℝ)*|f2 (g x)-f2 (g y)|)+|f2 (g y)| *(x^(1/2:ℝ)*|g1 x^2-g1 y^2|) := by ring
           _ ≤ _ := add_le_add
             (mul_le_mul (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bg1 x hxi) 2)
               hchain (by positivity) (sq_nonneg _))
             (mul_le_mul (bf2 (g y) (hm hyi)) hsmallSq (by positivity) hF2)
    rw [iter2_comp le_rfl hδ hL hf.1 hg2c hm hxi,iter2_comp le_rfl hδ hL hf.1 hg2c hm hyi]
    change x^(1/2:ℝ)*|(f2 (g x)*g1 x^2+f1 (g x)*g2 x)-(f2 (g y)*g1 y^2+f1 (g y)*g2 y)| ≤ _
    have ht : |(f2 (g x)*g1 x^2+f1 (g x)*g2 x)-(f2 (g y)*g1 y^2+f1 (g y)*g2 y)| ≤
        |f2 (g x)*g1 x^2-f2 (g y)*g1 y^2| +|f1 (g x)*g2 x-f1 (g y)*g2 y| := by
      rw [show (f2 (g x)*g1 x^2+f1 (g x)*g2 x)-(f2 (g y)*g1 y^2+f1 (g y)*g2 y) =
        (f2 (g x)*g1 x^2-f2 (g y)*g1 y^2)+(f1 (g x)*g2 x-f1 (g y)*g2 y) by ring]
      exact abs_add_le _ _
    have hh := (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hx.le (1/2:ℝ))).trans
      (by simpa only [mul_add] using add_le_add htop hsmallProd)
    convert hh using 1
    dsimp [C]
    ring)
  exact ⟨⟨hf.1.comp hg2c hm,hw.1⟩,hw.2⟩

/-- Graph node CTX-GC(c), full second-order cone norm: the source Y norm under C³ vertex composition is linear in
the old Y norm, with the third gauge jet isolated in the absorbable
δ^(1−β) term. The coefficient is independent of both interval lengths,
the datum and the vertex map; all derivatives are within their domains. -/
theorem ctxGc_yTwo_comp_norm {α c L δ M B : ℝ} {N : ℕ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hc : 0 < c) (hN : 0 < N)
    (hNc : 2 ≤ c^2*(N:ℝ)) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : MemY α L f) (hg : ContDiffOn ℝ 3 g (Icc 0 δ)) (hg0 : g 0 = 0)
    (hm : MapsTo g (Icc 0 δ) (Icc 0 L))
    (hd : ∀ z ∈ Icc 0 δ, c ≤ derivWithin g (Icc 0 δ) z ∧ derivWithin g (Icc 0 δ) z ≤ c⁻¹)
    (hdd : ∀ z ∈ Icc 0 δ, |iteratedDerivWithin 2 g (Icc 0 δ) z| ≤ M)
    (hddd : ∀ z ∈ Icc 0 δ, |iteratedDerivWithin 3 g (Icc 0 δ) z| ≤ B) :
    MemY α δ (f ∘ g) ∧
      yNorm α δ (f ∘ g) ≤
        (1+c⁻¹+(c⁻¹)^2+M+(c⁻¹)^2*((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ))+3*c⁻¹*M)*yNorm α L f+
        δ^(3/2-α)*B*supNorm L (iteratedDerivWithin 1 f (Icc 0 L)) := by
  let A := (N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ)
  let T := ckNorm 2 L f
  let S := ySemi α L f
  let d := δ^(3/2-α)
  have hT : 0 ≤ T := ckNorm_nonneg
  have hS : 0 ≤ S := wSemi_nonneg
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd0 : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith [hα.2])
  have bg1 (z : ℝ) (hz : z ∈ Icc (0:ℝ) δ) : |iteratedDerivWithin 1 g (Icc 0 δ) z| ≤ c⁻¹ := by
    rw [iteratedDerivWithin_one,abs_of_nonneg (hc.le.trans (hd z hz).1)]
    exact (hd z hz).2
  have hck : ckNorm 2 δ (f ∘ g) ≤ (1+c⁻¹+(c⁻¹)^2+M)*T := by
    apply Real.sSup_le _ (by positivity)
    rintro z ⟨j,hj,x,hx,rfl⟩
    interval_cases j
    · have hh := abs_le_ckNorm (j := 0) hf.1 (by norm_num) (hm hx)
      simpa only [iteratedDerivWithin_zero,Function.comp_apply] using
        hh.trans (by nlinarith [mul_nonneg hci hT,mul_nonneg (sq_nonneg (c⁻¹)) hT,mul_nonneg hM hT])
    · rw [iter1_comp le_rfl (hf.1.of_le (by norm_num)) (hg.of_le (by norm_num)) hm hx,abs_mul]
      have hh := mul_le_mul (abs_le_ckNorm (j := 1) hf.1 (by norm_num) (hm hx))
        (bg1 x hx) (abs_nonneg _) hT
      exact hh.trans (by nlinarith [mul_nonneg (sq_nonneg (c⁻¹)) hT,mul_nonneg hM hT])
    · rw [iter2_comp le_rfl hδ hL hf.1 (hg.of_le (by norm_num)) hm hx]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_pow]
      have hh1 := mul_le_mul (abs_le_ckNorm (j := 2) hf.1 le_rfl (hm hx))
        (pow_le_pow_left₀ (abs_nonneg _) (bg1 x hx) 2) (by positivity) hT
      have hh2 := mul_le_mul (abs_le_ckNorm (j := 1) hf.1 (by norm_num) (hm hx))
        (hdd x hx) (abs_nonneg _) hT
      exact (add_le_add hh1 hh2).trans (by nlinarith [mul_nonneg hci hT])
  obtain ⟨hclass,hsemi⟩ := ctxGc_yTwo_comp_weighted hα hc hN hNc hM hB hL hδ hf hg hg0 hm hd hdd hddd
  have hF2 : supNorm L (iteratedDerivWithin 2 f (Icc 0 L)) ≤ T := by
    apply Real.sSup_le _ hT
    rintro z ⟨x,hx,rfl⟩
    exact abs_le_ckNorm (j := 2) hf.1 le_rfl hx
  have hF20 : 0 ≤ supNorm L (iteratedDerivWithin 2 f (Icc 0 L)) := supNorm_nonneg
  have hgeom := mul_le_mul_of_nonneg_left hF2 (by positivity : 0 ≤ 3*c⁻¹*M)
  have hsmall : d*(3*c⁻¹*M*supNorm L (iteratedDerivWithin 2 f (Icc 0 L))) ≤ 3*c⁻¹*M*T := by
    exact (mul_le_mul hd1 hgeom (by positivity) (by positivity)).trans_eq (one_mul _)
  refine ⟨hclass,?_⟩
  have hh := add_le_add hck hsemi
  change yNorm α δ (f ∘ g) ≤ _ at hh
  change _ ≤ (1+c⁻¹+(c⁻¹)^2+M+(c⁻¹)^2*A+3*c⁻¹*M)*(T+S)+
    d*B*supNorm L (iteratedDerivWithin 1 f (Icc 0 L))
  change _ ≤ (1+c⁻¹+(c⁻¹)^2+M)*T+((c⁻¹)^2*A*S+
    d*(3*c⁻¹*M*supNorm L (iteratedDerivWithin 2 f (Icc 0 L))+B*supNorm L (iteratedDerivWithin 1 f (Icc 0 L)))) at hh
  nlinarith [hsmall,mul_nonneg (mul_nonneg (sq_nonneg (c⁻¹)) hA) hT,
    mul_nonneg hci hS,mul_nonneg (sq_nonneg (c⁻¹)) hS,mul_nonneg hM hS,
    mul_nonneg (by positivity : 0 ≤ 3*c⁻¹*M) hS]

end CriticalCollapse.Cext206
