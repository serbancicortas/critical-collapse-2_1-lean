module

public import CriticalCollapse.Proofs.Cext206.YTwoComposition

@[expose] public section

/-!
# CTX-GC(c), second-order cone composition with a Lipschitz second gauge jet

Source: L.691, L.705-706 (step 5:
`(d∘χ)″ = d″(χ)χ′² + d′(χ)χ″`; the first term is re-chained as in CTX-Y3′ step 2, the second is
Lipschitz and a Lipschitz function has `𝒴`-seminorm `≤ ℓ^{1−β}·Lip`). This adapts
`Cext206.ctxGc_yTwo_comp_weighted` with its third-jet bound replaced by the Lipschitz bound
of the second jet it is used for (so only `C²` of the vertex map is needed), and with the
`C²` part of the `𝒴` norm included without a length restriction.
-/

namespace CriticalCollapse.Gc226

open Set YClass Cext206

/-- CTX-GC(c), composition estimate: for `f ∈ 𝒴_α([0,L])` and a
`C²` vertex map `g : [0,δ] → [0,L]`, `g(0) = 0`, `g′ ∈ [c,c⁻¹]`, `|g″| ≤ M`, `g″` `B`-Lipschitz,
`f∘g ∈ 𝒴_α([0,δ])` with `‖f∘g‖_𝒴 ≤ (1+c⁻¹+c⁻²+M)‖f‖_{C²} + c⁻²A[f]_𝒴 +
δ^{3/2−α}(3c⁻¹M‖f″‖ + B‖f′‖)`, `A = N c^{−α}/(c/2)^{1/2}` (`N` re-chaining steps). -/
theorem yTwo_comp_lip {α c L δ M B : ℝ} {N : ℕ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hc : 0 < c) (hN : 0 < N)
    (hNc : 2 ≤ c^2*(N:ℝ)) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hL : 0 < L) (hδ : 0 < δ)
    (hf : MemY α L f) (hg : ContDiffOn ℝ 2 g (Icc 0 δ)) (hg0 : g 0 = 0)
    (hm : MapsTo g (Icc 0 δ) (Icc 0 L))
    (hd : ∀ z ∈ Icc 0 δ, c ≤ derivWithin g (Icc 0 δ) z ∧ derivWithin g (Icc 0 δ) z ≤ c⁻¹)
    (hdd : ∀ z ∈ Icc 0 δ, |iteratedDerivWithin 2 g (Icc 0 δ) z| ≤ M)
    (hlip : ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ,
      |iteratedDerivWithin 2 g (Icc 0 δ) x - iteratedDerivWithin 2 g (Icc 0 δ) y| ≤ B*|x-y|) :
    MemY α δ (f ∘ g) ∧
      yNorm α δ (f ∘ g) ≤ (1+c⁻¹+(c⁻¹)^2+M)*ckNorm 2 L f +
        ((c⁻¹)^2*((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ))*ySemi α L f+
        δ^(3/2-α)*(3*c⁻¹*M*supNorm L (iteratedDerivWithin 2 f (Icc 0 L))+
          B*supNorm L (iteratedDerivWithin 1 f (Icc 0 L)))) := by
  let A := (N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ)
  let F1 := supNorm L (iteratedDerivWithin 1 f (Icc 0 L))
  let F2 := supNorm L (iteratedDerivWithin 2 f (Icc 0 L))
  let f1 := iteratedDerivWithin 1 f (Icc 0 L)
  let f2 := iteratedDerivWithin 2 f (Icc 0 L)
  let g1 := iteratedDerivWithin 1 g (Icc 0 δ)
  let g2 := iteratedDerivWithin 2 g (Icc 0 δ)
  let C := (c⁻¹)^2*A*ySemi α L f+δ^(3/2-α)*(3*c⁻¹*M*F2+B*F1)
  let T := ckNorm 2 L f
  have hT : 0 ≤ T := ckNorm_nonneg
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hF1 : 0 ≤ F1 := supNorm_nonneg
  have hF2 : 0 ≤ F2 := supNorm_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hA) wSemi_nonneg)
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (by positivity))
  have hg1c : ContDiffOn ℝ 1 g (Icc 0 δ) := hg.of_le (by norm_num)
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
    have dg1 : |g1 x-g1 y| ≤ M*|x-y| := abs_sub_iter_le hg hδ (j := 1) (by norm_num) hdd hxi hyi
    have dg2 : |g2 x-g2 y| ≤ B*|x-y| := hlip x hxi y hyi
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
    rw [iter2_comp le_rfl hδ hL hf.1 hg hm hxi,iter2_comp le_rfl hδ hL hf.1 hg hm hyi]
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
  have hck : ckNorm 2 δ (f ∘ g) ≤ (1+c⁻¹+(c⁻¹)^2+M)*T := by
    apply Real.sSup_le _ (by positivity)
    rintro z ⟨j,hj,x,hx,rfl⟩
    interval_cases j
    · have hh := abs_le_ckNorm (j := 0) hf.1 (by norm_num) (hm hx)
      simpa only [iteratedDerivWithin_zero,Function.comp_apply] using
        hh.trans (by nlinarith [mul_nonneg hci hT,mul_nonneg (sq_nonneg (c⁻¹)) hT,mul_nonneg hM hT])
    · rw [iter1_comp le_rfl (hf.1.of_le (by norm_num)) hg1c hm hx,abs_mul]
      have hh := mul_le_mul (abs_le_ckNorm (j := 1) hf.1 (by norm_num) (hm hx))
        (bg1 x hx) (abs_nonneg _) hT
      exact hh.trans (by nlinarith [mul_nonneg (sq_nonneg (c⁻¹)) hT,mul_nonneg hM hT])
    · rw [iter2_comp le_rfl hδ hL hf.1 hg hm hx]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_pow]
      have hh1 := mul_le_mul (abs_le_ckNorm (j := 2) hf.1 le_rfl (hm hx))
        (pow_le_pow_left₀ (abs_nonneg _) (bg1 x hx) 2) (by positivity) hT
      have hh2 := mul_le_mul (abs_le_ckNorm (j := 1) hf.1 (by norm_num) (hm hx))
        (hdd x hx) (abs_nonneg _) hT
      exact (add_le_add hh1 hh2).trans (by nlinarith [mul_nonneg hci hT])
  refine ⟨⟨hf.1.comp hg hm,hw.1⟩,?_⟩
  exact add_le_add hck hw.2

end CriticalCollapse.Gc226
