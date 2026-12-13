module

public import CriticalCollapse.Proofs.Cext206.VertexChain
public import CriticalCollapse.Proofs.GAb1.Main

@[expose] public section
namespace CriticalCollapse.Cext206
open Set YClass GAb1

/-- Graph node CTX-GC(c), level one:
vertex-preserving C² composition has a uniform linear Y¹ norm bound.
Its coefficient uses only α, the two-sided first-derivative bound, the
second-derivative bound and a fixed subdivision count. All derivatives
are within the source and target closed intervals. -/
theorem ctxGc_yOne_comp_bound {α c L δ M : ℝ} {N : ℕ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hc : 0 < c) (hN : 0 < N)
    (hNc : 2 ≤ c^2*(N:ℝ)) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : MemY1 α L f) (hg : ContDiffOn ℝ 2 g (Icc 0 δ)) (hg0 : g 0 = 0)
    (hm : MapsTo g (Icc 0 δ) (Icc 0 L))
    (hd : ∀ z ∈ Icc 0 δ, c ≤ derivWithin g (Icc 0 δ) z ∧
      derivWithin g (Icc 0 δ) z ≤ c⁻¹)
    (hdd : ∀ z ∈ Icc 0 δ, |iteratedDerivWithin 2 g (Icc 0 δ) z| ≤ M) :
    MemY1 α δ (f ∘ g) ∧
      sourceY1Norm α δ (f ∘ g) ≤
        (1+c⁻¹+M+c⁻¹*((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ)))*sourceY1Norm α L f := by
  let A := (N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ)
  let B := c⁻¹*A*y1Semi α L f+M*supNorm L (derivWithin f (Icc 0 L))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) hA) wSemi_nonneg)
      (mul_nonneg hM supNorm_nonneg)
  have hg1 : ContDiffOn ℝ 1 g (Icc 0 δ) := hg.of_le (by norm_num)
  have hcomp : ContDiffOn ℝ 1 (f ∘ g) (Icc 0 δ) := hf.1.comp hg1 hm
  have hgBound (z : ℝ) (hz : z ∈ Icc (0:ℝ) δ) :
      |derivWithin g (Icc 0 δ) z| ≤ c⁻¹ := by
    rw [abs_of_nonneg (hc.le.trans (hd z hz).1)]
    exact (hd z hz).2
  have hfBound (z : ℝ) (hz : z ∈ Icc (0:ℝ) L) :
      |iteratedDerivWithin 1 f (Icc 0 L) z| ≤ supNorm L (derivWithin f (Icc 0 L)) := by
    simpa only [iteratedDerivWithin_one] using abs_le_supNorm (j := 1) hf.1 le_rfl hz
  have hw := wSemi_le (m := 1) (α := α) (ℓ := δ) (f := f ∘ g) hB (by
    intro x y hx hxl hy hyl hxy hsmall
    have hxi : x ∈ Icc (0:ℝ) δ := ⟨hx.le,hxl⟩
    have hyi : y ∈ Icc (0:ℝ) δ := ⟨hy,hyl⟩
    have hchain := ctxGc_vertexWeighted_comp_bound hα.1 hc hN hNc
      (wSemi_nonneg (m := 1) (α := α) (ℓ := L) (f := f)) hg1 hg0 hm hd
      (fun z w hz hzL hw hwL hzw hnear => le_wSemi hf.2 hz hzL hw hwL hzw hnear)
      (q := iteratedDerivWithin 1 f (Icc 0 L)) ⟨hx,hxl⟩ hyi hxy hsmall
    have hgp := abs_sub_iter_le hg hδ (j := 1) (by norm_num) hdd hxi hyi
    have hdx : |x-y| ≤ 1 := hsmall.trans (by linarith)
    have hdp : |x-y| ≤ |x-y|^α := Real.self_le_rpow_of_le_one (abs_nonneg _) hdx hα.2
    have hxhalf : x^(1/2:ℝ) ≤ 1 := Real.rpow_le_one hx.le (hxl.trans hδ1) (by norm_num)
    have hgpw : x^(1/2:ℝ)*|iteratedDerivWithin 1 g (Icc 0 δ) x-
        iteratedDerivWithin 1 g (Icc 0 δ) y| ≤ M*|x-y|^α := by
      calc _ ≤ x^(1/2:ℝ)*(M*|x-y|) := mul_le_mul_of_nonneg_left hgp (Real.rpow_nonneg hx.le _)
           _ ≤ 1*(M*|x-y|^α) := mul_le_mul hxhalf (mul_le_mul_of_nonneg_left hdp hM)
             (by positivity) (by norm_num)
           _ = _ := one_mul _
    rw [iter1_comp le_rfl hf.1 hg1 hm hxi,iter1_comp le_rfl hf.1 hg1 hm hyi]
    have hp : |iteratedDerivWithin 1 f (Icc 0 L) (g x)*iteratedDerivWithin 1 g (Icc 0 δ) x-
        iteratedDerivWithin 1 f (Icc 0 L) (g y)*iteratedDerivWithin 1 g (Icc 0 δ) y| ≤
        |iteratedDerivWithin 1 f (Icc 0 L) (g x)-iteratedDerivWithin 1 f (Icc 0 L) (g y)| *
          |iteratedDerivWithin 1 g (Icc 0 δ) x| +
        |iteratedDerivWithin 1 f (Icc 0 L) (g y)| *
          |iteratedDerivWithin 1 g (Icc 0 δ) x-iteratedDerivWithin 1 g (Icc 0 δ) y| := by
      have he : ∀ a b d e : ℝ, a*b-d*e = (a-d)*b+d*(b-e) := by intros; ring
      rw [he]
      exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul])
    have hgb : |iteratedDerivWithin 1 g (Icc 0 δ) x| ≤ c⁻¹ := by
      simpa only [iteratedDerivWithin_one] using hgBound x hxi
    have hfb := hfBound (g y) (hm hyi)
    calc _ ≤ x^(1/2:ℝ)*(_+_) := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.le _)
         _ = |iteratedDerivWithin 1 g (Icc 0 δ) x| *
             (x^(1/2:ℝ)*|iteratedDerivWithin 1 f (Icc 0 L) (g x)-iteratedDerivWithin 1 f (Icc 0 L) (g y)|)+
             |iteratedDerivWithin 1 f (Icc 0 L) (g y)| *
             (x^(1/2:ℝ)*|iteratedDerivWithin 1 g (Icc 0 δ) x-iteratedDerivWithin 1 g (Icc 0 δ) y|) := by ring
         _ ≤ c⁻¹*(A*y1Semi α L f*|x-y|^α)+supNorm L (derivWithin f (Icc 0 L))*(M*|x-y|^α) :=
           add_le_add (mul_le_mul hgb hchain (by positivity) (inv_nonneg.mpr hc.le))
             (mul_le_mul hfb hgpw (by positivity) supNorm_nonneg)
         _ = B*|x-y|^α := by dsimp [B]; ring)
  have hn0 : supNorm δ (f ∘ g) ≤ supNorm L f := by
    apply Real.sSup_le _ supNorm_nonneg
    rintro z ⟨x,hx,rfl⟩
    simpa only [iteratedDerivWithin_zero,Function.comp_apply] using abs_le_supNorm (j := 0) hf.1 (by omega) (hm hx)
  have hn1 : supNorm δ (derivWithin (f ∘ g) (Icc 0 δ)) ≤ c⁻¹*supNorm L (derivWithin f (Icc 0 L)) := by
    apply Real.sSup_le _ (mul_nonneg (inv_nonneg.mpr hc.le) supNorm_nonneg)
    rintro z ⟨x,hx,rfl⟩
    change |derivWithin (f ∘ g) (Icc 0 δ) x| ≤ _
    rw [← iteratedDerivWithin_one]
    rw [iter1_comp le_rfl hf.1 hg1 hm hx,abs_mul]
    exact (mul_le_mul (hfBound (g x) (hm hx)) (by simpa only [iteratedDerivWithin_one] using hgBound x hx)
      (abs_nonneg _) supNorm_nonneg).trans_eq (mul_comm _ _)
  refine ⟨⟨hcomp,hw.1⟩,?_⟩
  have hpre := add_le_add (add_le_add hn0 hn1) hw.2
  unfold sourceY1Norm sourceC1Norm
  apply hpre.trans
  dsimp only [B]
  have h0 := supNorm_nonneg (ℓ := L) (F := f)
  have h1 := supNorm_nonneg (ℓ := L) (F := derivWithin f (Icc 0 L))
  have hs := wSemi_nonneg (m := 1) (α := α) (ℓ := L) (f := f)
  change 0 ≤ y1Semi α L f at hs
  have hcinv := inv_nonneg.mpr hc.le
  change _ ≤ (1+c⁻¹+M+c⁻¹*A)*(supNorm L f+supNorm L (derivWithin f (Icc 0 L))+y1Semi α L f)
  nlinarith [mul_nonneg hcinv h0,mul_nonneg hM h0,mul_nonneg (mul_nonneg hcinv hA) h0,
    mul_nonneg (mul_nonneg hcinv hA) h1,mul_nonneg hcinv hs,mul_nonneg hM hs]

end CriticalCollapse.Cext206
