module

public import CriticalCollapse.Proofs.Upg277.PartitionTame

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Finset

/-- Graph node C3-UPG(iv), weighted finite-product norm bookkeeping
(619–622): a pointwise weighted bound on a finite
family also bounds its supremum norm with the same weight. -/
theorem c3Upg_pi_norm_weighted {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {v : ∀ i, E i} {w C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖*w ≤ C) : ‖v‖*w ≤ C := by
  have hh : ‖w • v‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr (fun i => by
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,mul_comm] using hv i)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,mul_comm] using hh

/-- Graph node C3-UPG(iv), tame Faà di Bruno term
(619–622): if all jets below n are bounded by B,
the nth composition increment is linear in the high cap E. The two
extreme partitions use only low first-jet increments in the factor
that multiplies a top supremum. The weight is arbitrary and includes
both the unweighted and rho-weighted Holder estimates. -/
theorem c3Upg_partition_tame_weighted {n : ℕ} (hn : 3 ≤ n)
    (c : OrderedFinpartition n)
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q₁ q₂ : FormalMultilinearSeries ℝ F G) (p₁ p₂ : FormalMultilinearSeries ℝ E F)
    {B A w d : ℝ} (hB : 1 ≤ B) (hA : B ≤ A) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hq : ∀ j, 1 ≤ j → j < n → ‖q₁ j‖ ≤ B)
    (hp : ∀ j, 1 ≤ j → j < n → ‖p₁ j‖ ≤ B ∧ ‖p₂ j‖ ≤ B)
    (hqn : ‖q₁ n‖ ≤ A) (hpn : ‖p₁ n‖ ≤ A ∧ ‖p₂ n‖ ≤ A)
    (hqΔ : ∀ j, 1 ≤ j → j ≤ n → ‖q₁ j-q₂ j‖*w ≤ A*d)
    (hpΔ : ∀ j, 1 ≤ j → j ≤ n → ‖p₁ j-p₂ j‖*w ≤ A*d)
    (hq1 : ‖q₁ 1-q₂ 1‖*w ≤ B*d) (hp1 : ‖p₁ 1-p₂ 1‖*w ≤ B*d) :
    ‖q₁.compAlongOrderedFinpartition p₁ c-q₂.compAlongOrderedFinpartition p₂ c‖*w ≤
      ((n:ℝ)+1)*B^n*A*d := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hA0 : 0 ≤ A := hB0.trans hA
  have hc0 : 1 ≤ c.length := c.length_pos (by omega)
  have hcN := c.length_le
  let g₁ := fun i : Fin c.length => p₁ (c.partSize i)
  let g₂ := fun i : Fin c.length => p₂ (c.partSize i)
  let Z := ‖q₁.compAlongOrderedFinpartition p₁ c-q₂.compAlongOrderedFinpartition p₂ c‖*w
  have hstart : Z ≤
      ‖q₁ c.length‖*(c.length:ℝ)*max ‖g₁‖ ‖g₂‖^(c.length-1)*(‖g₁-g₂‖*w)+
      (‖q₁ c.length-q₂ c.length‖*w)*∏ i, ‖g₂ i‖ := by
    have hh := mul_le_mul_of_nonneg_right
      (c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
        (q₁ c.length) (q₂ c.length) g₁ g₂) hw
    exact hh.trans_eq (by ring)
  have hpow (k : ℕ) (hk : k ≤ n) : B^k ≤ B^n := pow_le_pow_right₀ hB hk
  have hBn : B ≤ B^n := by simpa using hpow 1 (by omega)
  have hN : (c.length:ℝ) ≤ n := by exact_mod_cast hcN
  by_cases hc1 : c.length=1
  · have hgp (i : Fin c.length) : ‖g₁ i‖ ≤ A ∧ ‖g₂ i‖ ≤ A := by
      have hpos := c.partSize_pos i
      have hle := c.partSize_le i
      by_cases he : c.partSize i=n
      · dsimp only [g₁,g₂]
        rw [he]
        exact hpn
      · exact ⟨((hp _ hpos (by omega)).1).trans hA,((hp _ hpos (by omega)).2).trans hA⟩
    have hgΔ : ‖g₁-g₂‖*w ≤ A*d := c3Upg_pi_norm_weighted hw (mul_nonneg hA0 hd)
      (fun i => hpΔ _ (c.partSize_pos i) (c.partSize_le i))
    have hprod : (∏ i, ‖g₂ i‖) ≤ A := by
      calc _ ≤ ∏ _ : Fin c.length, A := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hgp i).2)
        _ = A := by simp [hc1]
    have hqB : ‖q₁ c.length‖ ≤ B := hq _ hc0 (by omega)
    have hqd : ‖q₁ c.length-q₂ c.length‖*w ≤ B*d := by rw [hc1]; exact hq1
    have hh : Z ≤ B*(1:ℝ)*1*(A*d)+(B*d)*A := by
      apply hstart.trans
      have he : c.length-1=0 := by omega
      have hnum : (c.length:ℝ)=1 := by exact_mod_cast hc1
      rw [he,pow_zero,hnum]
      gcongr
    calc _ ≤ 2*B*A*d := hh.trans_eq (by ring)
      _ ≤ ((n:ℝ)+1)*B^n*A*d := by
        have hnR : (2:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
        gcongr
  · have hc2 : 2 ≤ c.length := by omega
    have hpart (i : Fin c.length) : c.partSize i < n := by
      have hh := c3Upg_partition_size_add_length c i
      omega
    have hgp (i : Fin c.length) : ‖g₁ i‖ ≤ B ∧ ‖g₂ i‖ ≤ B :=
      hp _ (c.partSize_pos i) (hpart i)
    have hg₁ : ‖g₁‖ ≤ B := (pi_norm_le_iff_of_nonneg hB0).mpr (fun i => (hgp i).1)
    have hg₂ : ‖g₂‖ ≤ B := (pi_norm_le_iff_of_nonneg hB0).mpr (fun i => (hgp i).2)
    have hgmax : max ‖g₁‖ ‖g₂‖ ≤ B := max_le hg₁ hg₂
    have hprod : (∏ i, ‖g₂ i‖) ≤ B^n := by
      calc _ ≤ ∏ _ : Fin c.length, B := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hgp i).2)
        _ = B^c.length := by simp
        _ ≤ _ := hpow _ hcN
    have hgpow : max ‖g₁‖ ‖g₂‖^(c.length-1) ≤ B^(c.length-1) :=
      pow_le_pow_left₀ (by positivity) hgmax _
    have hqd := hqΔ _ hc0 hcN
    by_cases hcn : c.length=n
    · have hqA : ‖q₁ c.length‖ ≤ A := by rw [hcn]; exact hqn
      have hgΔ : ‖g₁-g₂‖*w ≤ B*d := c3Upg_pi_norm_weighted hw (mul_nonneg hB0 hd)
        (fun i => by
          change ‖p₁ (c.partSize i)-p₂ (c.partSize i)‖*w ≤ B*d
          rw [c3Upg_partition_atomic_sizes c hcn i]
          exact hp1)
      have hh : Z ≤ A*(n:ℝ)*B^(n-1)*(B*d)+(A*d)*B^n := by
        apply hstart.trans
        gcongr
        exact hgpow.trans_eq (by rw [hcn])
      have he : B^(n-1)*B=B^n := by rw [← pow_succ]; congr 1; omega
      exact hh.trans_eq (by
        calc _ = (n:ℝ)*(B^(n-1)*B)*A*d+B^n*A*d := by ring
          _ = _ := by rw [he]; ring)
    · have hqB := hq _ hc0 (by omega)
      have hgΔ : ‖g₁-g₂‖*w ≤ A*d := c3Upg_pi_norm_weighted hw (mul_nonneg hA0 hd)
        (fun i => hpΔ _ (c.partSize_pos i) (c.partSize_le i))
      have hh : Z ≤ B*(n:ℝ)*B^(c.length-1)*(A*d)+(A*d)*B^n := by
        apply hstart.trans
        gcongr
      have he : B*B^(c.length-1)=B^c.length := by rw [← pow_succ']; congr 1; omega
      have hterm : B*(n:ℝ)*B^(c.length-1)*(A*d) ≤ (n:ℝ)*B^n*A*d := by
        calc _ = (n:ℝ)*B^c.length*A*d := by rw [show B*(n:ℝ)*B^(c.length-1)=(n:ℝ)*(B*B^(c.length-1)) by ring,he]; ring
          _ ≤ _ := by gcongr
      nlinarith only [hh,hterm]

/-- Graph node C3-UPG(iv), tame full Faà di Bruno formula
(619–622): summing the finitely many partition
terms retains a linear high cap, for either source Holder weight. -/
theorem c3Upg_taylorComp_tame_weighted {n : ℕ} (hn : 3 ≤ n)
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q₁ q₂ : FormalMultilinearSeries ℝ F G) (p₁ p₂ : FormalMultilinearSeries ℝ E F)
    {B A w d : ℝ} (hB : 1 ≤ B) (hA : B ≤ A) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hq : ∀ j, 1 ≤ j → j < n → ‖q₁ j‖ ≤ B)
    (hp : ∀ j, 1 ≤ j → j < n → ‖p₁ j‖ ≤ B ∧ ‖p₂ j‖ ≤ B)
    (hqn : ‖q₁ n‖ ≤ A) (hpn : ‖p₁ n‖ ≤ A ∧ ‖p₂ n‖ ≤ A)
    (hqΔ : ∀ j, 1 ≤ j → j ≤ n → ‖q₁ j-q₂ j‖*w ≤ A*d)
    (hpΔ : ∀ j, 1 ≤ j → j ≤ n → ‖p₁ j-p₂ j‖*w ≤ A*d)
    (hq1 : ‖q₁ 1-q₂ 1‖*w ≤ B*d) (hp1 : ‖p₁ 1-p₂ 1‖*w ≤ B*d) :
    ‖(q₁.taylorComp p₁) n-(q₂.taylorComp p₂) n‖*w ≤
      (Fintype.card (OrderedFinpartition n):ℝ)*((n:ℝ)+1)*B^n*A*d := by
  rw [FormalMultilinearSeries.taylorComp,FormalMultilinearSeries.taylorComp,← sum_sub_distrib]
  calc _ ≤ (∑ c : OrderedFinpartition n,
      ‖q₁.compAlongOrderedFinpartition p₁ c-q₂.compAlongOrderedFinpartition p₂ c‖)*w :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw
    _ = ∑ c : OrderedFinpartition n,
      ‖q₁.compAlongOrderedFinpartition p₁ c-q₂.compAlongOrderedFinpartition p₂ c‖*w := by rw [sum_mul]
    _ ≤ ∑ _c : OrderedFinpartition n, ((n:ℝ)+1)*B^n*A*d :=
      sum_le_sum (fun c _ => c3Upg_partition_tame_weighted hn c q₁ q₂ p₁ p₂ hB hA hw hd hq hp hqn hpn hqΔ hpΔ hq1 hp1)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

end CriticalCollapse.Upg277
