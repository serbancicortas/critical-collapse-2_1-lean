module

public import CriticalCollapse.Proofs.Core239.BallLimit
public import CriticalCollapse.Proofs.Core239.LowNorm
public import CriticalCollapse.Proofs.Core239.Nonempty
public import CriticalCollapse.Proofs.C3Ab3Full.Abel

@[expose] public section
namespace CriticalCollapse.B03265
open Set Filter Topology YClass Core239 Gt18L2

/-- The source third-order trace ball B³ inside B_F,
 . -/
def thirdTraceBall (β δ K K3 a : ℝ) : Set (ℝ → ℝ) :=
  {F | F ∈ traceBall β δ K a ∧ ContDiffOn ℝ 3 F (Icc 0 δ) ∧
    BddAbove (holderSet β δ (iteratedDerivWithin 3 F (Icc 0 δ))) ∧
    c3HolderNorm β δ F ≤ K3}

/-- Graph node C3-CT-MAIN/route-banach, closedness step
: the exact C^k plus top Holder sum bound survives
pointwise convergence of all jets, including the endpoints. -/
theorem holderNorm_limit {β δ K : ℝ} {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (k : ℕ) (hδ : 0 < δ)
    (hfs : ∀ n, ContDiffOn ℝ k (fs n) (Icc 0 δ))
    (hH : ∀ n, BddAbove (holderSet β δ (iteratedDerivWithin k (fs n) (Icc 0 δ))))
    (hn : ∀ n, ckNorm k δ (fs n) +
      holderSemi β δ (iteratedDerivWithin k (fs n) (Icc 0 δ)) ≤ K)
    (_hf : ContDiffOn ℝ k f (Icc 0 δ))
    (hl : ∀ j, j ≤ k → ∀ x, x ∈ Icc 0 δ →
      Tendsto (fun n => iteratedDerivWithin j (fs n) (Icc 0 δ) x) atTop
        (𝓝 (iteratedDerivWithin j f (Icc 0 δ) x))) :
    BddAbove (holderSet β δ (iteratedDerivWithin k f (Icc 0 δ))) ∧
    ckNorm k δ f + holderSemi β δ (iteratedDerivWithin k f (Icc 0 δ)) ≤ K := by
  have hK : 0 ≤ K := by
    have h := hn 0
    linarith [ckNorm_nonneg (k := k) (ℓ := δ) (f := fs 0),
      Inv216.norm_two_nonneg_holder (γ := β) (δ := δ)
        (G := iteratedDerivWithin k (fs 0) (Icc 0 δ))]
  have hb : ∀ j, j ≤ k → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j f (Icc 0 δ) x| ≤ K := by
    intro j hj x hx
    apply le_of_tendsto (hl j hj x hx).abs (Eventually.of_forall ?_)
    intro n
    exact (abs_le_ckNorm (hfs n) hj hx).trans
      ((le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans (hn n))
  have hq (x y : ℝ) (hx : x ∈ Icc 0 δ) (hy : y ∈ Icc 0 δ) (_hxy : x ≠ y) :
      Tendsto (fun n => |iteratedDerivWithin k (fs n) (Icc 0 δ) x -
        iteratedDerivWithin k (fs n) (Icc 0 δ) y| / |x - y| ^ β) atTop
        (𝓝 (|iteratedDerivWithin k f (Icc 0 δ) x -
          iteratedDerivWithin k f (Icc 0 δ) y| / |x - y| ^ β)) :=
    ((hl k le_rfl x hx).sub (hl k le_rfl y hy)).abs.div_const _
  have hmix : ∀ j, j ≤ k → ∀ z, z ∈ Icc 0 δ → ∀ x, x ∈ Icc 0 δ →
      ∀ y, y ∈ Icc 0 δ → x ≠ y →
      |iteratedDerivWithin j f (Icc 0 δ) z| +
        |iteratedDerivWithin k f (Icc 0 δ) x - iteratedDerivWithin k f (Icc 0 δ) y| /
          |x - y| ^ β ≤ K := by
    intro j hj z hz x hx y hy hxy
    apply le_of_tendsto ((hl j hj z hz).abs.add (hq x y hx hy hxy))
      (Eventually.of_forall ?_)
    intro n
    exact (add_le_add (abs_le_ckNorm (hfs n) hj hz)
      (le_csSup (hH n) ⟨x, hx, y, hy, hxy, rfl⟩)).trans (hn n)
  have hs : ∀ j, j ≤ k → ∀ z, z ∈ Icc 0 δ →
      holderSemi β δ (iteratedDerivWithin k f (Icc 0 δ)) ≤
        K - |iteratedDerivWithin j f (Icc 0 δ) z| := by
    intro j hj z hz
    apply Real.sSup_le _ (sub_nonneg.mpr (hb j hj z hz))
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    linarith [hmix j hj z hz x hx y hy hxy]
  have hsemi := hs 0 (Nat.zero_le _) 0 ⟨le_rfl, hδ.le⟩
  simp only [iteratedDerivWithin_zero] at hsemi
  have hsemiK : holderSemi β δ (iteratedDerivWithin k f (Icc 0 δ)) ≤ K := by
    linarith [abs_nonneg (f 0)]
  have hholder : BddAbove (holderSet β δ (iteratedDerivWithin k f (Icc 0 δ))) := by
    refine ⟨K, ?_⟩
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have h := hmix 0 (Nat.zero_le _) 0 ⟨le_rfl, hδ.le⟩ x hx y hy hxy
    simp only [iteratedDerivWithin_zero] at h
    linarith [abs_nonneg (f 0)]
  refine ⟨hholder, ?_⟩
  have hck := ckNorm_le (sub_nonneg.mpr hsemiK)
    (fun j hj z hz => by linarith [hs j hj z hz])
  linarith [hck]

/-- Graph node C3-CT-MAIN/route-banach, compactness step
: bounded C^k,beta balls have subsequential uniform jet
limits with the same sum norm. The proof uses the landed compactJets. -/
theorem holderNorm_compact {β δ K : ℝ} (k : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K)
    {fs : ℕ → ℝ → ℝ}
    (hfs : ∀ n, ContDiffOn ℝ k (fs n) (Icc 0 δ))
    (hH : ∀ n, BddAbove (holderSet β δ (iteratedDerivWithin k (fs n) (Icc 0 δ))))
    (hn : ∀ n, ckNorm k δ (fs n) +
      holderSemi β δ (iteratedDerivWithin k (fs n) (Icc 0 δ)) ≤ K) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono σ ∧
      ContDiffOn ℝ k f (Icc 0 δ) ∧
      BddAbove (holderSet β δ (iteratedDerivWithin k f (Icc 0 δ))) ∧
      ckNorm k δ f + holderSemi β δ (iteratedDerivWithin k f (Icc 0 δ)) ≤ K ∧
      ∀ j, j ≤ k → TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fs (σ n)) (Icc 0 δ))
        (iteratedDerivWithin j f (Icc 0 δ)) atTop (Icc 0 δ) := by
  have hb : ∀ n j, j ≤ k → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j (fs n) (Icc 0 δ) x| ≤ K := by
    intro n j hj x hx
    exact (abs_le_ckNorm (hfs n) hj hx).trans
      ((le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans (hn n))
  have hHjets : ∀ n j, j ≤ k → ∀ x, x ∈ Icc 0 δ → ∀ y, y ∈ Icc 0 δ →
      |iteratedDerivWithin j (fs n) (Icc 0 δ) y -
        iteratedDerivWithin j (fs n) (Icc 0 δ) x| ≤ K * |y - x| ^ β := by
    intro n j hj x hx y hy
    by_cases hxy : y = x
    · subst y
      simp only [sub_self, abs_zero]
      positivity
    have ht : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    by_cases hj2 : j = k
    · subst j
      have hq := le_csSup (hH n) ⟨y, hy, x, hx, hxy, rfl⟩
      have hsemi : holderSemi β δ (iteratedDerivWithin k (fs n) (Icc 0 δ)) ≤ K := by
        linarith [hn n, ckNorm_nonneg (k := k) (ℓ := δ) (f := fs n)]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos ht β)).mp (hq.trans hsemi)
    · have hj' : j + 1 ≤ k := by omega
      have hreg : DifferentiableOn ℝ (iteratedDerivWithin j (fs n) (Icc 0 δ)) (Icc 0 δ) :=
        (hfs n).differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : j < k))
          (uniqueDiffOn_Icc hδ)
      have hd : ∀ z ∈ Icc 0 δ,
          |derivWithin (iteratedDerivWithin j (fs n) (Icc 0 δ)) (Icc 0 δ) z| ≤ K := by
        intro z hz
        rw [← iteratedDerivWithin_succ]
        exact hb n (j + 1) hj' z hz
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hreg z hz).hasDerivWithinAt)
        (fun z hz => by simpa only [Real.norm_eq_abs] using hd z hz)
        (convex_Icc (0 : ℝ) δ) hx hy
      have ht1 : |y - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hp : |y - x| ≤ |y - x| ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ1
      have hm' : |iteratedDerivWithin j (fs n) (Icc 0 δ) y -
          iteratedDerivWithin j (fs n) (Icc 0 δ) x| ≤ K * |y - x| :=
        by simpa only [Real.norm_eq_abs] using hm
      exact hm'.trans (mul_le_mul_of_nonneg_left hp hK)
  obtain ⟨σ, f, hσ, hf, hl⟩ := compactJets hδ hβ k fs hfs hb hHjets
  obtain ⟨hB, hnF⟩ := holderNorm_limit k hδ (fun n => hfs (σ n))
    (fun n => hH (σ n)) (fun n => hn (σ n)) hf
    (fun j hj x hx => (hl j hj).tendsto_at hx)
  exact ⟨σ, f, hσ, hf, hB, hnF, hl⟩

/-- Graph node C3-CT-MAIN/route-banach, closedness step
: B³ is sequentially compact in C³, with both
its original C²,beta radius and its C³,beta radius unchanged. -/
theorem thirdTraceBall_compact {β δ K K3 a : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK3 : 0 ≤ K3)
    {fs : ℕ → ℝ → ℝ} (hfs : ∀ n, fs n ∈ thirdTraceBall β δ K K3 a) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono σ ∧ f ∈ thirdTraceBall β δ K K3 a ∧
      ∀ j, j ≤ 3 → TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fs (σ n)) (Icc 0 δ))
        (iteratedDerivWithin j f (Icc 0 δ)) atTop (Icc 0 δ) := by
  obtain ⟨σ, f, hσ, hf, hH, hn, hl⟩ := holderNorm_compact 3 hδ hδ1 hβ hβ1 hK3
    (fun n => (hfs n).2.1) (fun n => (hfs n).2.2.1) (fun n => (hfs n).2.2.2)
  have hlow : f ∈ traceBall β δ K a := traceBall_limit hδ (fun n => (hfs (σ n)).1)
    (hf.of_le (by norm_num)) (fun j hj x hx => (hl j (by omega)).tendsto_at hx)
  exact ⟨σ,f,hσ,⟨hlow,hf,hH,hn⟩,hl⟩

/-- Graph node C3-CT-MAIN/route-banach, setup:
the constant vertex trace lies in B³ whenever its value is bounded
by the two prescribed radii. -/
theorem thirdTraceBall_const {β δ K K3 a : ℝ} (ha : |a| ≤ K) (ha3 : |a| ≤ K3) :
    (fun _ => a) ∈ thirdTraceBall β δ K K3 a := by
  have hder : iteratedDerivWithin 3 (fun _ : ℝ => a) (Icc 0 δ) = fun _ => 0 := by
    ext x
    simp [iteratedDerivWithin_const]
  have hH : holderSemi β δ (iteratedDerivWithin 3 (fun _ : ℝ => a) (Icc 0 δ)) = 0 := by
    rw [hder, holderSemi_const]
  have hc : ckNorm 3 δ (fun _ : ℝ => a) ≤ |a| := by
    apply ckNorm_le (abs_nonneg a)
    intro j hj x hx
    by_cases hj0 : j = 0
    · simp [iteratedDerivWithin_const, hj0]
    · simp [iteratedDerivWithin_const, hj0, abs_nonneg]
  refine ⟨traceBall_const ha,contDiffOn_const,?_,?_⟩
  · refine ⟨0,?_⟩
    rintro q ⟨x,hx,y,hy,hxy,rfl⟩
    simp [hder]
  · unfold c3HolderNorm
    rw [hH,add_zero]
    exact hc.trans ha3

end CriticalCollapse.B03265
