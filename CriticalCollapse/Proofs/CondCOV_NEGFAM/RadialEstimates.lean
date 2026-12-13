module

public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_convergence_on_c_in
public import CriticalCollapse.Proofs.YClass.Basic
public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function Filter Topology B0 B0ChainB BnChainA BnChainB Elem NCData Rrx294

set_option autoImplicit false

/-- Restrict the all-orders conclusion of BN-05d to the fixed closed interval,
including its endpoints. The zero member contributes its own fixed norm. -/
theorem COV_NEGFAM_norm_of_radial_bounds {R δ e C : ℝ} (hR : 0 < R)
    (he : e ≤ δ) (hC : 0 ≤ C) (H : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hReach : ∀ ε ∈ Ioo 0 δ, R ≤ H ε)
    (hSmooth : ∀ ε ∈ Ioo 0 δ, ContDiffOn ℝ 3 (d ε) (Icc 0 (H ε)))
    (hSize : ∀ ε ∈ Ioo 0 δ, ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ Icc 0 (H ε),
      |iteratedDerivWithin j (d ε) (Icc 0 (H ε)) ρ| ≤ C) :
    let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    ∀ lam ∈ Ioc (-e) 0,
      YClass.ckNorm 3 R (φMinus lam) ≤ max C (YClass.ckNorm 3 R f) := by
  intro φMinus lam hlam
  by_cases hneg : lam < 0
  · have hε : -lam ∈ Ioo 0 δ := ⟨neg_pos.mpr hneg, (neg_lt.mp hlam.1).trans_le he⟩
    have hSub := Icc_subset_Icc (le_refl (0:ℝ)) (hReach _ hε)
    have hf : φMinus lam = d (-lam) := by funext ρ; exact ite_eq_left hneg
    rw [hf]
    refine (YClass.ckNorm_le hC ?_).trans (le_max_left _ _)
    intro j hj ρ hρ
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have h := hSize _ hε j hj ρ (hSub hρ)
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin] at h ⊢
    rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hR)
      (uniqueDiffOn_Icc (hR.trans_le (hReach _ hε))) ((hSmooth _ hε).of_le hj') hρ]
    exact h
  · have hf : φMinus lam = f := by funext ρ; exact ite_eq_right hneg
    rw [hf]
    exact le_max_right _ _

/-- Four fixed-cone bounds for positive-order derivatives suffice for (iii)
once the fixed interval is reached. Integrating only to R supplies order
zero without needing an upper bound on the moving endpoint H. -/
theorem COV_NEGFAM_norm_of_regional {R δ e B : ℝ} (hR : 0 < R) (hδ : δ ≤ 1)
    (he : e ≤ δ) (hB : 0 ≤ B) (H s₁ s₂ s₃ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hGeom : ∀ ε ∈ Ioo 0 δ, 0 < s₁ ε ∧ s₁ ε < s₂ ε ∧ s₂ ε < s₃ ε ∧ s₃ ε < H ε ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (H ε)) ∧ d ε 0 = (1-ε)*f 0)
    (hReach : ∀ ε ∈ Ioo 0 δ, R ≤ H ε)
    (hSize : ∀ ε ∈ Ioo 0 δ, ∀ I ∈ [Icc 0 (s₁ ε), Icc (s₁ ε) (s₂ ε),
      Icc (s₂ ε) (s₃ ε), Icc (s₃ ε) (H ε)], ∀ j ∈ Icc (1:ℕ) 3, ∀ ρ ∈ I,
      |iteratedDerivWithin j (d ε) I ρ| ≤ B) :
    let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (φMinus lam) ≤ M := by
  intro φMinus
  let C := max B (B*R + |f 0|)
  have hSub (ε : ℝ) (hε : ε ∈ Ioo 0 δ) := Icc_subset_Icc (le_refl (0:ℝ)) (hReach ε hε)
  refine ⟨max C (YClass.ckNorm 3 R f), COV_NEGFAM_norm_of_radial_bounds hR he
    (hB.trans (le_max_left _ _)) (fun _ => R) d f (fun _ _ => le_rfl)
    (fun ε hε => ((hGeom ε hε).2.2.2.2.1.mono (hSub ε hε))) ?_⟩
  intro ε hε
  obtain ⟨h01,h12,h23,h3H,hReg,hCentre⟩ := hGeom ε hε
  have hH := hR.trans_le (hReach ε hε)
  have transfer {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc 0 (H ε))
      {j : ℕ} (hj : j ≤ 3) {ρ : ℝ} (hρ : ρ ∈ Icc a b) :
      iteratedDerivWithin j (d ε) (Icc a b) ρ = iteratedDerivWithin j (d ε) (Icc 0 (H ε)) ρ := by
    have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hI (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hH)
      (hReg.of_le hj') hρ]
  have hJet (j : ℕ) (hj : j ∈ Icc (1:ℕ) 3) (ρ : ℝ) (hρ : ρ ∈ Icc 0 R) :
      |iteratedDerivWithin j (d ε) (Icc 0 R) ρ| ≤ B := by
    rw [transfer hR (hSub ε hε) hj.2 hρ]
    have onPiece {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc 0 (H ε))
        (hp : ρ ∈ Icc a b) (hl : Icc a b ∈ [Icc 0 (s₁ ε), Icc (s₁ ε) (s₂ ε),
          Icc (s₂ ε) (s₃ ε), Icc (s₃ ε) (H ε)]) := by
      simpa only [transfer hab hI hj.2 hp] using hSize ε hε _ hl j hj ρ hp
    rcases le_total ρ (s₁ ε) with h | h
    · exact onPiece h01 (Icc_subset_Icc_right (h12.trans (h23.trans h3H)).le) ⟨hρ.1,h⟩ (by simp)
    rcases le_total ρ (s₂ ε) with h' | h'
    · exact onPiece h12 (Icc_subset_Icc h01.le (h23.trans h3H).le) ⟨h,h'⟩ (by simp)
    rcases le_total ρ (s₃ ε) with h'' | h''
    · exact onPiece h23 (Icc_subset_Icc (h01.trans h12).le h3H.le) ⟨h',h''⟩ (by simp)
    exact onPiece h3H (Icc_subset_Icc_left (h01.trans (h12.trans h23)).le)
      ⟨h'',(hSub ε hε hρ).2⟩ (by simp)
  intro j hj ρ hρ
  cases j with
  | succ j => exact (hJet _ ⟨Nat.succ_le_succ (Nat.zero_le _),hj⟩ ρ hρ).trans (le_max_left _ _)
  | zero =>
    rw [iteratedDerivWithin_zero]
    have hDeriv (s : ℝ) (hs : s ∈ Icc 0 R) : ‖derivWithin (d ε) (Icc 0 R) s‖ ≤ B := by
      simpa only [iteratedDerivWithin_one,Real.norm_eq_abs] using
        hJet 1 (by decide) s hs
    have hDiff := Convex.norm_image_sub_le_of_norm_derivWithin_le
      ((hReg.mono (hSub ε hε)).differentiableOn (by norm_num))
      hDeriv (convex_Icc 0 R) (left_mem_Icc.mpr hR.le) hρ
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hρ.1] at hDiff
    have h0 : |d ε 0| ≤ |f 0| := by
      rw [hCentre,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hε.2.le.trans hδ))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hε.1])
    calc
      |d ε ρ| ≤ |d ε ρ-d ε 0|+|d ε 0| := by simpa using abs_add_le (d ε ρ-d ε 0) (d ε 0)
      _ ≤ B*R+|f 0| := add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hρ.2 hB)) h0
      _ ≤ C := le_max_right _ _

/-- Order zero of the incoming-cone jet estimate gives continuity at the
closed parameter endpoint for every smaller negative parameter interval. -/
theorem COV_NEGFAM_zero_join_of_rate {δ C : ℝ} (hC : 0 < C)
    {g : ℝ → ℝ} {b : ℝ} (hRate : ∀ ε ∈ Ioo 0 δ, |g ε - b| ≤ C * ε)
    {e : ℝ} (he : e ≤ δ) :
    Tendsto (fun lam : ℝ => if lam < 0 then g (-lam) else b)
      (𝓝[Ioc (-e) 0] 0) (𝓝 b) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro τ hτ
  refine ⟨τ / C, div_pos hτ hC, ?_⟩
  intro lam hlam hDist
  by_cases hl : lam < 0
  · have hε : -lam ∈ Ioo 0 δ := ⟨neg_pos.mpr hl, (neg_lt.mp hlam.1).trans_le he⟩
    rw [Real.dist_eq, sub_zero, abs_of_neg hl] at hDist
    rw [ite_eq_left hl, Real.dist_eq]
    exact (hRate _ hε).trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hDist)
  · simpa only [ite_eq_right hl, dist_self] using hτ

/-- On a strip of radial diameter at most Wε, a seam comparison through
order two extends to every radius. Both traces at the seam are taken from
the same C³ scalar on the full attained interval. -/
theorem COV_NEGFAM_second_strip_comparison {l s b H J W M A ε : ℝ} {d f : ℝ → ℝ}
    (hl : 0 ≤ l) (hls : l < s) (hsb : s < b) (hbH : b ≤ H) (hbJ : b ≤ J)
    (hM : 0 ≤ M) (hd : ContDiffOn ℝ 3 d (Icc 0 H)) (hf : ContDiffOn ℝ 3 f (Icc 0 J))
    (hWidth : b-s ≤ W*ε)
    (hSize : ∀ j ∈ Icc (1:ℕ) 3, ∀ z ∈ Icc s b, |iteratedDerivWithin j d (Icc s b) z| ≤ M)
    (hSeam : ∀ i ≤ 2, |iteratedDerivWithin i d (Icc l s) s -
      iteratedDerivWithin i f (Icc 0 J) s| ≤ A*ε) :
    ∀ z ∈ Icc s b, ∀ i ≤ 2, |iteratedDerivWithin i d (Icc s b) z -
      iteratedDerivWithin i f (Icc 0 J) z| ≤ (A+(M+YClass.ckNorm 3 J f)*W)*ε := by
  have hs := hl.trans_lt hls
  have hH := (hs.trans hsb).trans_le hbH
  have hJ := (hs.trans hsb).trans_le hbJ
  have hI := Icc_subset_Icc hs.le hbH
  have hIJ := Icc_subset_Icc hs.le hbJ
  intro z hz i hi
  have jet_at_seam {x y : ℝ} (hxy : x < y) (hxyH : Icc x y ⊆ Icc 0 H)
      (hxyS : s ∈ Icc x y) :
      iteratedDerivWithin i d (Icc x y) s = iteratedDerivWithin i d (Icc 0 H) s := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact congrArg (fun L => L fun _ => (1:ℝ)) (iteratedFDerivWithin_subset hxyH
      (uniqueDiffOn_Icc hxy) (uniqueDiffOn_Icc hH)
      (hd.of_le (by exact_mod_cast (show i ≤ 3 by omega))) hxyS)
  have hsI : s ∈ Icc s b := left_mem_Icc.mpr hsb.le
  have hstep {x y B : ℝ} {g : ℝ → ℝ} (hxy : x < y) (hreg : ContDiffOn ℝ 3 g (Icc x y))
      (hs' : s ∈ Icc x y) (hz' : z ∈ Icc x y)
      (hB : ∀ v ∈ Icc x y, |iteratedDerivWithin (i+1) g (Icc x y) v| ≤ B) :
      |iteratedDerivWithin i g (Icc x y) z - iteratedDerivWithin i g (Icc x y) s| ≤ B*(z-s) := by
    have hdiff := hreg.differentiableOn_iteratedDerivWithin (m := i)
      (by exact_mod_cast (show i < 3 by omega)) (uniqueDiffOn_Icc hxy)
    have h := (convex_Icc x y).norm_image_sub_le_of_norm_derivWithin_le hdiff
      (fun v hv => by simpa only [← iteratedDerivWithin_succ,Real.norm_eq_abs] using hB v hv) hs' hz'
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1)] using h
  have hd' := hstep hsb (hd.mono hI) hsI hz (hSize (i+1) ⟨by omega,by omega⟩)
  have hf' := hstep hJ hf (hIJ hsI) (hIJ hz) (fun v hv =>
    YClass.abs_le_ckNorm (k := 3) hf (show i+1 ≤ 3 by omega) hv)
  have hseam := hSeam i hi
  rw [jet_at_seam hls (Icc_subset_Icc hl (hsb.le.trans hbH)) (right_mem_Icc.mpr hls.le),
    ← jet_at_seam hsb hI hsI] at hseam
  have hdz : z-s ≤ W*ε := (sub_le_sub_right hz.2 s).trans hWidth
  have hlim := mul_le_mul_of_nonneg_left hdz
    (add_nonneg hM (YClass.ckNorm_nonneg (k := 3) (ℓ := J) (f := f)))
  rw [abs_le] at hd' hf' hseam ⊢
  constructor <;> linarith only [hd'.1,hd'.2,hf'.1,hf'.2,hseam.1,hseam.2,hlim]

/-- Compose the four regional common-radius comparisons at the original cut
with the two audited interfaces. The exterior estimate also supplies strict
reach after shrinking epsilon by the fixed background radius gap. -/
theorem COV_NEGFAM_zero_join_of_regional
    (hGlue : Skel.BN_05e) (hCin : Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (η : ℝ) (hη : η ∈ Ioc (0:ℝ) (min (1 / (4 * (n:ℝ))) ((2 - alphaC (b0c n))/4)))
    (CE : ℝ) (hCE : 1 ≤ CE) (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 0)
    (V₀ : ℝ) (hV : 0 < V₀) (Ωb rb φb : ℝ × ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ) (δ : ℝ)
    (hδ : δ ∈ Ioc (0:ℝ) (min 1 (eps1 u))) :
    let c := b0c n
    let S := min (min 1 (kappaLN n c Λ / (2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    let R := rb (u,S/2)
    let T := bnTildeV n u V₀ Ωb rb
    let RE := fun ε w => r ε (u,K ε (invFunOn (T ε) (Icc 0 V₀) w))
    let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) S)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let J := Icc 0 (rb (u,V₀))
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    let estimates := fun (piece : ℝ → Set ℝ) => ∃ C > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
      piece ε ⊆ J ∧ ∀ ρ ∈ piece ε, ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (d ε) (piece ε) ρ - iteratedDerivWithin i f J ρ| ≤ C*ε
    S ∈ Ioo 0 V₀ → 0 < R → R < rb (u,S) → ContDiffOn ℝ 2 f J →
    (∀ ε ∈ Ioo 0 δ, 0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < RE ε S ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (RE ε S))) →
    estimates (fun ε => Icc 0 (ρI ε)) →
    estimates (fun ε => Icc (ρI ε) (ρS ε)) →
    estimates (fun ε => Icc (ρS ε) (ρE ε)) →
    estimates (fun ε => Icc (ρE ε) (RE ε S)) →
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ∀ w ∈ Icc 0 S,
      |RE ε w - rb (u,w)| ≤ B * ε * |u|^(c^2+2-2*η)) →
    ∃ σ ∈ Ioc (0:ℝ) δ, ∃ C > (0:ℝ),
      (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
        |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
          iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
      ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R,
        Tendsto (fun lam : ℝ => if lam < 0 then d (-lam) ρ else f ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ)) := by
  intro c S R T RE X d J f F ρI ρS ρE estimates hS hR hGap hf hGeometry hI hS₁ hS₂ hE hRad
  have hStar : min (min 1 (eps1 u)) (min (min δ δ) (min (min δ δ) δ)) = δ := by
    simp [min_eq_right hδ.2]
  obtain ⟨B,hB,hWhole⟩ := hGlue n hn Λ hΛ η hη u hu V₀ S hS Ωb rb φb K r φ
    δ δ δ δ δ hδ.1 hδ.1 hδ.1 hδ.1 hδ.1
    (by rw [hStar]; exact hGeometry) hI hS₁ hS₂ hE hRad
  rw [hStar] at hWhole
  let D := B * |u|^(c^2+2-2*η)
  have hD : 0 < D := mul_pos hB (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let ε₂ := (rb (u,S)-R)/(2*D)
  have hε₂ : 0 < ε₂ := div_pos (sub_pos.mpr hGap) (by positivity)
  have hReach (ε : ℝ) (he : ε ∈ Ioo 0 δ) (hSmall : ε ≤ ε₂) : R < RE ε S := by
    have hErr := (abs_le.mp ((hWhole ε he).2 S ⟨hS.1.le,le_rfl⟩)).1
    change -(B*ε*|u|^(c^2+2-2*η)) ≤ RE ε S - rb (u,S) at hErr
    have hLimit := (le_div_iff₀ (show 0 < 2*D by positivity)).mp hSmall
    dsimp only [D] at hLimit
    linarith only [hGap,hErr,hLimit]
  obtain ⟨C,hC,hJets⟩ := hCin n hn Λ hΛ CE hCE u hu V₀ hV V₀ ⟨hV,le_rfl⟩ Ωb rb φb hf
    K r φ δ δ δ δ δ ε₂ hδ.1 hδ.1 hδ.1 hδ.1 hδ.1 hε₂
    (by rw [hStar]; exact ⟨B,hB,fun ε he => (hWhole ε he).1⟩)
    (by rw [hStar]; exact fun ε he => (hGeometry ε he).2.2.2.2)
    hR (by rw [hStar]; exact hReach)
  rw [hStar] at hJets
  refine ⟨min δ ε₂,⟨lt_min hδ.1 hε₂,min_le_left _ _⟩,C,hC,hJets,?_⟩
  intro e he ρ hρ
  refine COV_NEGFAM_zero_join_of_rate (g := fun ε => d ε ρ) hC ?_ he
  intro ε hε
  have h := hJets ε hε ρ hρ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDerivWithin_zero] at h
  change |d ε ρ - f ρ| ≤ C*ε
  exact le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_right (abs_nonneg _))) h

end CriticalCollapse.Cond
