module

public import CriticalCollapse.Proofs.CextO2.LocalGauge
public import CriticalCollapse.Proofs.CextO.ForwardGauge

@[expose] public section

namespace CriticalCollapse.CextO2

open Set DoubleNull BdBondi

/-- Graph node GT-CT-PERS-L#K2-uniform, inverse-gauge calculus
: slopes f'>=2/K and |f''|<=2G give the sharp
closed-interval inverse bounds |(f^-1)'|<=K/2 and |(f^-1)''|<=GK^3/4. -/
theorem inverseGauge_jets {I J : Set ℝ} {f fi : ℝ → ℝ} {K G : ℝ}
    (h : IsIncrDiffeoOn 3 f fi I J) (hK : 0 < K) (hG : 0 ≤ G)
    (hfirst : ∀ x ∈ I, 2/K ≤ derivWithin f I x)
    (hsecond : ∀ x ∈ I, |iteratedDerivWithin 2 f I x| ≤ 2*G) :
    ∀ y ∈ J, |derivWithin fi J y| ≤ K/2 ∧ |iteratedDerivWithin 2 fi J y| ≤ G*K^3/4 := by
  intro y hy
  have hx := h.mapsTo_inv hy
  have hpos := h.derivWithin_pos (by norm_num) hx
  have hInv := h.derivWithin_inv_eq (by norm_num) hy
  have hfiPos := h.symm.derivWithin_pos (by norm_num) hy
  have hInvBound : |derivWithin fi J y| ≤ K/2 := by
    rw [abs_of_pos hfiPos,hInv]
    have hh := inv_anti₀ (by positivity : 0 < 2/K) (hfirst _ hx)
    simpa only [inv_div] using hh
  have hcomp := iteratedDerivWithin_comp_two (g := f) (f := fi) (x := y)
    (h.contDiffOn.of_le (by norm_num) _ hx) (h.contDiffOn_inv.of_le (by norm_num) _ hy)
    h.uniqueDiffOn h.uniqueDiffOn' hy h.mapsTo_inv
  have he : EqOn (f ∘ fi) id J := fun y hy => h.rightInvOn hy
  have hzero : iteratedDerivWithin 2 (f ∘ fi) J y = 0 := by
    rw [iteratedDerivWithin_congr he hy,iteratedDerivWithin_id (h := h.uniqueDiffOn') (hx := hy)]
    norm_num
  rw [hzero] at hcomp
  have heq : derivWithin f I (fi y)*iteratedDerivWithin 2 fi J y =
      -(iteratedDerivWithin 2 f I (fi y)*derivWithin fi J y^2) := by linarith
  have heabs := congrArg abs heq
  rw [abs_mul,abs_neg,abs_mul,abs_pow,abs_of_pos hpos] at heabs
  have hInvLe : (derivWithin f I (fi y))⁻¹ ≤ K/2 := by
    rw [← hInv]
    exact (le_abs_self _).trans hInvBound
  refine ⟨hInvBound,?_⟩
  calc |iteratedDerivWithin 2 fi J y| =
        (|iteratedDerivWithin 2 f I (fi y)| *|derivWithin fi J y|^2)*(derivWithin f I (fi y))⁻¹ := by
          apply (eq_mul_inv_iff_mul_eq₀ hpos.ne').mpr
          nlinarith [heabs]
    _ ≤ (2*G*(K/2)^2)*(K/2) := by
        gcongr
        exact hsecond _ hx
    _ = G*K^3/4 := by ring

/-- Graph node GT-CT-PERS-L#K2-uniform, composition calculus
: the local centre-normalized trace F o f^-1 has
uniform C2 jet bounds affine in the model second-derivative bound C. -/
theorem inverseGauge_comp_jets {I J : Set ℝ} {f fi F : ℝ → ℝ} {K G V C : ℝ}
    (h : IsIncrDiffeoOn 3 f fi I J) (hK : 0 < K) (hG : 0 ≤ G) (_hV : 0 ≤ V) (hC : 0 ≤ C)
    (hfirst : ∀ x ∈ I, 2/K ≤ derivWithin f I x)
    (hsecond : ∀ x ∈ I, |iteratedDerivWithin 2 f I x| ≤ 2*G)
    (hF : ContDiffOn ℝ 2 F I)
    (hFjets : ∀ x ∈ I, |F x| ≤ V ∧ |derivWithin F I x| ≤ K ∧ |iteratedDerivWithin 2 F I x| ≤ C) :
    ContDiffOn ℝ 2 (F ∘ fi) J ∧
    ∀ y ∈ J, |(F ∘ fi) y| ≤ V ∧ |derivWithin (F ∘ fi) J y| ≤ K^2/2 ∧
      |iteratedDerivWithin 2 (F ∘ fi) J y| ≤ C*K^2/4+G*K^4/4 := by
  have hfi2 : ContDiffOn ℝ 2 fi J := h.contDiffOn_inv.of_le (by norm_num)
  refine ⟨hF.comp hfi2 h.mapsTo_inv,?_⟩
  intro y hy
  have hx := h.mapsTo_inv hy
  have hi := inverseGauge_jets h hK hG hfirst hsecond y hy
  have hmodel := hFjets _ hx
  have hdf := ((hF.differentiableOn (by norm_num) _ hx).hasDerivWithinAt.comp y
    (h.symm.hasDerivWithinAt (by norm_num) hy) h.mapsTo_inv).derivWithin (h.uniqueDiffOn' y hy)
  have hdd := iteratedDerivWithin_comp_two (g := F) (f := fi) (x := y)
    (hF _ hx) (hfi2 _ hy) h.uniqueDiffOn h.uniqueDiffOn' hy h.mapsTo_inv
  refine ⟨hmodel.1,?_,?_⟩
  · rw [hdf,abs_mul]
    calc |derivWithin F I (fi y)| *|derivWithin fi J y| ≤ K*(K/2) := mul_le_mul hmodel.2.1 hi.1 (abs_nonneg _) hK.le
      _ = K^2/2 := by ring
  · rw [hdd]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow]
    calc |iteratedDerivWithin 2 F I (fi y)| *|derivWithin fi J y|^2+
        |derivWithin F I (fi y)| *|iteratedDerivWithin 2 fi J y|
        ≤ C*(K/2)^2+K*(G*K^3/4)  := by
          gcongr
          · exact hmodel.2.2
          · exact hi.1
          · exact hmodel.2.1
          · exact hi.2
      _ = C*K^2/4+G*K^4/4 := by ring

/-- Graph node GT-CT-PERS-L#K2-uniform, norm assembly
: the pointwise inverse-gauge estimates control the
actual maximum C2 norm on the image interval, uniformly in its vertex. -/
theorem inverseGauge_comp_c2Norm {I J : Set ℝ} {f fi F : ℝ → ℝ} {K G V C : ℝ}
    (h : IsIncrDiffeoOn 3 f fi I J) (hK : 0 < K) (hG : 0 ≤ G) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hfirst : ∀ x ∈ I, 2/K ≤ derivWithin f I x)
    (hsecond : ∀ x ∈ I, |iteratedDerivWithin 2 f I x| ≤ 2*G)
    (hF : ContDiffOn ℝ 2 F I)
    (hFjets : ∀ x ∈ I, |F x| ≤ V ∧ |derivWithin F I x| ≤ K ∧ |iteratedDerivWithin 2 F I x| ≤ C) :
    gaugeC2Norm J (F ∘ fi) ≤ V+K^2/2+C*K^2/4+G*K^4/4 := by
  have hh := (inverseGauge_comp_jets h hK hG hV hC hfirst hsecond hF hFjets).2
  obtain ⟨y,hy⟩ := h.nontrivial'.nonempty
  apply csSup_le
  · exact ⟨|iteratedDerivWithin 0 (F ∘ fi) J y|,0,by norm_num,y,hy,rfl⟩
  · rintro z ⟨j,hj,x,hx,rfl⟩
    have hb := hh x hx
    interval_cases j
    · simp only [iteratedDerivWithin_zero]
      nlinarith [sq_nonneg K, mul_nonneg hC (sq_nonneg K),mul_nonneg hG (pow_nonneg hK.le 4)]
    · simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
      nlinarith [mul_nonneg hC (sq_nonneg K),mul_nonneg hG (pow_nonneg hK.le 4)]
    · nlinarith [sq_nonneg K]

end CriticalCollapse.CextO2
