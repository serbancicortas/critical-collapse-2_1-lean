module

public import CriticalCollapse.Proofs.BnChainA.SmoothCoordinate
public import CriticalCollapse.Proofs.B0x287.Radius
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology
open scoped ContDiff

/-- Graph node BNC-01, smooth source exterior chart
: V(v)=-|v|^(1/(2n)) is smooth and has
strictly positive derivative on the entire negative interval. -/
theorem bnc01_power_chart {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞ (B0.b0Vchart n) (Iio 0) ∧
    ∀ v < 0, 0 < deriv (B0.b0Vchart n) v := by
  let q : ℝ := 1/(2*(n:ℝ))
  have hq : 0 < q := B0.chartExp_pos hn
  have hc : ContDiffOn ℝ ∞ (fun v : ℝ => -(-v)^q) (Iio 0) :=
    ((contDiffOn_id.neg).rpow_const_of_ne (fun v hv => (neg_pos.mpr hv).ne')).neg
  have he : EqOn (B0.b0Vchart n) (fun v : ℝ => -(-v)^q) (Iio 0) := by
    intro v hv
    simp only [B0.b0Vchart,abs_of_neg hv,q]
  refine ⟨hc.congr he,?_⟩
  intro v hv
  have hd : HasDerivAt (fun t : ℝ => -(-t)^q) (q*(-v)^(q-1)) v := by
    convert (((hasDerivAt_id v).neg).rpow_const (p := q)
      (Or.inl (neg_pos.mpr hv).ne')).neg using 1
    · funext t
      rfl
    · simp only [Pi.neg_apply,id_eq]
      ring
  have hd' : HasDerivAt (B0.b0Vchart n) (q*(-v)^(q-1)) v :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds hv] with t ht
      exact he ht)
  rw [hd'.deriv]
  exact mul_pos hq (Real.rpow_pos_of_pos (neg_pos.mpr hv) _)

/-- Graph node BNC-01, finite norms on an actual compact chart
: finitely many continuous within-interval
jets have one finite positive bound, including both endpoints. -/
theorem bnc01_compact_jet_bound {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {m : ℕ} (hf : ContDiffOn ℝ m f (Icc a b)) :
    ∃ C > 0, ∀ j : ℕ, j ≤ m → ∀ x ∈ Icc a b,
      |iteratedDerivWithin j f (Icc a b) x| ≤ C := by
  have hcont (j : ℕ) (hj : j ≤ m) :
      ContinuousOn (iteratedDerivWithin j f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)
  have key : ∀ k : ℕ, k ≤ m → ∃ C > 0, ∀ j : ℕ, j ≤ k → ∀ x ∈ Icc a b,
      |iteratedDerivWithin j f (Icc a b) x| ≤ C := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 0 hk)
      refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
      intro j hj x hx
      have hj0 : j=0 := by omega
      subst j
      exact (show |iteratedDerivWithin 0 f (Icc a b) x| ≤ B by
        simpa only [Real.norm_eq_abs] using hB x hx).trans (le_max_right _ _)
    | succ k ih =>
      intro hk
      obtain ⟨C,hC,hbound⟩ := ih (by omega)
      obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont (k+1) hk)
      refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
      intro j hj x hx
      by_cases hle : j ≤ k
      · exact (hbound j hle x hx).trans (le_max_left _ _)
      · have he : j=k+1 := by omega
        subst j
        exact (show |iteratedDerivWithin (k+1) f (Icc a b) x| ≤ B by
          simpa only [Real.norm_eq_abs] using hB x hx).trans (le_max_right _ _)
  exact key m le_rfl

/-- Graph node BNC-01, closed-interval inverse and two C4 bounds
. The interval inverse is constructed, and its
norm is bounded using the positive source derivative and compactness. -/
theorem bnc01_compact_diffeomorphism {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) :
    DoubleNull.IsIncrDiffeoOn 4 f (Function.invFunOn f (Icc a b))
      (Icc a b) (Icc (f a) (f b)) ∧
    ∃ C > 0, ∀ j : ℕ, j ≤ 4 →
      (∀ x ∈ Icc a b, |iteratedDerivWithin j f (Icc a b) x| ≤ C) ∧
      (∀ y ∈ Icc (f a) (f b),
        |iteratedDerivWithin j (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) y| ≤ C) := by
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
    hf (by norm_num) hp
  have hi : f '' Icc a b = Icc (f a) (f b) :=
    hf.continuousOn.image_Icc_of_monotoneOn hab.le hd.strictMonoOn.monotoneOn
  have hd' : DoubleNull.IsIncrDiffeoOn 4 f (Function.invFunOn f (Icc a b))
      (Icc a b) (Icc (f a) (f b)) := hi ▸ hd
  have hfb : f a < f b := hd.strictMonoOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  obtain ⟨C,hC,hCb⟩ := bnc01_compact_jet_bound hab hf
  obtain ⟨B,hB,hBb⟩ := bnc01_compact_jet_bound hfb hd'.contDiffOn_inv
  refine ⟨hd',max C B,hC.trans_le (le_max_left _ _),?_⟩
  intro j hj
  exact ⟨fun x hx => (hCb j hj x hx).trans (le_max_left _ _),
    fun y hy => (hBb j hj y hy).trans (le_max_right _ _)⟩

/-- Graph node BNC-01, source choice of h with no degeneracy
: the actual power chart supplies one
epsilon-independent smooth increasing coordinate, both exact tails,
and C4 map/inverse bounds on every fixed compact negative range.
The inverse derivatives at compact endpoints are within-domain. -/
theorem bnc01_source_coordinate {n : ℕ} (hn : 1 ≤ n)
    {vStar : ℝ} (hvStar : vStar < 0) :
    ∃ h : ℝ → ℝ, ∃ κ : ℝ,
    ContDiffOn ℝ ∞ h (Iio 0) ∧ StrictMonoOn h (Iio 0) ∧
    (∀ v < 0, 0 < deriv h v) ∧
    (∀ v ≤ vStar, h v=v) ∧
    (∀ v ∈ Ico (vStar/2) 0, h v=B0.b0Vchart n v+κ) ∧
    ∀ a b : ℝ, a < b → b < 0 →
      DoubleNull.IsIncrDiffeoOn 4 h (Function.invFunOn h (Icc a b))
        (Icc a b) (Icc (h a) (h b)) ∧
      ∃ C > 0, ∀ j : ℕ, j ≤ 4 →
        (∀ x ∈ Icc a b, |iteratedDerivWithin j h (Icc a b) x| ≤ C) ∧
        (∀ y ∈ Icc (h a) (h b),
          |iteratedDerivWithin j (Function.invFunOn h (Icc a b)) (Icc (h a) (h b)) y| ≤ C) := by
  obtain ⟨hV,hVp⟩ := bnc01_power_chart hn
  let h := bnc01Coordinate vStar (B0.b0Vchart n)
  obtain ⟨hc,hm,hp⟩ := bnc01_coordinate_smooth hvStar hV hVp
  refine ⟨h,h (vStar/2)-B0.b0Vchart n (vStar/2),hc,hm,hp,
    fun v hv => bnc01_coordinate_eq_identity hvStar hV hVp hv,
    bnc01_coordinate_eq_exterior hvStar hV hVp,?_⟩
  intro a b hab hb
  have hsub : Icc a b ⊆ Iio (0:ℝ) := fun x hx => hx.2.trans_lt hb
  have hf : ContDiffOn ℝ 4 h (Icc a b) := (hc.of_le (by simp)).mono hsub
  apply bnc01_compact_diffeomorphism hab hf
  intro x hx
  rw [((bnc01_coordinate_hasDerivAt hvStar hV hVp (hsub hx)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab x hx)]
  exact (bnc01_slope_properties hvStar hV hVp).2.1 x (hsub hx)

end CriticalCollapse.BnChainA
