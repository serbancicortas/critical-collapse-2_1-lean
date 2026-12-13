module

public import CriticalCollapse.Proofs.NonColl.RealChart
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull RiiX2

/-- Graph node L94-AUDIT (L1294-CLOSE §0 and §2): the real-power
chart is an increasing diffeomorphism of every finite order on the
open negative axis. This supplies the actual GT-32 carrier, with no
integer parameter and no extension through zero. -/
theorem l94Audit_realChartDiffeomorphism {m : ℝ} (hm : 0 < m) (k : ℕ) :
    IsIncrDiffeoOn k (l94VChart m) (inverseVChart m) (Iio 0) (Iio 0) := by
  obtain ⟨hf,hg,hl,hr⟩ := l94Audit_chartInverse hm
  refine ⟨ordConnected_Iio,ordConnected_Iio,
    ⟨-2,by norm_num,-1,by norm_num,by norm_num⟩,
    hf,hg,hl,hr,(l94Audit_chartSmooth m).of_le (by simp),
    (l94Audit_inverseSmooth m).of_le (by simp),?_⟩
  intro x hx y hy hxy
  have hpower : 0 < 1/(2*m) := by positivity
  have habs : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
  have hlt := Real.rpow_lt_rpow (abs_nonneg y) habs hpower
  exact neg_lt_neg hlt

/-- Graph node L94-AUDIT (L1294-CLOSE §0): the inverse real-power
chart has the manuscript's positive Jacobian at every negative V. -/
theorem l94Audit_inverseJacobian {m V : ℝ} (hm : 0 < m) (hV : V < 0) :
    derivWithin (inverseVChart m) (Iio 0) V = 2*m*|V|^(2*m-1) ∧
      0 < derivWithin (inverseVChart m) (Iio 0) V := by
  have hp : 0 < -V := neg_pos.mpr hV
  have hd := ((((hasDerivAt_id V).neg).rpow_const (p := 2*m) (Or.inl hp.ne')).neg)
  change HasDerivAt (fun v : ℝ => -(-v)^(2*m))
    (-(-1*(2*m)*(-V)^(2*m-1))) V at hd
  have heq : EqOn (inverseVChart m) (fun v : ℝ => -(-v)^(2*m)) (Iio 0) := by
    intro v hv
    simp only [inverseVChart,abs_of_neg hv]
  constructor
  · rw [derivWithin_congr heq (heq hV),
      hd.hasDerivWithinAt.derivWithin (isOpen_Iio.uniqueDiffWithinAt hV),abs_of_neg hV]
    ring
  · exact (l94Audit_realChartDiffeomorphism hm 1).symm.derivWithin_pos le_rfl hV

/-- Graph node L94-AUDIT (L1294-CLOSE §2): specializing the landed
GT-32 covariance theorem to the smooth real-m chart proves all five
field equations and the full classical regularity in (u,V). The
transformed lapse uses the inverse Jacobian, equal to the source
factor 2m|V|^(2m-1). No n>=4 theorem is instantiated at real m. -/
theorem l94Audit_realChartCovariance
    {m Λ : ℝ} (hm : 0 < m) (k : ℕ)
    {D : Set (ℝ × ℝ)} (hD : ∀ p ∈ D, p.2 < 0)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let DV := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' D
    let ΩV := fun p : ℝ × ℝ =>
      Ω (p.1,inverseVChart m p.2) * derivWithin (inverseVChart m) (Iio 0) p.2
    let rV := fun p : ℝ × ℝ => r (p.1,inverseVChart m p.2)
    let φV := fun p : ℝ × ℝ => φ (p.1,inverseVChart m p.2)
    (IsDoubleNullSolution k Λ DV ΩV rV φV ↔ IsDoubleNullSolution k Λ D Ω r φ) ∧
    (IsDoubleNullSolution k Λ D Ω r φ → ∀ p ∈ D,
      hawkingMass Λ DV ΩV rV (p.1,l94VChart m p.2) = hawkingMass Λ D Ω r p ∧
      SignType.sign (partialV DV rV (p.1,l94VChart m p.2)) =
        SignType.sign (partialV D r p)) := by
  let g := l94VChart m
  let gi := inverseVChart m
  let DV := (fun p : ℝ × ℝ => (p.1,g p.2)) '' D
  let ΩV := fun p : ℝ × ℝ => Ω (p.1,gi p.2) * derivWithin gi (Iio 0) p.2
  let rV := fun p : ℝ × ℝ => r (p.1,gi p.2)
  let φV := fun p : ℝ × ℝ => φ (p.1,gi p.2)
  have hi : IsIncrDiffeoOn (k+1) id id (univ : Set ℝ) univ := by
    refine ⟨ordConnected_univ,ordConnected_univ,
      ⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,
      fun _ _ => rfl,contDiffOn_id,contDiffOn_id,?_⟩
    intro x _ y _ hxy
    exact hxy
  have hg : IsIncrDiffeoOn (k+1) g gi (Iio 0) (Iio 0) :=
    l94Audit_realChartDiffeomorphism hm (k+1)
  have R : IsNullReparam (k+1) id id g gi univ univ (Iio 0) (Iio 0) D DV :=
    ⟨hi,hg,fun p hp => ⟨mem_univ _,hD p hp⟩,rfl⟩
  have hr : ∀ p ∈ D, rV (p.1,g p.2) = r p := by
    intro p hp
    dsimp [rV]
    rw [hg.leftInvOn (hD p hp)]
  have hφ : ∀ p ∈ D, φV (p.1,g p.2) = φ p := by
    intro p hp
    dsimp [φV]
    rw [hg.leftInvOn (hD p hp)]
  have hΩ : ∀ p ∈ D, ΩV (p.1,g p.2) =
      Ω p / (derivWithin id univ p.1 * derivWithin g (Iio 0) p.2) := by
    intro p hp
    dsimp [ΩV]
    rw [hg.leftInvOn (hD p hp),hg.derivWithin_inv_eq (by omega) (hg.mapsTo (hD p hp)),
      hg.leftInvOn (hD p hp)]
    simp [derivWithin_univ,div_eq_mul_inv]
  exact ⟨isDoubleNullSolution_reparam_iff R hr hφ hΩ,
    fun hs p hp => hawkingMass_sign_reparam R hr hφ hΩ hs hp⟩

/-- Graph node L94-AUDIT (L1294-CLOSE §0): the source's either-sign
range 3/4<=c²<1 gives a real m>=2 and the exact identity used in the
real-m computations. No integrality assertion is made. -/
theorem l94Audit_sourceParameters {c : ℝ} (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    let m := 1/(2*(1-c^2))
    2 ≤ m ∧ 0 < m ∧ 2*m*c^2 = 2*m-1 ∧ c ≠ 0 := by
  have hd : 0 < 2*(1-c^2) := by nlinarith
  have hm : 2 ≤ 1/(2*(1-c^2)) := (le_div_iff₀ hd).mpr (by nlinarith)
  have he : 1/(2*(1-c^2)) * (2*(1-c^2)) = 1 := by
    exact one_div_mul_cancel hd.ne'
  refine ⟨hm,by linarith,by nlinarith,?_⟩
  intro hz
  rw [hz] at hc
  norm_num at hc

end CriticalCollapse.NonColl
