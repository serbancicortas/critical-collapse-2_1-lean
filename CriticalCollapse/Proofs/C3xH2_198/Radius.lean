module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Lapse6

@[expose] public section
namespace CriticalCollapse.C3xH2_198
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2.Unique Loc4 Loc4b CentreExt DoubleNull
open Abel GtCt14 Flat
open scoped ENNReal
open CriticalCollapse.Znorm186 hiding c3xH2_radiusFactors c3xH2_radius c3xH2_scalarFactors
  c3xH2_scalar_regular c3xH2_scalar c3xH2_oneStep c3xH2_phiInvariant c3xH2_start
  c3xH2_exists_bounded c3xH2_solutionBound c3xH2_sourceNorm c3xH2_classes
open scoped ENNReal

/-- Graph node C3X-H2: all radius-source lower
factors and the single top lapse factor are controlled in the actual ball.
The hypotheses are the free kappa2/eta2 setting. -/
theorem c3xH2_radiusFactors {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hδ : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (radiusSource Λ X))) ≤
      ENNReal.ofReal (10*smallL2 Λ κ^4*
        (smallL2 Λ κ+3*(zTwo α (deltaJ t₀ δ) X).toReal)) ∧
    (∀ i j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (radiusSource Λ X)) p| ≤
        24*bigL2 Λ κ^3) := by
  let M := bigM2 Λ κ
  let L := bigL2 Λ κ
  let l := smallL2 Λ κ
  let D := deltaJ t₀ δ
  let Z := (zTwo α D X).toReal
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have h0 := fC2Norm_nonneg t₀ δ F
    have hsq : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [M,bigM2]
    linarith
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hδB : δ ≤ min 1 (Real.sqrt (2*M))⁻¹ := by
    refine le_min hδ1 ?_
    exact hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb := Loc4Ball156.loc4Ball hΛ hF hM hδB hX
  obtain ⟨hL1,hrn,hwn,_hφn⟩ := hb.2.2.2.2.2.2.2
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hr : ContDiffOn ℝ 3 X.1 D := hX.1.1
  have hw : ContDiffOn ℝ 2 X.2.1 D := hX.1.2.1
  have hL : 1 ≤ L := hL1
  have hL0 : 0 ≤ L := by linarith
  have hl : 1 ≤ l := by have := (l_facts (Λ := Λ) hκ1).2.2.2.2.2.2; dsimp [l]; linarith
  have hl0 : 0 ≤ l := by linarith
  have hLle : 4*L ≤ l := by change 4*L ≤ 100*L^2; nlinarith
  have hLle' : L ≤ l := by linarith
  have hΛl : |Λ| ≤ l := (hb.2.2.2.2.2.2.1).trans (by dsimp [L,bigL2] at *; linarith)
  have hΛL : |Λ| ≤ L/4 := by have := hb.2.2.2.2.2.2.1; dsimp [L,bigL2]; linarith
  have hr0 : ∀ p ∈ D, |X.1 p| ≤ 1 := fun p hp =>
    (hb.1.2.2.2 p hp).1.trans (hb.1.2.2.2 p hp).2
  have hr1 : ∀ j : Bool, ∀ p ∈ D, |pd D j X.1 p| ≤ L := fun j p hp => (hrn p hp).2.1 j
  have hr2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j X.1) p| ≤ L :=
    fun i j p hp => (hrn p hp).2.2.1 i j
  have hr3 : ∀ i j k : Bool, ∀ p ∈ D, |pd D i (pd D j (pd D k X.1)) p| ≤ L :=
    fun i j k p hp => (hrn p hp).2.2.2 i j k
  have hw1 : ∀ j : Bool, ∀ p ∈ D, |pd D j X.2.1 p| ≤ L := fun j p hp => (hwn p hp).2.1 j
  have hw2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j X.2.1) p| ≤ L :=
    fun i j p hp => (hwn p hp).2.2 i j
  have hE : ∀ p ∈ D, Real.exp (X.2.1 p) ≤ 2 := fun p hp => (hb.2.2.2.2.1 p hp).le
  have hEfirst : ∀ j : Bool, ∀ p ∈ D, |pd D j (fun p => Real.exp (X.2.1 p)) p| ≤ 2*L := by
    intro j p hp
    have he := partial_exp (hu p hp) (hw.differentiableOn (by norm_num) p hp)
    have hj : pd D j (fun p => Real.exp (X.2.1 p)) p = Real.exp (X.2.1 p)*pd D j X.2.1 p := by
      cases j
      · exact he.2
      · exact he.1
    rw [hj,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hE p hp) (hw1 j p hp) (abs_nonneg _) (by norm_num)
  have nE : zNorm α D (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (hw.of_le (by norm_num)).exp
      (fun p hp => by rw [abs_of_pos (Real.exp_pos _)]; exact hE p hp)
      (fun p hp => ⟨hEfirst true p hp,hEfirst false p hp⟩)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 2+3*(2*L) ≤ 100*L^2
    nlinarith
  have nr : zNorm α D X.1 ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (hr.of_le (by norm_num)) hr0
      (fun p hp => ⟨hr1 true p hp,hr1 false p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nrt : zNorm α D (pd D false X.1) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1
      (GC3.pd_contDiffOn hu (hr.of_le (by norm_num)) false) (hr1 false)
      (fun p hp => ⟨hr2 true false p hp,hr2 false false p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nrtt : zNorm α D (pd D false (pd D false X.1)) ≤ ENNReal.ofReal l := by
    have hreg : ContDiffOn ℝ 1 (pd D false (pd D false X.1)) D :=
      GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu hr false) false
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 hreg (hr2 false false)
      (fun p hp => ⟨hr3 true false false p hp,hr3 false false false p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nwt : zNorm α D (pd D false X.2.1) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J hδ0 hδ1 hα hα1 (GC3.pd_contDiffOn hu hw false) (hw1 false)
      (fun p hp => ⟨hw2 true false p hp,hw2 false false p hp⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have nwtt : zNorm α D (pd D false (pd D false X.2.1)) ≤ ENNReal.ofReal (l+Z) := by
    have htop : zTop 2 α D X.2.1 ≤ ENNReal.ofReal Z := by
      rw [ENNReal.ofReal_toReal hZ]
      exact le_add_self.trans le_self_add
    have hs : zSemi α D (pd D false (pd D false X.2.1)) ≤ ENNReal.ofReal Z :=
      (zSemi_vv_le_zTop _).trans htop
    refine (add_le_add (supNorm_le_ofReal (hw2 false false)) hs).trans ?_
    rw [ENNReal.ofReal_add hl0 hZ0]
    exact add_le_add (ENNReal.ofReal_le_ofReal hLle') le_rfl
  refine ⟨radiusSource_second_zNorm_of_factors hu (hr.of_le (by norm_num)) hw hl hZ0 hΛl nE nr nrt nrtt nwt nwtt,
    radiusSource_second_abs hu (hr.of_le (by norm_num)) hw hL hΛL hE hr0 hr1 hr2 hw1 hw2⟩

/-- Graph node C3X-H2: the complete radius row,
with the source constants `72L₂³ + 90ℓ₂⁴(ℓ₂+3Z₂)`. -/
theorem c3xH2_radius {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hδ : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zTop 3 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).1 ≤
      ENNReal.ofReal (δ^(1-(α-1/2))*(72*bigL2 Λ κ^3 +
        90*smallL2 Λ κ^4*
          (smallL2 Λ κ+3*(zTwo α (deltaJ t₀ δ) X).toReal))) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ κ
  let l := smallL2 Λ κ
  let Z := (zTwo α D X).toReal
  let d := δ^(1-(α-1/2))
  have hδ1 := hδ.trans (min_le_left _ _)
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hH : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hX.1.2.1.exp).mul (hX.1.1.of_le (by norm_num))
  obtain ⟨hnorm,habs⟩ := c3xH2_radiusFactors hΛ hα hα1 hδ0 hF hκ1 hκ2 hδ hX hZ
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl0 : 0 ≤ l := (smallL2_pos _ _).le
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hSource (j : Bool) : zSemi α D (pd D j (radiusSource Λ X)) ≤
      ENNReal.ofReal (72*L^3*d) := by
    have hreg : ContDiffOn ℝ 1 (pd D j (radiusSource Λ X)) D := GC3.pd_contDiffOn hu hH j
    have hc := (c3xZ1_lipschitz t₀ δ α hδ0 hδ1 hα hα1 _ hreg).1
    have hsize := ctxL1_c1Semi_le (fun i p hp => habs i j p hp)
    refine hc.trans ((mul_le_mul' le_rfl hsize).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    dsimp [L,d]
    ring
  have hcore := radius_third_semi hδ0 hδ1 hα hα1 hH
    (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top) hSource
  change zTop 3 α D (fun p => p.1+sideD (radiusSource Λ X) p) ≤ _
  refine hcore.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hnorm)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  dsimp [L,d]
  ring

end CriticalCollapse.C3xH2_198
