module

public import CriticalCollapse.Proofs.Ode4.BN08ThirdMatching
public import CriticalCollapse.Proofs.Ode4.BN08PasteCut
public import CriticalCollapse.Proofs.Ode4.BN08Localize

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- The unfrozen local rectangular carrier for BN-08 (BRANCH-NEGATIVE L270-L275).
As in the source proof L277, coordinates are (y,x), with y along the null segment and
x transverse. The chart contains a compact piece in its tangential interior. Positivity
is required only on the interface. Pure initial normal jets suffice, since the source's
agreement of all one-sided derivatives includes these. -/
structure NullGluingData (Λ : ℝ) where
  a : ℝ
  b : ℝ
  l : ℝ
  u : ℝ
  x0 : ℝ
  τ : ℝ
  ab : a < b
  lx : l < x0
  xu : x0 < u
  initial_mem : τ ∈ Icc a b
  ΩL : ℝ × ℝ → ℝ
  ΩR : ℝ × ℝ → ℝ
  rL : ℝ × ℝ → ℝ
  rR : ℝ × ℝ → ℝ
  φL : ℝ × ℝ → ℝ
  φR : ℝ × ℝ → ℝ
  left_solution : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc l x0) ΩL rL φL
  right_solution : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc x0 u) ΩR rR φR
  lapse : ∀ y ∈ Icc a b, ΩL (y, x0) = ΩR (y, x0)
  radius : ∀ y ∈ Icc a b, rL (y, x0) = rR (y, x0)
  scalar : ∀ y ∈ Icc a b, φL (y, x0) = φR (y, x0)
  radius_pos : ∀ y ∈ Icc a b, 0 < rL (y, x0)
  initial_lapse : ∀ j ≤ 3, (partialV (Icc a b ×ˢ Icc l x0))^[j] ΩL (τ, x0) =
    (partialV (Icc a b ×ˢ Icc x0 u))^[j] ΩR (τ, x0)
  initial_scalar : ∀ j ≤ 3, (partialV (Icc a b ×ˢ Icc l x0))^[j] φL (τ, x0) =
    (partialV (Icc a b ×ˢ Icc x0 u))^[j] φR (τ, x0)
  initial_radius : ∀ j ≤ 4, (partialV (Icc a b ×ˢ Icc l x0))^[j] rL (τ, x0) =
    (partialV (Icc a b ×ˢ Icc x0 u))^[j] rR (τ, x0)

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L282): the glued fields are C3, with
C4 radius, on an open neighbourhood of the compact null piece in its adapted chart.
All transport, initial-jet conversion, matching and pasting steps are discharged; positivity
away from the interface is obtained by shrinking, not added as a hypothesis. -/
theorem bn08_characteristicGluing {Λ : ℝ} (G : NullGluingData Λ) :
    ∃ ε > 0,
      ContDiffOn ℝ 3 (Ode3.bn08Glue G.x0 G.ΩL G.ΩR)
        (Ioo G.a G.b ×ˢ Ioo (G.x0 - ε) (G.x0 + ε)) ∧
      ContDiffOn ℝ 3 (Ode3.bn08Glue G.x0 G.φL G.φR)
        (Ioo G.a G.b ×ˢ Ioo (G.x0 - ε) (G.x0 + ε)) ∧
      ContDiffOn ℝ 4 (Ode3.bn08Glue G.x0 G.rL G.rR)
        (Ioo G.a G.b ×ˢ Ioo (G.x0 - ε) (G.x0 + ε)) := by
  let I := Icc G.a G.b
  let DL := I ×ˢ Icc G.l G.x0
  let DR := I ×ˢ Icc G.x0 G.u
  obtain ⟨δL, hδL, hposL⟩ := bn08_positive_collar G.ab.le ⟨G.lx.le, le_rfl⟩
    G.left_solution.2.2.2.1.continuousOn G.radius_pos
  obtain ⟨δR, hδR, hposR⟩ := bn08_positive_collar G.ab.le ⟨le_rfl, G.xu.le⟩
    G.right_solution.2.2.2.1.continuousOn (fun y hy => by rw [← G.radius y hy]; exact G.radius_pos y hy)
  let ε := min (min ((G.x0 - G.l) / 2) ((G.u - G.x0) / 2)) (min (δL / 2) (δR / 2))
  have hxl := G.lx
  have hxu := G.xu
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεl : ε ≤ (G.x0 - G.l) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεu : ε ≤ (G.u - G.x0) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδL : ε < δL := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hεδR : ε < δR := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  let J := Ioc (G.x0 - ε) G.x0
  let K := Ico G.x0 (G.x0 + ε)
  let QL := I ×ˢ J
  let QR := I ×ˢ K
  have hmemJ : G.x0 ∈ J := ⟨by linarith, le_rfl⟩
  have hmemK : G.x0 ∈ K := ⟨le_rfl, by linarith⟩
  have hIn : I.Nontrivial := ⟨G.a, left_mem_Icc.mpr G.ab.le, G.b, right_mem_Icc.mpr G.ab.le, G.ab.ne⟩
  have hJn : J.Nontrivial := by
    refine ⟨G.x0 - ε / 2, ⟨?_, ?_⟩, G.x0, hmemJ, ?_⟩ <;> linarith
  have hKn : K.Nontrivial := by
    refine ⟨G.x0, hmemK, G.x0 + ε / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  have hQL : UniqueDiffOn ℝ QL := (bn08_rectangle_calculus ordConnected_Icc ordConnected_Ioc hIn hJn).1
  have hQR : UniqueDiffOn ℝ QR := (bn08_rectangle_calculus ordConnected_Icc ordConnected_Ico hIn hKn).1
  have hsubL : QL ⊆ DL := by
    rintro ⟨y, x⟩ ⟨hy, hx1, hx2⟩
    exact ⟨hy, by linarith, hx2⟩
  have hsubR : QR ⊆ DR := by
    rintro ⟨y, x⟩ ⟨hy, hx1, hx2⟩
    exact ⟨hy, hx1, by linarith⟩
  have hpositiveL : ∀ p ∈ QL, 0 < G.rL p := by
    intro p hp
    apply hposL p (hsubL hp)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp.2.2)]
    have hx := hp.2.1
    change G.x0 - ε < p.2 at hx
    linarith
  have hpositiveR : ∀ p ∈ QR, 0 < G.rR p := by
    intro p hp
    apply hposR p (hsubR hp)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
    have hx := hp.2.2
    change p.2 < G.x0 + ε at hx
    linarith
  let N : NullInterface Λ := {
    a := G.a, b := G.b, x0 := G.x0, J := J, K := K, ab := G.ab,
    ordJ := ordConnected_Ioc, ordK := ordConnected_Ico, nontrivJ := hJn, nontrivK := hKn,
    memJ := hmemJ, memK := hmemK,
    left := ⟨G.ΩL, G.rL, G.φL, Model2.isDoubleNullSolution_mono G.left_solution hsubL hQL, hpositiveL⟩,
    right := ⟨G.ΩR, G.rR, G.φR, Model2.isDoubleNullSolution_mono G.right_solution hsubR hQR, hpositiveR⟩,
    lapse := G.lapse, radius := G.radius, scalar := G.scalar }
  have hpL : (G.τ, G.x0) ∈ QL := ⟨G.initial_mem, hmemJ⟩
  have hpR : (G.τ, G.x0) ∈ QR := ⟨G.initial_mem, hmemK⟩
  have hinit : N.InitialJets G.τ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact (bn08_iterate_partialV_subset hsubL hQL G.left_solution.2.1 j
        (G.left_solution.2.2.1.of_le (by exact_mod_cast hj)) hpL).trans
        ((G.initial_lapse j hj).trans (bn08_iterate_partialV_subset hsubR hQR G.right_solution.2.1 j
          (G.right_solution.2.2.1.of_le (by exact_mod_cast hj)) hpR).symm)
    · intro j hj
      exact (bn08_iterate_partialV_subset hsubL hQL G.left_solution.2.1 j
        (G.left_solution.2.2.2.2.1.of_le (by exact_mod_cast hj)) hpL).trans
        ((G.initial_scalar j hj).trans (bn08_iterate_partialV_subset hsubR hQR G.right_solution.2.1 j
          (G.right_solution.2.2.2.2.1.of_le (by exact_mod_cast hj)) hpR).symm)
    · intro j hj
      exact (bn08_iterate_partialV_subset hsubL hQL G.left_solution.2.1 j
        (G.left_solution.2.2.2.1.of_le (by exact_mod_cast hj)) hpL).trans
        ((G.initial_radius j hj).trans (bn08_iterate_partialV_subset hsubR hQR G.right_solution.2.1 j
          (G.right_solution.2.2.2.1.of_le (by exact_mod_cast hj)) hpR).symm)
  have hnormal := bn08_normalJets N G.initial_mem hinit
  have hglueΩ : ContDiffOn ℝ 3 (Ode3.bn08Glue G.x0 G.ΩL G.ΩR)
      (I ×ˢ Ioo (G.x0 - ε) (G.x0 + ε)) := by
    apply bn08_piecewise_paste_cut ordConnected_Icc hIn (by linarith) (by linarith) 3
      N.left.solution.2.2.1 N.right.solution.2.2.1
    exact fun j hj y hy => (hnormal y hy).2.1 j hj
  have hglueφ : ContDiffOn ℝ 3 (Ode3.bn08Glue G.x0 G.φL G.φR)
      (I ×ˢ Ioo (G.x0 - ε) (G.x0 + ε)) := by
    apply bn08_piecewise_paste_cut ordConnected_Icc hIn (by linarith) (by linarith) 3
      N.left.solution.2.2.2.2.1 N.right.solution.2.2.2.2.1
    exact fun j hj y hy => (hnormal y hy).1 j hj
  have hgluer : ContDiffOn ℝ 4 (Ode3.bn08Glue G.x0 G.rL G.rR)
      (I ×ˢ Ioo (G.x0 - ε) (G.x0 + ε)) := by
    apply bn08_piecewise_paste_cut ordConnected_Icc hIn (by linarith) (by linarith) 4
      N.left.solution.2.2.2.1 N.right.solution.2.2.2.1
    exact fun j hj y hy => (hnormal y hy).2.2 j hj
  exact ⟨ε, hε, hglueΩ.mono (prod_mono Ioo_subset_Icc_self subset_rfl),
    hglueφ.mono (prod_mono Ioo_subset_Icc_self subset_rfl),
    hgluer.mono (prod_mono Ioo_subset_Icc_self subset_rfl)⟩

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L282), neighbourhood formulation:
any compact piece inside the adapted chart has an open neighbourhood on which the
piecewise fields are C3 and the radius is C4. The statement is valid for every subset
of the tangential chart interior, so compactness of the selected piece is unnecessary. -/
theorem bn08_near_piece {Λ : ℝ} (G : NullGluingData Λ) {K : Set ℝ}
    (hK : K ⊆ Ioo G.a G.b) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      (fun y : ℝ => (y, G.x0)) '' K ⊆ U ∧
      ContDiffOn ℝ 3 (Ode3.bn08Glue G.x0 G.ΩL G.ΩR) U ∧
      ContDiffOn ℝ 3 (Ode3.bn08Glue G.x0 G.φL G.φR) U ∧
      ContDiffOn ℝ 4 (Ode3.bn08Glue G.x0 G.rL G.rR) U := by
  rcases bn08_characteristicGluing G with ⟨ε, hε, hΩ, hφ, hr⟩
  refine ⟨Ioo G.a G.b ×ˢ Ioo (G.x0 - ε) (G.x0 + ε), isOpen_Ioo.prod isOpen_Ioo,
    ?_, hΩ, hφ, hr⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hK hy, by constructor <;> linarith⟩

end CriticalCollapse.Ode4
