module

public import CriticalCollapse.Proofs.SmallB151.LocexWFlat

@[expose] public section

namespace CriticalCollapse.Locex161

open Set MeasureTheory Loc4 Loc4b CriticalCollapse.LocexLean CriticalCollapse.SmallB151
open scoped ContDiff

lemma trapezoid_uniqueDiffOn {u v : ℝ} (huv : u < v) : UniqueDiffOn ℝ (energyTrapezoid u v) := by
  rw [locexE_trapezoid_eq_deltaJ]
  exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)

/-- Every point of the trapezoid is a limit of trapezoid points off the centre line. -/
lemma trapezoid_subset_closure_offCentre {u v : ℝ} (huv : u < v) :
    energyTrapezoid u v ⊆ closure {q | q ∈ energyTrapezoid u v ∧ 0 < q.1} := by
  intro q hq
  have h1 : q ∈ closure (interior (energyTrapezoid u v)) := by
    rw [locexE_trapezoid_eq_deltaJ] at hq ⊢
    exact subset_closure_interior_deltaJ u (sub_pos.mpr huv) hq
  refine closure_mono ?_ h1
  intro p hp
  refine ⟨interior_subset hp, ?_⟩
  by_contra hneg
  have hp0 : p.1 = 0 := le_antisymm (not_lt.mp hneg) (interior_subset hp).1
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have : (p.1 - ε/2, p.2) ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    rw [max_lt_iff]
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · exact hε
  have := (hb this).1
  simp only at this
  linarith

/-- Continuity of the within-domain second partials of a `C²` function. -/
lemma continuousOn_partial_second {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w D) :
    ContinuousOn (fun q => partialU D (partialU D w) q - partialV D (partialV D w) q) D := by
  have hU : ContDiffOn ℝ 1 (partialU D w) D := DoubleNull.contDiffOn_partialU (n := 1) (hw.of_le (by norm_num)) hD
  have hV : ContDiffOn ℝ 1 (partialV D w) D := DoubleNull.contDiffOn_partialV (n := 1) (hw.of_le (by norm_num)) hD
  have hUU : ContDiffOn ℝ 0 (partialU D (partialU D w)) D :=
    DoubleNull.contDiffOn_partialU (n := 0) (hU.of_le (by norm_num)) hD
  have hVV : ContDiffOn ℝ 0 (partialV D (partialV D w)) D :=
    DoubleNull.contDiffOn_partialV (n := 0) (hV.of_le (by norm_num)) hD
  exact hUU.continuousOn.sub hVV.continuousOn

/-- The temporal partial of a differentiable function vanishes on a centre trace
that is identically zero. -/
lemma partialV_centre_zero {u v : ℝ} (huv : u < v) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (energyTrapezoid u v))
    (h0 : ∀ t ∈ Icc u v, w (0, t) = 0) {t : ℝ} (ht : t ∈ Icc u v) :
    partialV (energyTrapezoid u v) w (0, t) = 0 := by
  have hm : ∀ t ∈ Icc u v, ((0 : ℝ), t) ∈ energyTrapezoid u v :=
    fun t ht => ⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩
  rw [← locexJet_trace_derivWithin (uniqueDiffOn_Icc huv) hm
    (hw.differentiableOn (by norm_num)) ht]
  have : derivWithin (fun s => w (0, s)) (Icc u v) t = derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc u v) t :=
    derivWithin_congr (fun s hs => h0 s hs) (h0 t ht)
  rw [this]; simp

/-- Graph node LOCEX-W (W-a): zero-data flat sideways
energy estimate. For `w ∈ C²(T)` and `H` continuous on `T` with `w_ρρ - w_tt = H` on `T∖Γ`
(the equation extends to `Γ ∩ T` by continuity), `w = w_ρ = 0` on `Γ`: for `0 ≤ s ≤ (v-u)/2`,
`E[w](s) ≤ e^s ∫_0^s ∫_{u+ρ}^{v-ρ} H²`. -/
theorem locexW_zeroDataEstimate {u v : ℝ} (huv : u < v) {w H : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (energyTrapezoid u v)) (hH : ContinuousOn H (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v, 0 < q.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q)
    (h0 : ∀ t ∈ Icc u v, w (0, t) = 0)
    (h1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) w (0, t) = 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v w s ≤ Real.exp s *
      ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), H (ρ, t) ^ 2 := by
  have hT := trapezoid_uniqueDiffOn huv
  have hwave' : ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q := by
    have := Set.EqOn.of_subset_closure
      (s := {q | q ∈ energyTrapezoid u v ∧ 0 < q.1}) (t := energyTrapezoid u v)
      (f := fun q => partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q) (g := H)
      (fun q hq => hwave q hq.1 hq.2) (continuousOn_partial_second hT hw) hH
      (fun q hq => hq.1) (trapezoid_subset_closure_offCentre huv)
    exact fun q hq => this hq
  have hE0 : realSliceEnergy u v w 0 = 0 := by
    unfold realSliceEnergy
    simp only [add_zero, sub_zero]
    have : ∀ t ∈ uIcc u v, energyDensity (energyTrapezoid u v) w (0, t) = 0 := by
      intro t ht
      rw [uIcc_of_le huv.le] at ht
      unfold energyDensity
      rw [h1 t ht, partialV_centre_zero huv (hw.of_le (by norm_num)) h0 ht]
      norm_num
    rw [intervalIntegral.integral_congr this]
    simp
  have := locexW_flatEstimate huv hw hH hwave' hs0 hs
  rw [hE0, zero_add] at this
  exact this

lemma partialU_fst {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p) :
    partialU D (fun q : ℝ × ℝ => q.1) p = 1 := by
  have h : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt h hD]; simp

lemma partialV_fst {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p) :
    partialV D (fun q : ℝ × ℝ => q.1) p = 0 := by
  have h : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt h hD]; simp

lemma partialU_const {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (c : ℝ) :
    partialU D (fun _ : ℝ × ℝ => c) p = 0 := by simp [partialU]

lemma partialV_const {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (c : ℝ) :
    partialV D (fun _ : ℝ × ℝ => c) p = 0 := by simp [partialV]

/-- Subtracting the coordinate `ρ` changes the first partial by `-1` and nothing else. -/
lemma partials_sub_rho {u v : ℝ} (huv : u < v) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (energyTrapezoid u v)) {q : ℝ × ℝ} (hq : q ∈ energyTrapezoid u v) :
    partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) (fun y => r y - y.1)) q =
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) r) q ∧
    partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) (fun y => r y - y.1)) q =
      partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) r) q := by
  have hT := trapezoid_uniqueDiffOn huv
  have hdr : ∀ y ∈ energyTrapezoid u v,
      DifferentiableWithinAt ℝ r (energyTrapezoid u v) y := fun y hy =>
    DoubleNull.differentiableWithinAt_of_contDiffOn hr (by norm_num) hy
  have hdf : ∀ y : ℝ × ℝ, DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => q.1) (energyTrapezoid u v) y :=
    fun y => differentiableWithinAt_fst
  have hU : EqOn (partialU (energyTrapezoid u v) (fun y => r y - y.1))
      (fun y => partialU (energyTrapezoid u v) r y - 1) (energyTrapezoid u v) := by
    intro y hy
    simp only
    rw [DoubleNull.partialU_sub (hT y hy) (hdr y hy) (hdf y), partialU_fst (hT y hy)]
  have hV : EqOn (partialV (energyTrapezoid u v) (fun y => r y - y.1))
      (fun y => partialV (energyTrapezoid u v) r y - 0) (energyTrapezoid u v) := by
    intro y hy
    simp only
    rw [DoubleNull.partialV_sub (hT y hy) (hdr y hy) (hdf y), partialV_fst (hT y hy)]
  constructor
  · rw [DoubleNull.partialU_congr hU hq,
      DoubleNull.partialU_sub (hT q hq) (DoubleNull.differentiableWithinAt_partialU hr hT hq)
        (differentiableWithinAt_const (1 : ℝ)), partialU_const]
    simp
  · rw [DoubleNull.partialV_congr hV hq,
      DoubleNull.partialV_sub (hT q hq) (DoubleNull.differentiableWithinAt_partialV hr hT hq)
        (differentiableWithinAt_const (0 : ℝ)), partialV_const]
    simp

/-- Graph node LOCEX-W (W-a application to `r - ρ`):
for `r ∈ C²(T)`, `W` continuous, `r_ρρ - r_tt = 2|Λ| W r` on `T∖Γ` (the equation `(ρ t 2)`
with `W = Ω²`) and `r = 0`, `r_ρ = 1` on `Γ ∩ T`, `E[r-ρ](s) ≤ e^s ∫_0^s ∫ (2|Λ| W r)²`. -/
theorem locexW_radiusEstimate {u v Λ : ℝ} (huv : u < v) {r W : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (energyTrapezoid u v)) (hW : ContinuousOn W (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v, 0 < q.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) r) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) r) q =
          2 * |Λ| * W q * r q)
    (h0 : ∀ t ∈ Icc u v, r (0, t) = 0)
    (h1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) r (0, t) = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v (fun y => r y - y.1) s ≤ Real.exp s *
      ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), (2 * |Λ| * W (ρ, t) * r (ρ, t)) ^ 2 := by
  have hT := trapezoid_uniqueDiffOn huv
  have hw : ContDiffOn ℝ 2 (fun y : ℝ × ℝ => r y - y.1) (energyTrapezoid u v) :=
    hr.sub contDiff_fst.contDiffOn
  have hdr : ∀ y ∈ energyTrapezoid u v,
      DifferentiableWithinAt ℝ r (energyTrapezoid u v) y := fun y hy =>
    DoubleNull.differentiableWithinAt_of_contDiffOn hr (by norm_num) hy
  refine locexW_zeroDataEstimate huv hw
    (H := fun q => 2 * |Λ| * W q * r q) ?_ ?_ ?_ ?_ hs0 hs
  · exact (continuousOn_const.mul hW).mul (hr.continuousOn)
  · intro q hq hq0
    obtain ⟨a, b⟩ := partials_sub_rho huv hr hq
    rw [a, b]; exact hwave q hq hq0
  · intro t ht; simp [h0 t ht]
  · intro t ht
    have hm : ((0 : ℝ), t) ∈ energyTrapezoid u v := ⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩
    rw [DoubleNull.partialU_sub (hT _ hm) (hdr _ hm) differentiableWithinAt_fst,
      partialU_fst (hT _ hm), h1 t ht]
    norm_num

/-- Graph node LOCEX-W (W-a application to `ω`):
for `ω ∈ C²(T)`, `φ ∈ C¹(T)`, `W` continuous and
`ω_ρρ - ω_tt = φ_t² - φ_ρ² + 2|Λ| W` on `T∖Γ` (the equation `(ρ t 3)`) with zero data
`ω = ω_ρ = 0` on `Γ`: `E[ω](s) ≤ e^s ∫_0^s ∫ (φ_t² - φ_ρ² + 2|Λ|W)²`. -/
theorem locexW_lapseEstimate {u v Λ : ℝ} (huv : u < v) {om φ W : ℝ × ℝ → ℝ}
    (hom : ContDiffOn ℝ 2 om (energyTrapezoid u v)) (hφ : ContDiffOn ℝ 1 φ (energyTrapezoid u v))
    (hW : ContinuousOn W (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v, 0 < q.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) om) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) om) q =
          partialV (energyTrapezoid u v) φ q ^ 2 - partialU (energyTrapezoid u v) φ q ^ 2 +
            2 * |Λ| * W q)
    (h0 : ∀ t ∈ Icc u v, om (0, t) = 0)
    (h1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) om (0, t) = 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v om s ≤ Real.exp s *
      ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
        (partialV (energyTrapezoid u v) φ (ρ, t) ^ 2 - partialU (energyTrapezoid u v) φ (ρ, t) ^ 2 +
          2 * |Λ| * W (ρ, t)) ^ 2 := by
  have hT := trapezoid_uniqueDiffOn huv
  have hu : ContinuousOn (partialU (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (DoubleNull.contDiffOn_partialU (n := 0) (hφ.of_le (by norm_num)) hT).continuousOn
  have hv : ContinuousOn (partialV (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (DoubleNull.contDiffOn_partialV (n := 0) (hφ.of_le (by norm_num)) hT).continuousOn
  exact locexW_zeroDataEstimate huv hom
    (H := fun q => partialV (energyTrapezoid u v) φ q ^ 2 - partialU (energyTrapezoid u v) φ q ^ 2 +
      2 * |Λ| * W q)
    (((hv.pow 2).sub (hu.pow 2)).add (continuousOn_const.mul hW)) hwave h0 h1 hs0 hs

/-- Iterated within-domain temporal partial lowers the regularity by the number of steps. -/
lemma contDiffOn_iterate_partialV {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) :
    ∀ (j n : ℕ) {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ((n + j : ℕ) : WithTop ℕ∞) g D →
      ContDiffOn ℝ (n : WithTop ℕ∞) ((partialV D)^[j] g) D := by
  intro j
  induction j with
  | zero => intro n g hg; simpa using hg
  | succ j ih =>
    intro n g hg
    have h1 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ((partialV D)^[j] g) D :=
      ih (n + 1) (by have : n + 1 + j = n + (j + 1) := by omega
                     rw [this]; exact hg)
    rw [Function.iterate_succ_apply']
    exact DoubleNull.contDiffOn_partialV (n := (n : ℕ∞)) (by exact_mod_cast h1) hD

/-- One temporal commutation step of the flat wave equation,:
if `w ∈ C³(T)` and `w_ρρ - w_tt = H` on `T`, then `w_t ∈ C²(T)` solves the same
equation with source `H_t`. -/
theorem flat_commute_step {u v : ℝ} (huv : u < v) {w H : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 3 w (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q) :
    ContDiffOn ℝ 2 (partialV (energyTrapezoid u v) w) (energyTrapezoid u v) ∧
    ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) (partialV (energyTrapezoid u v) w)) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w)) q =
          partialV (energyTrapezoid u v) H q := by
  have hT := trapezoid_uniqueDiffOn huv
  set D := energyTrapezoid u v with hD
  have hcl : D ⊆ closure (interior D) := by
    rw [hD, locexE_trapezoid_eq_deltaJ]; exact subset_closure_interior_deltaJ u (sub_pos.mpr huv)
  have hw2 : ContDiffOn ℝ 2 w D := hw.of_le (by norm_num)
  have hwU : ContDiffOn ℝ 2 (partialU D w) D :=
    DoubleNull.contDiffOn_partialU (n := 2) (hw.of_le (by norm_num)) hT
  have hwV : ContDiffOn ℝ 2 (partialV D w) D :=
    DoubleNull.contDiffOn_partialV (n := 2) (hw.of_le (by norm_num)) hT
  refine ⟨hwV, ?_⟩
  intro q hq
  -- commuting the mixed partials
  have c1 : EqOn (partialV D (partialU D w)) (partialU D (partialV D w)) D := fun y hy =>
    (DoubleNull.partialU_partialV_comm hw2 hT hy (hcl hy)).symm
  have c2 : partialU D (partialV D (partialU D w)) q = partialV D (partialU D (partialU D w)) q :=
    DoubleNull.partialU_partialV_comm hwU hT hq (hcl hq)
  have c3 : partialU D (partialV D (partialU D w)) q = partialU D (partialU D (partialV D w)) q :=
    DoubleNull.partialU_congr c1 hq
  have hUU : ContDiffOn ℝ 1 (partialU D (partialU D w)) D :=
    DoubleNull.contDiffOn_partialU (n := 1) (hwU.of_le (by norm_num)) hT
  have hVV : ContDiffOn ℝ 1 (partialV D (partialV D w)) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hwV.of_le (by norm_num)) hT
  have hq' := DoubleNull.partialV_congr (f := fun y => partialU D (partialU D w) y - partialV D (partialV D w) y)
    (g := H) hwave hq
  rw [DoubleNull.partialV_sub (hT q hq) (hUU.differentiableOn (by norm_num) q hq)
    (hVV.differentiableOn (by norm_num) q hq)] at hq'
  rw [← hq']
  have : partialU D (partialU D (partialV D w)) q = partialV D (partialU D (partialU D w)) q := by
    rw [← c3, c2]
  rw [this]

/-- `partialV` iterates only see values on the domain. -/
lemma iterate_partialV_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    ∀ k : ℕ, EqOn ((partialV D)^[k] f) ((partialV D)^[k] g) D := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact DoubleNull.partialV_congr ih hy

/-- Graph node LOCEX-W (W-a, commuted): the flat wave equation
commutes with any number `k` of temporal partials: `w ∈ C^{k+2}(T)`,
`w_ρρ - w_tt = H` on `T` gives `(∂_t^k w)_ρρ - (∂_t^k w)_tt = ∂_t^k H` on `T`. -/
theorem flat_commute_iter {u v : ℝ} (huv : u < v) :
    ∀ (k : ℕ) {w H : ℝ × ℝ → ℝ}, ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) w (energyTrapezoid u v) →
    (∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q) →
    ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] w)) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] w)) q =
          (partialV (energyTrapezoid u v))^[k] H q := by
  have hT := trapezoid_uniqueDiffOn huv
  intro k
  induction k with
  | zero => intro w H _ hwave; simpa using hwave
  | succ k ih =>
    intro w H hw hwave
    have h3 : ContDiffOn ℝ 3 w (energyTrapezoid u v) := hw.of_le (by
      have : (3 : WithTop ℕ∞) ≤ ((k + 1 + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 3 ≤ k + 1 + 2)
      exact this)
    obtain ⟨hv2, hstep⟩ := flat_commute_step huv h3 hwave
    have hv' : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (partialV (energyTrapezoid u v) w) (energyTrapezoid u v) :=
      DoubleNull.contDiffOn_partialV (n := ((k + 2 : ℕ) : ℕ∞)) (by exact_mod_cast hw) hT
    have := ih hv' hstep
    simpa only [Function.iterate_succ_apply] using this

/-- Zero traces of temporal iterates: if `g ∈ C^{1+j}(T)` vanishes on `Γ ∩ T`, so does `∂_t^j g`. -/
lemma iterate_partialV_centre_zero {u v : ℝ} (huv : u < v) :
    ∀ (j : ℕ) {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ((1 + j : ℕ) : WithTop ℕ∞) g (energyTrapezoid u v) →
      (∀ t ∈ Icc u v, g (0, t) = 0) →
      ∀ t ∈ Icc u v, (partialV (energyTrapezoid u v))^[j] g (0, t) = 0 := by
  have hT := trapezoid_uniqueDiffOn huv
  intro j
  induction j with
  | zero => intro g _ h0 t ht; simpa using h0 t ht
  | succ j ih =>
    intro g hg h0 t ht
    have hj : ∀ t ∈ Icc u v, (partialV (energyTrapezoid u v))^[j] g (0, t) = 0 :=
      ih (by exact hg.of_le (by exact_mod_cast (by omega : 1 + j ≤ 1 + (j + 1)))) h0
    have h1 : ContDiffOn ℝ 1 ((partialV (energyTrapezoid u v))^[j] g) (energyTrapezoid u v) := by
      have := contDiffOn_iterate_partialV hT j 1 (g := g) (by
        have e : (1 + j : ℕ) ≤ 1 + (j + 1) := by omega
        exact hg.of_le (by exact_mod_cast e))
      simpa using this
    rw [Function.iterate_succ_apply']
    exact partialV_centre_zero huv h1 hj ht

/-- The radial and temporal partials commute through `k` temporal derivatives. -/
lemma partialU_iterate_partialV {u v : ℝ} (huv : u < v) :
    ∀ (k : ℕ) {w : ℝ × ℝ → ℝ}, ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) w (energyTrapezoid u v) →
      EqOn (partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] w))
        ((partialV (energyTrapezoid u v))^[k] (partialU (energyTrapezoid u v) w))
        (energyTrapezoid u v) := by
  have hT := trapezoid_uniqueDiffOn huv
  have hcl : energyTrapezoid u v ⊆ closure (interior (energyTrapezoid u v)) := by
    rw [locexE_trapezoid_eq_deltaJ]; exact subset_closure_interior_deltaJ u (sub_pos.mpr huv)
  intro k
  induction k with
  | zero => intro w _ y _; rfl
  | succ k ih =>
    intro w hw
    have hw2 : ContDiffOn ℝ 2 w (energyTrapezoid u v) := hw.of_le (by
      have : (2 : WithTop ℕ∞) ≤ ((k + 1 + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 2)
      exact this)
    have hv' : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (partialV (energyTrapezoid u v) w) (energyTrapezoid u v) :=
      DoubleNull.contDiffOn_partialV (n := ((k + 2 : ℕ) : ℕ∞)) (by exact_mod_cast hw) hT
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 := ih hv' hy
    have e2 : EqOn (partialU (energyTrapezoid u v) (partialV (energyTrapezoid u v) w))
        (partialV (energyTrapezoid u v) (partialU (energyTrapezoid u v) w)) (energyTrapezoid u v) :=
      fun z hz => DoubleNull.partialU_partialV_comm hw2 hT hz (hcl hz)
    rw [e1]
    exact iterate_partialV_congr e2 k hy

/-- Graph node LOCEX-W (W-a, commuted zero-data estimate):
for `w ∈ C^{k+2}(T)`, `H ∈ C^k(T)`, `w_ρρ - w_tt = H` on `T∖Γ` and `w = w_ρ = 0` on `Γ`,
the `k`-fold temporal derivative satisfies, for `0 ≤ s ≤ (v-u)/2`,
`E[∂_t^k w](s) ≤ e^s ∫_0^s ∫_{u+ρ}^{v-ρ} (∂_t^k H)²`. -/
theorem locexW_commutedZeroDataEstimate {u v : ℝ} (huv : u < v) (k : ℕ) {w H : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) w (energyTrapezoid u v))
    (hH : ContDiffOn ℝ (k : WithTop ℕ∞) H (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v, 0 < q.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q)
    (h0 : ∀ t ∈ Icc u v, w (0, t) = 0)
    (h1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) w (0, t) = 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v ((partialV (energyTrapezoid u v))^[k] w) s ≤ Real.exp s *
      ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
        ((partialV (energyTrapezoid u v))^[k] H (ρ, t)) ^ 2 := by
  have hT := trapezoid_uniqueDiffOn huv
  have hw2 : ContDiffOn ℝ 2 w (energyTrapezoid u v) := hw.of_le (by
    have : (2 : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    exact this)
  have hHc : ContinuousOn H (energyTrapezoid u v) :=
    hH.continuousOn
  have hwave' : ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q := by
    have := Set.EqOn.of_subset_closure
      (s := {q | q ∈ energyTrapezoid u v ∧ 0 < q.1}) (t := energyTrapezoid u v)
      (f := fun q => partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q) (g := H)
      (fun q hq => hwave q hq.1 hq.2) (continuousOn_partial_second hT hw2) hHc
      (fun q hq => hq.1) (trapezoid_subset_closure_offCentre huv)
    exact fun q hq => this hq
  have hwk : ContDiffOn ℝ 2 ((partialV (energyTrapezoid u v))^[k] w) (energyTrapezoid u v) := by
    have := contDiffOn_iterate_partialV hT k 2 (g := w) (by
      have e : 2 + k = k + 2 := by omega
      rw [e]; exact hw)
    simpa using this
  have hHk : ContinuousOn ((partialV (energyTrapezoid u v))^[k] H) (energyTrapezoid u v) := by
    have := contDiffOn_iterate_partialV hT k 0 (g := H) (by
      have e : 0 + k = k := by omega
      rw [e]; exact hH)
    exact this.continuousOn
  have hck := flat_commute_iter huv k hw hwave'
  have hw1 : ContDiffOn ℝ ((1 + k : ℕ) : WithTop ℕ∞) w (energyTrapezoid u v) := hw.of_le (by
    exact_mod_cast (by omega : 1 + k ≤ k + 2))
  have hU1 : ContDiffOn ℝ ((1 + k : ℕ) : WithTop ℕ∞) (partialU (energyTrapezoid u v) w) (energyTrapezoid u v) :=
    DoubleNull.contDiffOn_partialU (n := ((1 + k : ℕ) : ℕ∞)) (by exact_mod_cast hw.of_le (by
      exact_mod_cast (by omega : 1 + k + 1 ≤ k + 2))) hT
  exact locexW_zeroDataEstimate huv hwk hHk (fun q hq _ => hck q hq)
    (iterate_partialV_centre_zero huv k hw1 h0)
    (fun t ht => by
      have hm : ((0 : ℝ), t) ∈ energyTrapezoid u v :=
        ⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩
      rw [partialU_iterate_partialV huv k hw hm]
      exact iterate_partialV_centre_zero huv k hU1 h1 t ht) hs0 hs

end CriticalCollapse.Locex161
