module

public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces
public import CriticalCollapse.Proofs.BnChainC.CanonicalLateRadius
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon
public import CriticalCollapse.Proofs.GtCore148.HigherMixed
public import CriticalCollapse.Proofs.Model2.Restrict
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Elem Geom NCData BnChainA BnChainB

/-- BNCD-THM (BNCD-CLOSE §1.3 and §3.4). The four early pieces cover
the polygon truncated at the first-strip endpoint, including its top edge. -/
theorem bncdThm_early_piece_cover {n : ℕ} {Λ a vStar ε X : ℝ} :
    let H := bnc01CommonCoordinate n vStar
    let s := H (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
    s ≤ X →
    kM a (uEps ε) s ⊆ ⋃ i : Fin 6, ⋃ (_ : i.val < 4),
      bncdClosedPiece n Λ a vStar ε X i := by
  intro H s hs p hp
  have hpD : p ∈ kM a (uEps ε) X :=
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hs⟩
  rcases le_total p.2 (H (coordV n (vCurveEps (b0c n) Λ ε p.1))) with hCurve | hCurve <;>
    rcases le_total p.2 (H (coordV n (uEps ε))) with hSeam | hSeam
  · exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,hpD,hCurve,hSeam⟩⟩
  · exact mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨by decide,hpD,hCurve,hSeam⟩⟩
  · exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨by decide,hpD,hCurve,hp.2.2.2,hSeam⟩⟩
  · exact mem_iUnion.mpr ⟨3,mem_iUnion.mpr ⟨by decide,hpD,hCurve,hp.2.2.2,hSeam⟩⟩

/-- BNCD-THM (BNCD-CLOSE §1.3 and §3.4). The truncated polygon is
exactly the union of the two Region I pieces and the two first-strip pieces.
The two Region I pieces stop no later than the closed first-strip endpoint
because the separating curve is increasing on the negative time interval. -/
theorem bncdThm_early_piece_union {n : ℕ} (hn : 4 ≤ n)
    {Λ a vStar ε X : ℝ} (hΛ : Λ < 0) (hvStar : vStar < 0) (hε : ε ∈ Ioo 0 1) :
    let H := bnc01CommonCoordinate n vStar
    let s := H (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
    s ≤ X →
    (⋃ i : Fin 6, ⋃ (_ : i.val < 4), bncdClosedPiece n Λ a vStar ε X i) =
      kM a (uEps ε) s := by
  intro H s hs
  refine Subset.antisymm ?_ (bncdThm_early_piece_cover hs)
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨hi,hp⟩ := mem_iUnion.mp hi
  have hpD : p ∈ kM a (uEps ε) X := hp.1
  have hn1 : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn1 hvStar).2.1
  have hc := uEps_neg hε.1
  have hu := hpD.2.1.trans_lt hc
  have hcoef : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hε.2.ne') (b0Par_c_pos n hn).ne'
  have hAbs : |uEps ε| ≤ |p.1| := by
    rw [abs_of_neg hc,abs_of_neg hu]
    exact neg_le_neg hpD.2.1
  have hPower : 0 ≤ 1 + alphaEps (b0c n) ε / (cEps (b0c n) ε)^2 := by
    unfold alphaEps
    positivity
  have hK : - Real.rpow 4 (zEps (b0c n) ε) *
      Real.rpow |Λ| (1 / (cEps (b0c n) ε)^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (abs_nonneg Λ) _)
  have hv : vCurveEps (b0c n) Λ ε p.1 ≤ vCurveEps (b0c n) Λ ε (uEps ε) :=
    mul_le_mul_of_nonpos_left (Real.rpow_le_rpow (abs_nonneg _) hAbs hPower) hK
  have hvp := vCurveEps_neg _ _ _ _ hΛ hcoef hu
  have hvc := vCurveEps_neg _ _ _ _ hΛ hcoef hc
  have hcoord : coordV n (vCurveEps (b0c n) Λ ε p.1) ≤
      coordV n (vCurveEps (b0c n) Λ ε (uEps ε)) :=
    (SmallB151.coordV_le_iff hn1 hvp.le (SmallB151.coordV_neg hvc)).mpr (by
      rw [SmallB151.negPow_coordV hn1 hvc.le]
      exact hv)
  have hCurve : H (coordV n (vCurveEps (b0c n) Λ ε p.1)) ≤ s := hMono.monotone hcoord
  refine ⟨hpD.1,hpD.2.1,hpD.2.2.1,?_⟩
  fin_cases i
  · exact hp.2.1.trans hCurve
  · exact hp.2.1.trans hCurve
  · exact hp.2.2.1
  · exact hp.2.2.1
  · norm_num at hi
  · norm_num at hi

private theorem closure_early_interiors {T : Set (ℝ × ℝ)}
    {P : Fin 6 → Set (ℝ × ℝ)} (hClosed : ∀ i, IsClosed (P i))
    (hCover : T ⊆ ⋃ i : Fin 6, ⋃ (_ : i.val < 4), P i)
    (hT : T ⊆ closure (interior T)) :
    T ⊆ closure (⋃ i : Fin 6, ⋃ (_ : i.val < 4), interior (P i)) := by
  let G := ⋂ i, (frontier (P i))ᶜ
  have hG : Dense G := by
    refine dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) ?_
    intro i p
    rw [closure_compl, interior_frontier (hClosed i)]
    simp
  have hSub : interior T ∩ G ⊆ ⋃ i : Fin 6, ⋃ (_ : i.val < 4), interior (P i) := by
    rintro p ⟨hp,hpG⟩
    obtain ⟨i,hpi⟩ := mem_iUnion.mp (hCover (interior_subset hp))
    obtain ⟨hi,hpi⟩ := mem_iUnion.mp hpi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,
      self_sdiff_frontier (P i) ▸ ⟨hpi,mem_iInter.mp hpG i⟩⟩⟩
  exact hT.trans (closure_minimal
    ((hG.open_subset_closure_inter isOpen_interior).trans (closure_mono hSub)) isClosed_closure)

private theorem early_partialV_on_interior {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ interior Q) :
    partialV D f p = partialV Q f p := by
  have hToD := GtCore148.gt22_iterates_open_restrict (D := D) (U := interior Q)
    isOpen_interior (f := f) (g := f) (fun _ _ => rfl) 0 1
  have hToQ := GtCore148.gt22_iterates_open_restrict (D := Q) (U := interior Q)
    isOpen_interior (f := f) (g := f) (fun _ _ => rfl) 0 1
  rw [inter_eq_right.mpr (interior_subset.trans hQD)] at hToD
  rw [inter_eq_right.mpr interior_subset] at hToQ
  simpa only [Function.iterate_zero, Function.iterate_one, id_eq] using
    (hToD hp).symm.trans (hToQ hp)

/-- BNCD-THM (BNCD-CLOSE §3.3–3.4). The unconditional early
BNCD-Z clause transfers to the closed centre-starting polygon that
ends at the first-strip interface. In particular its bounds hold
through the seams in the ambient chart. -/
theorem bncdThm_early_zeroth_and_ingoing_rows_of_bncdZ
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar εa εb : ℝ}
    {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {H5 H6 : Prop}
    (hΛ : Λ < 0) (hvStar : vStar < 0) (hJ : Icc εa εb ⊆ Ioo 0 1)
    (ha : ∀ ε ∈ Icc εa εb, a < uEps ε) :
    let s := fun ε => bnc01CommonCoordinate n vStar
      (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
    let D := fun ε => kM a (uEps ε) (X ε)
    let T := fun ε => kM a (uEps ε) (s ε)
    let P := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    (∀ ε ∈ Icc εa εb, uEps ε < s ε ∧ s ε ≤ X ε) →
    (∀ ε ∈ Icc εa εb, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    ( (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb, ∀ p ∈ P i ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (P i ε) (r ε) p| + |partialV (P i ε) (φ ε) p| +
            |partialV (P i ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
      (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
            |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)) →
    ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ T ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
        |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M := by
  intro s D T P hWidths hSol hBncdZ
  obtain ⟨M,hM,hEarly⟩ := hBncdZ.1
  refine ⟨M,hM,?_⟩
  intro ε hε p hp
  obtain ⟨hLow,hHigh⟩ := hWidths ε hε
  let E := ⋃ i : Fin 6, ⋃ (_ : i.val < 4), interior (P i ε)
  have hCover := bncdThm_early_piece_cover (n := n) (Λ := Λ) (a := a)
    (vStar := vStar) hHigh
  have hClosed := (bncdThm_canonical_pieces (a := a) (X := X ε)
    hn hΛ hvStar (hJ hε)).1
  have hpCl : p ∈ closure E :=
    closure_early_interiors hClosed hCover
      (Cext206.bn17_mem_closure_interior (ha ε hε) hLow) hp
  have hpD : p ∈ D ε := ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hHigh⟩
  have hED : E ⊆ D ε := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    obtain ⟨_,hqi⟩ := mem_iUnion.mp hi
    exact (interior_subset hqi).1
  let jet := fun q => |partialV (D ε) (r ε) q| + |partialV (D ε) (φ ε) q| +
    |partialV (D ε) (fun z => Real.log (Ω ε z)) q| + |φ ε q|
  have hs := hSol ε hε
  have hDiffV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (D ε)) :
      ContinuousOn (partialV (D ε) f) (D ε) := by
    exact (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hf) hs.2.1).continuousOn
  have hLog : ContDiffOn ℝ 1 (fun q => Real.log (Ω ε q)) (D ε) :=
    (hs.2.2.1.of_le (by norm_num)).log
      (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hJet : ContinuousOn jet (D ε) :=
    (((hDiffV (hs.2.2.2.1.of_le (by norm_num))).abs.add
      (hDiffV (hs.2.2.2.2.1.of_le (by norm_num))).abs).add
      (hDiffV hLog).abs).add hs.2.2.2.2.1.continuousOn.abs
  have hearly : ∀ q ∈ E,
      M⁻¹ ≤ Ω ε q ∧ Ω ε q ≤ M ∧ 0 ≤ r ε q ∧ r ε q ≤ M ∧ jet q ≤ M := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    obtain ⟨hi,hqi⟩ := mem_iUnion.mp hi
    have hsub : P i ε ⊆ D ε := fun _ h => h.1
    dsimp only [jet]
    rw [early_partialV_on_interior hsub _ hqi,early_partialV_on_interior hsub _ hqi,
      early_partialV_on_interior hsub _ hqi]
    exact hEarly i hi ε hε q (interior_subset hqi)
  have extend {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (D ε)) (hg : ContinuousOn g (D ε))
      (h : ∀ q ∈ E, f q ≤ g q) : f p ≤ g p :=
    ContinuousWithinAt.closure_le hpCl ((hf p hpD).mono hED) ((hg p hpD).mono hED) h
  have hΩ := hs.2.2.1.continuousOn
  have hr := hs.2.2.2.1.continuousOn
  exact ⟨extend continuousOn_const hΩ (fun q hq => (hearly q hq).1),
    extend hΩ continuousOn_const (fun q hq => (hearly q hq).2.1),
    extend continuousOn_const hr (fun q hq => (hearly q hq).2.2.1),
    extend hr continuousOn_const (fun q hq => (hearly q hq).2.2.2.1),
    extend hJet continuousOn_const (fun q hq => (hearly q hq).2.2.2.2)⟩

/-- BNCD-THM (BNCD-CLOSE §3.4). Integrate the first outgoing
derivatives from the centre on a truncated polygon. The zeroth and
first ingoing bounds are used only on that polygon, up to its closed edge. -/
theorem bncdThm_first_rows_on_truncated_polygon
    {Λ a m M L : ℝ} {J : Set ℝ} {s X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} (hm : 0 < m) (hM : 0 < M) (hL : 0 ≤ L)
    (ha : ∀ ε ∈ J, a < uEps ε)
    (hWidths : ∀ ε ∈ J, uEps ε < s ε ∧ s ε ≤ X ε ∧ s ε-a ≤ L) :
    let D := fun ε => kM a (uEps ε) (X ε)
    let T := fun ε => kM a (uEps ε) (s ε)
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ J, ∀ t : ℝ, (t,t) ∈ D ε →
      r ε (t,t) = 0 ∧ Ω ε (t,t) = 1 ∧
      hawkingMass Λ (D ε) (Ω ε) (r ε) (t,t) = 0) →
    (∀ ε ∈ J, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
      ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p) →
    (∀ ε ∈ J, ∀ p ∈ T ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
        |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) →
    ∃ C > 0, ∀ ε ∈ J, ∀ p ∈ T ε,
      |partialU (D ε) (r ε) p| + |partialU (D ε) (φ ε) p| +
        |partialU (D ε) (fun q => Real.log (Ω ε q)) p| ≤ C := by
  intro D T hSol hCentre hRad hZ
  obtain ⟨C,hC,hRows⟩ := bncdU1_of_bounds Λ m M L hm hM hL
  refine ⟨C,hC,?_⟩
  intro ε hε p hp
  obtain ⟨hLo,hHi,hLen⟩ := hWidths ε hε
  have hD := hSol ε hε
  have hTD : T ε ⊆ D ε :=
    fun _ hq => ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hHi⟩
  have hT : UniqueDiffOn ℝ (T ε) :=
    Cext206.bn17_uniqueDiff (ha ε hε) hLo
  have hSolT := Model2.isDoubleNullSolution_mono hD hTD hT
  have du {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (D ε)) :
      EqOn (partialU (T ε) f) (partialU (D ε) f) (T ε) :=
    fun q hq => Model2.partialU_subset hTD hT hq
      (hf.differentiableOn (by norm_num) q (hTD hq))
  have dv {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (D ε)) :
      EqOn (partialV (T ε) f) (partialV (D ε) f) (T ε) :=
    fun q hq => Model2.partialV_subset hTD hT hq
      (hf.differentiableOn (by norm_num) q (hTD hq))
  have hr1 : ContDiffOn ℝ 1 (r ε) (D ε) := hD.2.2.2.1.of_le (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 (φ ε) (D ε) := hD.2.2.2.2.1.of_le (by norm_num)
  have hLog1 : ContDiffOn ℝ 1 (fun q => Real.log (Ω ε q)) (D ε) :=
    (hD.2.2.1.of_le (by norm_num)).log (fun q hq => (hD.2.2.2.2.2.1 q hq).ne')
  have hGeo := bncdU1_polygon_geometry (ha ε hε) hLo
  have hRC := bncdU1_polygon_centre (ha ε hε) hLo hSolT
    (fun t ht => (hCentre ε hε t (hTD ht)).1)
    (by
      intro t ht
      change hawkingMass Λ (T ε) (Ω ε) (r ε) (t,t) = 0
      unfold hawkingMass
      rw [du hr1 ht,dv hr1 ht]
      exact (hCentre ε hε t (hTD ht)).2.2)
    (fun q hq => (hZ ε hε q hq).2.2.1)
  have hEstimate := hRows (s ε) (T ε) (Ω ε) (r ε) (φ ε) hSolT hGeo.1 hRC
    (fun t ht => (hCentre ε hε t (hTD ht)).2.1)
    (fun q hq => by
      obtain ⟨h1,h2,h3,h4⟩ := hGeo.2.2 q hq
      exact ⟨h1,h2,h3.trans hLen,h4⟩)
    (fun q hq => by
      rw [dv hr1 hq]
      exact hRad ε hε q (hTD hq))
    (fun q hq => by
      rw [dv hr1 hq,dv hφ1 hq,dv hLog1 hq]
      exact hZ ε hε q hq) p hp
  simpa only [du hr1 hp,du hφ1 hp,du hLog1 hp] using hEstimate

open B0 B0x287 Bnc181 B03265 Gcc258 DoubleNull

private theorem combine_first_rows {Λ U M : ℝ} {J : Set ℝ}
    {D E : ℝ → Set (ℝ × ℝ)} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hU : 0 < U) (hM : 0 < M) (hED : ∀ ε ∈ J, E ε ⊆ D ε)
    (hSol : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hZ : ∀ ε ∈ J, ∀ p ∈ E ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
        |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)
    (hFirstU : ∀ ε ∈ J, ∀ p ∈ E ε,
      |partialU (D ε) (r ε) p| + |partialU (D ε) (φ ε) p| +
        |partialU (D ε) (fun q => Real.log (Ω ε q)) p| ≤ U) :
    ∃ C > 0, ∀ ε ∈ J, ∀ p ∈ E ε,
      C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        |partialU (D ε) f p| + |partialV (D ε) f p| ≤ C := by
  let C := max (U+M) (M*(U+M))
  have hUM : U+M ≤ C := le_max_left _ _
  have hC : 0 < C := (add_pos hU hM).trans_le hUM
  have hMC : M ≤ C := (le_add_of_nonneg_left hU.le).trans hUM
  refine ⟨C,hC,?_⟩
  intro ε hε p hp
  obtain ⟨hΩlo,hΩhi,hr0,hrhi,hv⟩ := hZ ε hε p hp
  have hu := hFirstU ε hε p hp
  change |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
    |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M at hv
  have hpD : p ∈ D ε := hED ε hε hp
  have hφ : |φ ε p| ≤ M := by
    linarith [abs_nonneg (partialV (D ε) (r ε) p),abs_nonneg (partialV (D ε) (φ ε) p),
      abs_nonneg (partialV (D ε) (fun q => Real.log (Ω ε q)) p)]
  refine ⟨((inv_le_inv₀ hC hM).mpr hMC).trans hΩlo,hΩhi.trans hMC,hr0,hrhi.trans hMC,
    hφ.trans hMC,?_⟩
  have hv' : |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
      |partialV (D ε) (fun q => Real.log (Ω ε q)) p| ≤ M := by
    linarith [abs_nonneg (φ ε p)]
  let w := fun q => Real.log (Ω ε q)
  change |partialU (D ε) (r ε) p| + |partialU (D ε) (φ ε) p| +
    |partialU (D ε) w p| ≤ U at hu
  change |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
    |partialV (D ε) w p| ≤ M at hv'
  have hr : |partialU (D ε) (r ε) p| + |partialV (D ε) (r ε) p| ≤ U+M := by
    linarith [abs_nonneg (partialU (D ε) (φ ε) p),abs_nonneg (partialU (D ε) w p),
      abs_nonneg (partialV (D ε) (φ ε) p),abs_nonneg (partialV (D ε) w p)]
  have hph : |partialU (D ε) (φ ε) p| + |partialV (D ε) (φ ε) p| ≤ U+M := by
    linarith [abs_nonneg (partialU (D ε) (r ε) p),abs_nonneg (partialU (D ε) w p),
      abs_nonneg (partialV (D ε) (r ε) p),abs_nonneg (partialV (D ε) w p)]
  have hw : |partialU (D ε) w p| + |partialV (D ε) w p| ≤ U+M := by
    linarith [abs_nonneg (partialU (D ε) (r ε) p),abs_nonneg (partialU (D ε) (φ ε) p),
      abs_nonneg (partialV (D ε) (r ε) p),abs_nonneg (partialV (D ε) (φ ε) p)]
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact hr.trans hUM
  · exact hph.trans hUM
  · exact hw.trans hUM
  · have hs := hSol ε hε
    have hpos := hs.2.2.2.2.2.1 p hpD
    have hdiff := hs.2.2.1.differentiableOn (by norm_num) p hpD
    have heU := GT03.partialU_log (hs.2.1 p hpD) hdiff hpos.ne'
    have heV := GT03.partialV_log (hs.2.1 p hpD) hdiff hpos.ne'
    calc
      _ = Ω ε p * (|partialU (D ε) w p| + |partialV (D ε) w p|) := by
        simp only [w,heU,heV,abs_mul,abs_inv,abs_of_pos hpos,← mul_add,← mul_assoc,
          mul_inv_cancel₀ hpos.ne',one_mul]
      _ ≤ M*(U+M) := mul_le_mul hΩhi hw (by positivity) hM.le
      _ ≤ C := le_max_right _ _

/-- BNCD-THM (BNCD-CLOSE §3.2–3.4). In the fixed common chart at the
actual inverse normalized cutoff, the full BN-05 and qualified BNCD-Z
conclusions give the compact-J zeroth and first bounds through the
closed first-strip endpoint. The early conclusion uses the early BNCD-Z
clause. The full-polygon conclusion uses the H5/H6-qualified clause. -/
theorem bncdThm_first_rows_at_actual_cutoff_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u,b0VGamma n u)=0 ∧
        φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hOrder : ∀ ε ∈ Icc εa εb, |uIn| <
      (NCData.curveCoeffEps (b0c n) Λ ε) ^
        (-(1 / ((NCData.cEps (b0c n) ε) ^ 2 + 1))))
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate n (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),

    ∀ {H5 H6 : Prop}
      (hBncdZ :
        (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb,
          let S := bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
          ∀ p ∈ S, M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
            |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    (∃ C > 0, ∀ ε ∈ Icc εa εb,
      let s := chart (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
      ∀ p ∈ kM uIn (uEps ε) s,
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          |partialU (D ε) f p| + |partialV (D ε) f p| ≤ C) ∧
    (H5 → H6 → ∃ C > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          |partialU (D ε) f p| + |partialV (D ε) f p| ≤ C) := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ
  have hRad := bncdThm_radius_at_actual_cutoff_of_bn05 hn hΛ huIn hu1 hV0 hab hJ hbg
    hExterior hW.le hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05
  obtain ⟨hea,heb⟩ := bnc0901S_compact_upper hab hJ
  have hSmall : -1 < uIn := by linarith [neg_abs_le uIn]
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg hea]
  have hChart : uEps εa ≤ uEps εa/4 := by linarith [uEps_neg hea]
  have hCone : εb < eps1 uIn := by
    have hb := (hJ ⟨hab,le_rfl⟩).2
    unfold bncFamilyCutoff at hb
    exact hb.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hLeft (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn hSmall (hea.trans_le hε.1)).mpr (hε.2.trans_lt hCone)).1
  have hc (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hLeft ε hε).le,uEps_neg (hea.trans_le hε.1)⟩
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
    fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le hc hbg.1 hExt hWidth
  obtain ⟨δ,hδ,hGap⟩ :=
    bncdThm_actual_late_width hn hΛ huIn hStar hea heb hCone hSmall hChart hOrder
  have hn1 : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn1 hStar).2.1
  let s := fun ε => chart (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
  let L := max 0 (chart V0-uIn)
  have hWidths (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      uEps ε < s ε ∧ s ε ≤ X ε ∧ s ε-uIn ≤ L := by
    have hsEq : vCurveEps (b0c n) Λ ε (uEps ε) =
        vCurve ((1-ε)*b0c n) Λ (uEps ε) := by
      simp [vCurve,vCurveEps,cEps,zEps,alphaEps,zC,alphaC,neg_mul]
    have hs : uEps ε < s ε := by
      have hg := hGap ε hε (uEps ε,s ε) le_rfl (by simp only [s,hsEq]; exact le_rfl)
      linarith
    have hcoef : cEps (b0c n) ε ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hε.2.trans_lt heb).ne') (b0Par_c_pos n hn).ne'
    have hNeg := SmallB151.coordV_neg (n := n) (vCurveEps_neg _ _ _ _ hΛ hcoef (hc ε hε).2)
    have hsX : s ε ≤ X ε := hMono.monotone (hNeg.le.trans (hCut hε).1)
    have hXV : X ε ≤ chart V0 := hMono.monotone (hCut hε).2
    exact ⟨hs,hsX,(sub_le_sub_right (hsX.trans hXV) _).trans (le_max_right _ _)⟩
  have hRange (ε : ℝ) (hε : ε ∈ Icc εa εb) : ε ∈ Ioo 0 εStar :=
    ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := (hB ε (hRange ε hε)).1
  have hCentre (ε : ℝ) (hε : ε ∈ Icc εa εb) (t : ℝ) (ht : (t,t) ∈ D ε) :
      r ε (t,t) = 0 ∧ Ω ε (t,t) = 1 ∧
      hawkingMass Λ (D ε) (Ω ε) (r ε) (t,t) = 0 := by
    have hh := (hB ε (hRange ε hε)).2.2.2.1 (t,t) ⟨ht,rfl⟩
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1⟩
  obtain ⟨M,hM,hZ⟩ :=
    bncdThm_early_zeroth_and_ingoing_rows_of_bncdZ hn hΛ hStar
      (fun ε hε => ⟨(hJ hε).1,hε.2.trans_lt heb⟩) hLeft
      (fun ε hε => ⟨(hWidths ε hε).1,(hWidths ε hε).2.1⟩) hSol hBncdZ
  obtain ⟨m,hm,hR⟩ := hRad
  obtain ⟨U,hU,hFirstU⟩ :=
    bncdThm_first_rows_on_truncated_polygon (s := s) hm hM (le_max_left 0 _)
      hLeft hWidths hSol hCentre hR hZ
  refine ⟨?_,?_⟩
  · exact combine_first_rows hU hM
      (fun ε hε _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hWidths ε hε).2.1⟩)
      hSol hZ hFirstU
  · intro h5 h6
    obtain ⟨M',hM',hZ'⟩ := hBncdZ.2 h5 h6
    have hFullWidth (ε : ℝ) (hε : ε ∈ Icc εa εb) :
        uEps ε < X ε ∧ X ε ≤ X ε ∧ X ε-uIn ≤ L := by
      obtain ⟨hlo,hhi,_⟩ := hWidths ε hε
      exact ⟨hlo.trans_le hhi,le_rfl,
        (sub_le_sub_right (hMono.monotone (hCut hε).2) _).trans (le_max_right _ _)⟩
    obtain ⟨U',hU',hFirstU'⟩ :=
      bncdThm_first_rows_on_truncated_polygon (s := X) hm hM' (le_max_left 0 _)
        hLeft hFullWidth hSol hCentre hR hZ'
    exact combine_first_rows hU' hM' (fun _ _ => Subset.rfl) hSol hZ' hFirstU'

end CriticalCollapse.BnChainC
