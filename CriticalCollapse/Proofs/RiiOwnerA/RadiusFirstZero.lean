module

public import Mathlib
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.Riixi300.RiiXi
public import CriticalCollapse.Proofs.Rii283.SourceSlices

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.825, L.1305–1311, L.1481): positive radius and outgoing derivative
on the entire matching curve force positive radius on Region II. The proof
minimizes v-u over the compact set where the radius is nonpositive. -/
theorem regionII_radius_positive_from_curve {c Λ uIn : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ)
    (hgeom : ∀ p ∈ regionII c Λ uIn, p.1 ≤ p.2)
    (hcurve : ∀ p ∈ curveC c Λ uIn,
      0 < r p ∧ 0 < partialV (regionII c Λ uIn) r p) :
    ∀ p ∈ regionII c Λ uIn, 0 < r p := by
  let R := regionII c Λ uIn
  have hr3 : ContDiffOn ℝ 3 r R := hSol.2.2.2.1
  have hrv2 : ContDiffOn ℝ 2 (partialV R r) R := contDiffOn_partialV hr3 hSol.2.1
  have hrd : DifferentiableOn ℝ r R := hr3.differentiableOn (by norm_num)
  have hrvd : DifferentiableOn ℝ (partialV R r) R := hrv2.differentiableOn (by norm_num)
  have hvc : Continuous (vCurve c Λ) := by
    have he : vCurve c Λ = fun x : ℝ => -(Riid288.curveK c Λ * |x| ^ (c ^ 2 + 2)) := by
      funext x
      exact Riid288.vCurve_eq (sq_pos_of_ne_zero hc) x
    rw [he]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 2)).comp continuous_abs)).neg
  intro p0 hp0
  by_contra hn
  have hn0 : r p0 ≤ 0 := le_of_not_gt hn
  let K : Set (ℝ × ℝ) :=
    {q | p0.1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ p0.2 ∧ vCurve c Λ q.1 ≤ q.2}
  have hK : IsCompact K := by
    have he : K = {q : ℝ × ℝ | p0.1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ p0.2} ∩
        {q | vCurve c Λ q.1 ≤ q.2} := by ext q; simp [K, and_assoc]
    rw [he]
    exact (riiBc_cut_compact p0.1 p0.2).1.inter_right
      (isClosed_le (hvc.comp continuous_fst) continuous_snd)
  have hKR : K ⊆ R := by
    intro q hq
    exact ⟨hp0.1.trans hq.1, (hq.2.1.trans hq.2.2.1).trans_lt hp0.2.2.2,
      hq.2.2.2, hq.2.2.1.trans_lt hp0.2.2.2⟩
  have hp0K : p0 ∈ K := ⟨le_rfl, hgeom p0 hp0, le_rfl, hp0.2.2.1⟩
  let N : Set (ℝ × ℝ) := {q ∈ K | r q ≤ 0}
  have hN : IsCompact N := hK.of_isClosed_subset
    (hK.isClosed.isClosed_le (hr3.continuousOn.mono hKR) continuousOn_const)
    (fun _ hq => hq.1)
  obtain ⟨p, hpN, hmin⟩ := hN.exists_isMinOn ⟨p0, hp0K, hn0⟩
    ((continuous_snd.sub continuous_fst).continuousOn)
  have hpK : p ∈ K := hpN.1
  have hpR : p ∈ R := hKR hpK
  have hcloser : ∀ q ∈ K, q.2 - q.1 < p.2 - p.1 → 0 < r q := by
    intro q hq hlt
    by_contra hnq
    have hm := hmin ⟨hq, le_of_not_gt hnq⟩
    change p.2 - p.1 ≤ q.2 - q.1 at hm
    linarith
  have hbaseC : (p.1, vCurve c Λ p.1) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hpR.1, hpR.2.1⟩, rfl⟩
  have hbase : 0 < r (p.1, vCurve c Λ p.1) := (hcurve _ hbaseC).1
  have hvertical : MapsTo (fun t => (p.1, t)) (Icc (vCurve c Λ p.1) p.2) R := by
    intro t ht
    exact ⟨hpR.1, hpR.2.1, ht.1, ht.2.trans_lt hpR.2.2.2⟩
  have hvpos : ∀ t ∈ Ioo (vCurve c Λ p.1) p.2, 0 < partialV R r (p.1, t) := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans hpR.2.2.2
    let s := uCurve c Λ t
    have hs0 : s < 0 := xi_uCurve_neg_of_neg hc hΛ ht0
    have hus : p.1 ≤ s :=
      (xi_vCurve_le_iff_le_uCurve hc hΛ hpR.2.1 ht0).mp ht.1.le
    have hmap : MapsTo (fun x => (x, t)) (Icc p.1 s) R := by
      intro x hx
      have hx0 := hx.2.trans_lt hs0
      exact ⟨hpR.1.trans hx.1, hx0,
        (xi_vCurve_le_iff_le_uCurve hc hΛ hx0 ht0).mpr hx.2, ht0⟩
    have hmapK : MapsTo (fun x => (x, t)) (Icc p.1 s) K := by
      intro x hx
      have hxR := hmap hx
      exact ⟨hpK.1.trans hx.1, hgeom _ hxR, ht.2.le.trans hpK.2.2.1, hxR.2.2.1⟩
    have hrpos : ∀ x ∈ Icc p.1 s, 0 < r (x, t) := by
      intro x hx
      apply hcloser _ (hmapK hx)
      have hxu : p.1 ≤ x := hx.1
      dsimp
      linarith only [hxu, ht.2]
    have hcont : ContinuousOn (fun x => partialV R r (x, t)) (Icc p.1 s) :=
      hrv2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have hd : ∀ x ∈ Icc p.1 s,
        HasDerivWithinAt (fun x => partialV R r (x, t))
          (partialU R (partialV R r) (x, t)) (Icc p.1 s) x := by
      intro x hx
      exact (hrvd _ (hmap hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
        ((hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ t)) hmap
    have hanti : AntitoneOn (fun x => partialV R r (x, t)) (Icc p.1 s) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont
      · intro x hx
        exact (hd x (interior_subset hx)).mono interior_subset
      · intro x hx
        have hx' := interior_subset hx
        have hw := (hSol.2.2.2.2.2.2 _ (hmap hx')).2.1
        have hsign : Λ * Ω2 (x, t) * r (x, t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hSol.2.2.2.2.2.1 _ (hmap hx')).le)
            (hrpos x hx').le
        linarith
    have hsC : (s, t) ∈ curveC c Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr
        ⟨⟨hpR.1.trans hus, hs0⟩, (Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ ht0).symm⟩
    exact (hcurve _ hsC).2.trans_le (hanti ⟨le_rfl, hus⟩ ⟨hus, le_rfl⟩ hus)
  have hrcont : ContinuousOn (fun t => r (p.1, t)) (Icc (vCurve c Λ p.1) p.2) :=
    hr3.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hvertical
  have hmono : MonotoneOn (fun t => r (p.1, t)) (Icc (vCurve c Λ p.1) p.2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hrcont
    · intro t ht
      exact (Rii283.vertical_slice_hasDerivWithinAt hrd hvertical (interior_subset ht)).mono
        interior_subset
    · intro t ht
      exact (hvpos t (by simpa only [interior_Icc] using ht)).le
  have hle := hmono ⟨le_rfl, hpR.2.2.1⟩ ⟨hpR.2.2.1, le_rfl⟩ hpR.2.2.1
  exact (not_lt_of_ge hpN.2) (hbase.trans_le hle)

end CriticalCollapse.RiiOwnerA
