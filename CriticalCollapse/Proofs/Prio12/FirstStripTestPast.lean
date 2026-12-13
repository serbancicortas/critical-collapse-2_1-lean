module

public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section
namespace CriticalCollapse.Prio12
open Set Geom NCData Elem RrChainC Rrx294

/-- RR-64-B1, GT-CONT §2.9. The full physical past of a strict
off-centre, pre-cone point has unique derivatives, including when its
upper outgoing coordinate lies below the final cone time. -/
theorem rr64b1_mixedPast_uniqueDiff {a t v : ℝ} (hat : a < t) (hav : a < v) :
    UniqueDiffOn ℝ (kM a t v) := by
  let b := (a + min t v) / 2
  have hab : a < b := by dsimp [b]; linarith only [lt_min hat hav]
  have hbt : b < t := by dsimp [b]; linarith only [min_le_left t v, hat]
  have hbv : b < v := by dsimp [b]; linarith only [min_le_right t v, hav]
  have hconv : Convex ℝ (kM a t v) := by
    intro x hx y hy α β hα hβ hsum
    have he (z : ℝ) : z = α*z+β*z := by rw [← add_mul, hsum, one_mul]
    change a ≤ α*x.1+β*y.1 ∧ α*x.1+β*y.1 ≤ t ∧
      α*x.1+β*y.1 ≤ α*x.2+β*y.2 ∧ α*x.2+β*y.2 ≤ v
    refine ⟨?_,?_,convComb_le hα hβ hx.2.2.1 hy.2.2.1,?_⟩
    · rw [he a]; exact convComb_le hα hβ hx.1 hy.1
    · rw [he t]; exact convComb_le hα hβ hx.2.1 hy.2.1
    · rw [he v]; exact convComb_le hα hβ hx.2.2.2 hy.2.2.2
  have hsub : Ioo a b ×ˢ Ioo b v ⊆ kM a t v := by
    intro q hq
    exact ⟨hq.1.1.le,hq.1.2.le.trans hbt.le,hq.1.2.le.trans hq.2.1.le,hq.2.2.le⟩
  exact uniqueDiffOn_convex hconv ((nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hbv) |>.mono ((isOpen_Ioo.prod isOpen_Ioo).subset_interior_iff.mpr hsub))

/-- RR-64-B1, GT-CONT §2.9. A covered backward-past test contains the
entire smaller mixed domain at a strict off-centre, pre-cone point.
Restriction to that domain identifies both of its partials with the
development partials, including on the boundary. -/
theorem rr64b1_mixedPast_solution {k : ℕ} {Λ uIn t X : ℝ} {G D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hG : IsBPast (kM uIn t X) G) (hGD : G ⊆ D)
    (hSol : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ G) (hpt : p.1 < t) (hpv : p.1 < p.2) :
    let Q := kM p.1 t p.2
    Q ⊆ G ∧ IsDoubleNullSolution k Λ Q Ω r φ ∧
      ∀ f : ℝ × ℝ → ℝ, DifferentiableOn ℝ f D →
        EqOn (partialU Q f) (partialU D f) Q ∧ EqOn (partialV Q f) (partialV D f) Q := by
  intro Q
  have hsub : Q ⊆ G := by
    intro q hq
    have hpK := hG.1 hp
    exact hG.2 p hp q ⟨hpK.1.trans hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hpK.2.2.2⟩
      ⟨hq.1,hq.2.2.2⟩
  have hQD := hsub.trans hGD
  have hQ := rr64b1_mixedPast_uniqueDiff hpt hpv
  exact ⟨hsub,Model2.isDoubleNullSolution_mono hSol hQD hQ,fun f hf =>
    ⟨fun q hq => Model2.partialU_subset hQD hQ hq (hf q (hQD hq)),
     fun q hq => Model2.partialV_subset hQD hQ hq (hf q (hQD hq))⟩⟩

/-- RR-64-B1, GT-CONT §2.9. The physical first strip lies in the
mixed domain whenever the cap lies below its outgoing endpoint.
Every point strictly above the matching curve is off the centre
and strictly before the epsilon cone. -/
theorem rr64b1_firstStripInMixed {c Λ eps uIn X : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (huIn : uIn ≤ uEps eps)
    (hsmall : curveCoeffEps c Λ eps * |uIn| ^ ((cEps c eps)^2+1) < 1)
    (hX : vCurveEps c Λ eps (uEps eps) ≤ X) :
    let t := uEps eps
    let S := firstStrip c Λ uIn eps
    S ⊆ kM uIn t X ∧
      ∀ p ∈ S, vCurveEps c Λ eps p.1 < p.2 → p.1 < t ∧ p.1 < p.2 := by
  intro t S
  have ht := uEps_neg he
  have hK : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have habove {u : ℝ} (hu : u ∈ Icc uIn t) : u < vCurveEps c Λ eps u := by
    have hu₀ := hu.2.trans_lt ht
    have hSize : |u| ≤ |uIn| := by
      rw [abs_of_neg hu₀,abs_of_neg (huIn.trans_lt ht)]
      exact neg_le_neg hu.1
    have hPow := Real.rpow_le_rpow (abs_nonneg u) hSize
      (show 0 ≤ (cEps c eps)^2+1 by positivity)
    have hsmall' := (mul_le_mul_of_nonneg_left hPow hK.le).trans_lt hsmall
    have h := mul_lt_mul_of_pos_right hsmall' (abs_pos.mpr hu₀.ne)
    rw [mul_assoc,← Real.rpow_add_one (abs_pos.mpr hu₀.ne).ne',one_mul,abs_of_neg hu₀] at h
    rw [show (cEps c eps)^2+1+1 = (cEps c eps)^2+2 by ring] at h
    rw [RrChainA.rrP_curveFormula hd,abs_of_neg (show u < 0 by assumption)]
    linarith only [h]
  refine ⟨fun p hp => ⟨hp.1.1,hp.1.2.1,
    (habove ⟨hp.1.1,hp.1.2.1⟩).le.trans hp.1.2.2.1,hp.2.trans hX⟩,?_⟩
  intro p hp hv
  refine ⟨lt_of_le_of_ne hp.1.2.1 ?_,(habove ⟨hp.1.1,hp.1.2.1⟩).trans hv⟩
  intro hpT
  rw [hpT] at hv
  exact (not_lt_of_ge hp.2) hv

end CriticalCollapse.Prio12
