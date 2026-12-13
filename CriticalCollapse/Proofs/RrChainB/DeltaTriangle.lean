module

public import CriticalCollapse.Proofs.RrChainB.RegionCentre
public import CriticalCollapse.Proofs.RrChainB.QuadraticEnergy

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData DoubleNull

/-- P63-65-RERUNS §3.2 and RR-63D-C2 §2.3: the closed truncated
characteristic triangle Delta(u,v), with incoming endpoint min(v,u_eps). -/
def deltaTriangle (uE : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q | p.1 ≤ q.1 ∧ q.1 ≤ uE ∧ q.1 ≤ q.2 ∧ q.2 ≤ p.2}

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): the actual
truncated triangle is compact, including the centre and outgoing edge. -/
theorem rr63Dc2I2_triangleCompact (uE : ℝ) (p : ℝ × ℝ) :
    IsCompact (deltaTriangle uE p) := by
  apply ((isCompact_Icc : IsCompact (Icc p.1 (min p.2 uE))).prod
    (isCompact_Icc : IsCompact (Icc p.1 p.2))).of_isClosed_subset
  · exact (isClosed_le (f := fun _ : ℝ × ℝ => p.1) continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  · intro q hq
    exact ⟨⟨hq.1,le_min (hq.2.2.1.trans hq.2.2.2) hq.2.1⟩,
      ⟨hq.1.trans hq.2.2.1,hq.2.2.2⟩⟩

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.3–2.4): every subtriangle
is contained in its parent; this is the nesting used by the energy supremum. -/
theorem rr63Dc2I2_triangleNested {uE : ℝ} {p q : ℝ × ℝ}
    (hq : q ∈ deltaTriangle uE p) : deltaTriangle uE q ⊆ deltaTriangle uE p := by
  intro z hz
  exact ⟨hq.1.trans hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans hq.2.2.2⟩

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): the complete
closed truncated triangle stays in the actual epsilon region. -/
theorem rr63Dc2I2_triangleInRegion {c Λ eps uIn uE : ℝ}
    (hc : cEps c eps ≠ 0) (huE : uE < 0) {p : ℝ × ℝ}
    (hp : p ∈ regionIEps uIn uE c Λ eps) :
    deltaTriangle uE p ⊆ regionIEps uIn uE c Λ eps := by
  intro q hq
  have hu0 : p.1 < 0 := hp.2.1.trans_lt huE
  have hq0 : q.1 < 0 := hq.2.1.trans_lt huE
  have hK : 0 ≤ curveCoeffEps c Λ eps := by
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hpow := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg q.1)
      (show |q.1| ≤ |p.1| by rw [abs_of_neg hu0,abs_of_neg hq0]; linarith [hq.1])
      (show 0 ≤ (cEps c eps)^2+2 by positivity)) hK
  refine ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.1,?_⟩
  have hv := hp.2.2.2
  rw [RrChainA.rrP_curveFormula hc] at hv ⊢
  linarith only [hpow,hv,hq.2.2.2]

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): each outward
Taylor segment from the centre remains inside the same compact triangle. -/
theorem rr63Dc2I2_triangleVertical {uE : ℝ} {p q : ℝ × ℝ}
    (hq : q ∈ deltaTriangle uE p) {t : ℝ} (ht : t ∈ Icc q.1 q.2) :
    (q.1,t) ∈ deltaTriangle uE p :=
  ⟨hq.1,hq.2.1,ht.1,ht.2.trans hq.2.2.2⟩

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): the actual
source weight Z has a positive lower bound on the compact triangle.
The bound depends on its top v only, not on the Taylor majorant. -/
theorem rr63Dc2I2_triangleWeight {uE a : ℝ} {p : ℝ × ℝ}
    (hv : p.2 < 0) (ha : 0 ≤ a)
    {q : ℝ × ℝ} (hq : q ∈ deltaTriangle uE p) (hqu : |q.1| ≤ 1) :
    0 < |p.2|^a ∧ |p.2|^a ≤ |q.1|^a*|q.2|^(-a-1) := by
  have hqv : q.2 < 0 := hq.2.2.2.trans_lt hv
  have hq0 : q.1 < 0 := hq.2.2.1.trans_lt hqv
  have hpu : |p.2| ≤ |q.1| := by
    rw [abs_of_neg hv,abs_of_neg hq0]
    linarith [hq.2.2.1,hq.2.2.2]
  have hqv1 : |q.2| ≤ 1 := by
    have hh : |q.2| ≤ |q.1| := by
      rw [abs_of_neg hqv,abs_of_neg hq0]
      linarith [hq.2.2.1]
    exact hh.trans hqu
  have hp := Real.rpow_le_rpow (abs_nonneg _) hpu ha
  have hfac : (1 : ℝ) ≤ |q.2|^(-a-1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hqv.ne) hqv1 (by linarith)
  exact ⟨Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _,hp.trans
    (by simpa using mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg (abs_nonneg q.1) a))⟩

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3; RR-63D-C2 §2.5):
every point of a nondegenerate truncated triangle is accumulated by its
interior, including both null edges and the centre. -/
theorem rr63C_triangleAccumulation {uE : ℝ} {p q : ℝ × ℝ}
    (hu : p.1 < min p.2 uE) (hq : q ∈ deltaTriangle uE p) :
    q ∈ closure (interior (deltaTriangle uE p)) := by
  let T := deltaTriangle uE p
  let W : Set (ℝ × ℝ) := {z | p.1 < z.1 ∧ z.1 < uE ∧ z.1 < z.2 ∧ z.2 < p.2}
  have hc : Convex ℝ T := by
    convert
    ((convex_Ici p.1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      (((convex_Iic uE).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        (((convex_Ici (0 : ℝ)).linear_preimage
          ((LinearMap.snd ℝ ℝ ℝ)-(LinearMap.fst ℝ ℝ ℝ))).inter
          ((convex_Iic p.2).linear_preimage (LinearMap.snd ℝ ℝ ℝ)))) using 1
    ext z
    simp [T,deltaTriangle,sub_nonneg]
  have hWT : W ⊆ T := fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.1.le,hz.2.2.2.le⟩
  have ho : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))
  have hne : (interior T).Nonempty := by
    let s := (p.1+min p.2 uE)/2
    refine ⟨(s,(s+p.2)/2),(interior_maximal hWT ho) ?_⟩
    have hs : p.1 < s ∧ s < min p.2 uE := by dsimp [s]; constructor <;> linarith
    have hsE := hs.2.trans_le (min_le_right _ _)
    have hsv := hs.2.trans_le (min_le_left _ _)
    exact ⟨hs.1,hsE,by dsimp; linarith,by dsimp; linarith⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure hq

end CriticalCollapse.RrChainB
