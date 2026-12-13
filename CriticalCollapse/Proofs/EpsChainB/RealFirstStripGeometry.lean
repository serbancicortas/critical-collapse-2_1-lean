module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 3.1 (T1): the closed real-parameter first strip with
matching curve V_C(u)=-K|u|^beta is convex, has nonempty interior, and
every boundary point is an interior accumulation point. The corner and
both closed edges are included; no integral exponent is required. -/
theorem realFirstStrip_calculus {uIn uE K β : ℝ}
    (hu : uIn < uE) (huE : uE < 0) (hK : 0 < K)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧
      -(K*|p.1|^β) ≤ p.2 ∧ p.2 ≤ -(K*|uE|^β)}
    Convex ℝ D ∧ (interior D).Nonempty ∧
      UniqueDiffOn ℝ D ∧ D ⊆ closure (interior D) := by
  intro D
  have hc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hx0 : x.1 < 0 := hx.2.1.trans_lt huE
    have hy0 : y.1 < 0 := hy.2.1.trans_lt huE
    have hlin1 : uIn ≤ a*x.1+b*y.1 := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.1),
        mul_nonneg hb (sub_nonneg.mpr hy.1)]
    have hlin2 : a*x.1+b*y.1 ≤ uE := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.1),
        mul_nonneg hb (sub_nonneg.mpr hy.2.1)]
    have hconc := (Real.concaveOn_rpow hβ.le hβ1).2
      (show -x.1 ∈ Ici (0:ℝ) by simpa using hx0.le)
      (show -y.1 ∈ Ici (0:ℝ) by simpa using hy0.le) ha hb hab
    simp only [smul_eq_mul] at hconc
    have he : a*(-x.1)+b*(-y.1) = -(a*x.1+b*y.1) := by ring
    rw [he] at hconc
    have hconcK := mul_le_mul_of_nonneg_left hconc hK.le
    have hx' := mul_le_mul_of_nonneg_left hx.2.2.1 ha
    have hy' := mul_le_mul_of_nonneg_left hy.2.2.1 hb
    have hx'' := mul_le_mul_of_nonneg_left hx.2.2.2 ha
    have hy'' := mul_le_mul_of_nonneg_left hy.2.2.2 hb
    change uIn ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ uE ∧
      -(K*|a*x.1+b*y.1|^β) ≤ a*x.2+b*y.2 ∧
      a*x.2+b*y.2 ≤ -(K*|uE|^β)
    rw [abs_of_neg (hlin2.trans_lt huE)]
    simp only [abs_of_neg hx0,abs_of_neg hy0] at hx' hy'
    refine ⟨hlin1,hlin2,by nlinarith only [hconcK,hx',hy'],?_⟩
    calc
      a*x.2+b*y.2 ≤ a*-(K*|uE|^β)+b*-(K*|uE|^β) := add_le_add hx'' hy''
      _ = -(K*|uE|^β) := by rw [← add_mul,hab,one_mul]
  let t := (uIn+uE)/2
  have ht1 : uIn < t := by dsimp [t]; linarith
  have ht2 : t < uE := by dsimp [t]; linarith
  have ht0 : t < 0 := ht2.trans huE
  have habs : |uE| < |t| := by rw [abs_of_neg huE,abs_of_neg ht0]; linarith
  have hpw : |uE|^β < |t|^β := Real.rpow_lt_rpow (abs_nonneg _) habs hβ
  have hgap : -(K*|t|^β) < -(K*|uE|^β) := by nlinarith
  let v := (-(K*|t|^β) + -(K*|uE|^β))/2
  have hv1 : -(K*|t|^β) < v := by dsimp [v]; linarith
  have hv2 : v < -(K*|uE|^β) := by dsimp [v]; linarith
  have hcont : Continuous (fun p : ℝ × ℝ => -(K*|p.1|^β)) :=
    (continuous_const.mul (continuous_fst.abs.rpow_const
      (fun _ => Or.inr hβ.le))).neg
  have ho : IsOpen {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < uE ∧
      -(K*|p.1|^β) < p.2 ∧ p.2 < -(K*|uE|^β)} := by
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hcont continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hi : (t,v) ∈ interior D := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (ho.mem_nhds ⟨ht1,ht2,hv1,hv2⟩)
    intro p hp
    exact ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  have hne : (interior D).Nonempty := ⟨(t,v),hi⟩
  have hcl : D ⊆ closure (interior D) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  exact ⟨hc,hne,uniqueDiffOn_convex hc hne,hcl⟩

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 4.5: every vertical transport segment from the
actual real-power matching curve remains in the closed first strip,
and its length is at most K|u|^beta. -/
theorem realFirstStrip_vertical {uIn uE K β : ℝ} (huE : uE < 0) (hK : 0 < K)
    {p : ℝ × ℝ}
    (hp : p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)}) :
    -(K*|p.1|^β) ≤ p.2 ∧
      (∀ W ∈ Icc (-(K*|p.1|^β)) p.2,
        (p.1,W) ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
          -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)}) ∧
      |p.2-(-(K*|p.1|^β))| ≤ K*|p.1|^β := by
  have hv : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) _)))
  refine ⟨hp.2.2.1,fun W hW => ⟨hp.1,hp.2.1,hW.1,hW.2.trans hp.2.2.2⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hp.2.2.1)]
  linarith

end CriticalCollapse.EpsChainB
